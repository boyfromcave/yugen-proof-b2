// Copyright 2026 The Ycash developers
//! Yugen local change (VENDOR.md change 48), test-only, feature `programmed-transcript`: a
//! **programmed** challenger for the simulator tests SB-1 and SB-2 (`yugen-proofs`
//! `docs/zk-composition.md` 5.2.5). Its challenges do not depend on the transcript: they are the
//! SHAKE256 stream of a seed, so a prover (or a simulator) and the verifier run with the same seed
//! see the same challenges whatever was sent. Every observed byte and every sampled byte is kept,
//! in order, as a ledger of events the tests tag. A production build lacks this module.

use std::{cell::RefCell, rc::Rc};

use bytes::{Buf, BufMut, buf::UninitSlice};
use shake::{
	Shake256,
	digest::{ExtendableOutput, Update, XofReader},
};

use super::Challenger;

/// One event of a programmed transcript, in order: bytes the challenger observed, or bytes it
/// handed out as challenges.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
	Observed(Vec<u8>),
	Sampled(Vec<u8>),
}

/// The ledger of a programmed transcript, shared with the test that made the challenger.
pub type Ledger = Rc<RefCell<Vec<Event>>>;

fn push(ledger: &Ledger, observed: bool, bytes: &[u8]) {
	let mut l = ledger.borrow_mut();
	match l.last_mut() {
		Some(Event::Observed(v)) if observed => v.extend_from_slice(bytes),
		Some(Event::Sampled(v)) if !observed => v.extend_from_slice(bytes),
		_ => l.push(if observed { Event::Observed(bytes.to_vec()) } else { Event::Sampled(bytes.to_vec()) }),
	}
}

pub struct ProgrammedSampler {
	reader: <Shake256 as ExtendableOutput>::Reader,
	block: [u8; 136],
	index: usize,
	ledger: Ledger,
}

pub struct ProgrammedObserver {
	scratch: [u8; 64],
	ledger: Ledger,
}

/// Challenges drawn from `SHAKE256("Yugen/programmed-transcript/v1" || seed)`.
pub struct ProgrammedChallenger {
	sampler: ProgrammedSampler,
	observer: ProgrammedObserver,
}

impl ProgrammedChallenger {
	pub fn new(seed: &[u8]) -> (Self, Ledger) {
		let ledger: Ledger = Rc::new(RefCell::new(Vec::new()));
		let mut h = Shake256::default();
		h.update(b"Yugen/programmed-transcript/v1");
		h.update(seed);
		let mut reader = h.finalize_xof();
		let mut block = [0u8; 136];
		reader.read(&mut block);
		let c = ProgrammedChallenger {
			sampler: ProgrammedSampler { reader, block, index: 0, ledger: Rc::clone(&ledger) },
			observer: ProgrammedObserver { scratch: [0u8; 64], ledger: Rc::clone(&ledger) },
		};
		(c, ledger)
	}
}

impl Challenger for ProgrammedChallenger {
	fn sampler(&mut self) -> &mut impl Buf {
		&mut self.sampler
	}

	fn observer(&mut self) -> &mut impl BufMut {
		&mut self.observer
	}
}

impl Buf for ProgrammedSampler {
	fn remaining(&self) -> usize {
		usize::MAX
	}

	fn chunk(&self) -> &[u8] {
		&self.block[self.index..]
	}

	fn advance(&mut self, mut cnt: usize) {
		while cnt > 0 {
			let step = cnt.min(self.block.len() - self.index);
			push(&self.ledger, false, &self.block[self.index..self.index + step]);
			self.index += step;
			cnt -= step;
			if self.index == self.block.len() {
				self.reader.read(&mut self.block);
				self.index = 0;
			}
		}
	}
}

unsafe impl BufMut for ProgrammedObserver {
	fn remaining_mut(&self) -> usize {
		usize::MAX
	}

	unsafe fn advance_mut(&mut self, cnt: usize) {
		assert!(cnt <= self.scratch.len());
		push(&self.ledger, true, &self.scratch[..cnt]);
	}

	fn chunk_mut(&mut self) -> &mut UninitSlice {
		(&mut self.scratch[..]).into()
	}
}
