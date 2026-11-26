#!/usr/bin/env python3
"""Independent check of the spBCS transcript vectors of proof system B.

Recomputes, with Python's hashlib only, every key and every stream of vectors/spbcs-b-*.json
from the bytes the verifier absorbed (yugen-proofs/docs/qrom-compilation.md section 2):

  running input = 0x20 || "Yugen/spBCS/B/v1" || s || BE32(len(statement)) || statement || items
  key u_i       = SHA-256(running input up to message i)
  stream y_i    = SHAKE256(0x23 || u_i || s)            (or SHA-256(0x23 || u_i || s || ctr_be32) ..)
  write-back    = y_i[0..32), absorbed as the item of message i

Also checks the BLAKE3 framing's known answers with a compression function written here from
the BLAKE3 specification (section 2.2), independent of the Rust crate.
Usage: python3 vectors/check_spbcs.py [file ...]
"""
import glob, hashlib, json, struct, sys

def stream(kind, key, salt, n):
    point = b"\x23" + key + salt
    if kind == "Shake256":
        return hashlib.shake_256(point).digest(max(n, 32))
    out, ctr = b"", 0
    while len(out) < max(n, 32):
        out += hashlib.sha256(point + struct.pack(">I", ctr)).digest(); ctr += 1
    return out

def check(path):
    d = json.load(open(path))
    salt, statement = bytes.fromhex(d["salt"]), bytes.fromhex(d["statement"])
    kind = d["build"]["stream"]
    prefix = b"\x20" + b"Yugen/spBCS/B/v1" + salt + struct.pack(">I", len(statement)) + statement
    past, pos, n_msg, pending = b"", 0, 0, None
    events = d["events"]
    absorbed = b"".join(bytes.fromhex(e["absorb"]) for e in events if "absorb" in e)
    assert absorbed.startswith(prefix), "the absorbed bytes do not begin with the specified prefix"
    for i, e in enumerate(events):
        if "absorb" in e:
            chunk = bytes.fromhex(e["absorb"])
            if pending is not None:
                assert chunk[:32] == pending, f"event {i}: the write-back is not the stream's first 32 bytes"
                pending = None
            past += chunk
        elif "key" in e:
            key = hashlib.sha256(past).digest()
            assert key.hex() == e["key"], f"event {i}: key"
            n_msg += 1
            # the stream this key opens: its consumed bytes are the next stream event
            nxt = next(x for x in events[i + 1:] if "stream" in x)
            read = bytes.fromhex(nxt["stream"])
            y = stream(kind, key, salt, len(read))
            assert y[:len(read)] == read, f"event {i}: stream"
            pending = y[:32]
    assert n_msg == d["n_verifier_messages"]
    print(f"{path}: {n_msg} verifier messages, {len(past)} bytes absorbed, every key and stream recomputed: ok")

# ---- BLAKE3, one compression, from the specification ----
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
M32 = 0xFFFFFFFF
def rotr(x, n): return ((x >> n) | (x << (32 - n))) & M32
def g(v, a, b, c, dd, x, y):
    v[a] = (v[a] + v[b] + x) & M32; v[dd] = rotr(v[dd] ^ v[a], 16)
    v[c] = (v[c] + v[dd]) & M32; v[b] = rotr(v[b] ^ v[c], 12)
    v[a] = (v[a] + v[b] + y) & M32; v[dd] = rotr(v[dd] ^ v[a], 8)
    v[c] = (v[c] + v[dd]) & M32; v[b] = rotr(v[b] ^ v[c], 7)
def compress(cv, block, counter, block_len, flags):
    m = list(struct.unpack("<16I", block.ljust(64, b"\0")))
    v = list(cv) + IV[:4] + [counter & M32, counter >> 32, block_len, flags]
    for r in range(7):
        g(v, 0, 4, 8, 12, m[0], m[1]); g(v, 1, 5, 9, 13, m[2], m[3]); g(v, 2, 6, 10, 14, m[4], m[5]); g(v, 3, 7, 11, 15, m[6], m[7])
        g(v, 0, 5, 10, 15, m[8], m[9]); g(v, 1, 6, 11, 12, m[10], m[11]); g(v, 2, 7, 8, 13, m[12], m[13]); g(v, 3, 4, 9, 14, m[14], m[15])
        m = [m[i] for i in PERM]
    return [v[i] ^ v[i + 8] for i in range(8)]
def context_key(context):
    c = context.encode()
    return compress(IV, c, 0, len(c), 1 | 2 | 8 | 32)
def derive_key(context, material):
    """derive_key for material of at most 1024 bytes (one chunk)."""
    cv, blocks = context_key(context), [material[i:i + 64] for i in range(0, len(material), 64)] or [b""]
    for i, block in enumerate(blocks):
        flags = 64 | (1 if i == 0 else 0) | ((2 | 8) if i == len(blocks) - 1 else 0)
        cv = compress(cv, block, 0, len(block), flags)
    return struct.pack("<8I", *cv)
def blake3_kats():
    node_c, leaf_c = "Yugen 2026-11-19 spBCS system B Merkle node v1", "Yugen 2026-11-19 spBCS system B Merkle leaf v1"
    assert struct.pack("<8I", *context_key(node_c)).hex() == "02e6ff37444ae8befc9ddc0505d3bd40a1b3d9924b45d148905602e214e51cc8"
    assert struct.pack("<8I", *context_key(leaf_c)).hex() == "f8f115b975526ca1c5cf5a1196ff0987c98a2f9ac6debfc3c0afc5aa96faf3dc"
    node = derive_key(node_c, bytes(range(32)) + bytes(range(0x80, 0xA0)))
    assert node.hex() == "54d247a6533094b11cafe996e71904ea49820634746b74cac7c46a8a522002c6"
    assert derive_key(leaf_c, bytes(range(128))).hex() == "d3c682446c4bd9462df13593e1ee3b5ce9969839becda8ad0c54ac3ef75e9247"
    assert derive_key(leaf_c, bytes(range(64))) != derive_key(node_c, bytes(range(64)))
    print("BLAKE3 framing: context keys, the node and the leaf known answers recomputed from the specification: ok")

if __name__ == "__main__":
    blake3_kats()
    files = sys.argv[1:] or sorted(glob.glob("vectors/spbcs-b-*.json"))
    for f in files:
        check(f)
