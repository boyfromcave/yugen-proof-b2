from yugen_soundness import category as c, hashterm as ht
P = c.PROFILES[1]
base_need, base_kq = c.b_need_at(P, 192, 3, "ud", ("node",))
kin = c.b_kq(192, 3, P, "ud", ("node",))
have = base_need + 0.7840
print("base", base_kq, round(base_need,4), "have", round(have,4), "guard", round(kin.guard,4), "named", kin.named_extra)
for d in [0, 96, 192, 480, 960, 2000, 5000, 10000, 20000, 28000]:
    kq = base_kq + d
    need = c.every_t_need(1, kq)
    g = ht.kq_guard_bits(kq, named_extra=kin.named_extra)
    print(f"dkq {d:6d} kq {kq:6d} need {need:.4f} margin {have-need:+.4f} guard {g:.4f} certified {have-need>=g}")
lo, hi = 20000, 28000
while hi - lo > 1:
    m = (lo + hi)//2
    kq = base_kq + m
    ok = have - c.every_t_need(1, kq) >= ht.kq_guard_bits(kq, named_extra=kin.named_extra)
    lo, hi = (m, hi) if ok else (lo, m)
print("max dkq certified (estimated k_q, guard)", lo)
lo, hi = 20000, 40000
while hi - lo > 1:
    m = (lo + hi)//2
    ok = have - c.every_t_need(1, base_kq + m) >= 0
    lo, hi = (m, hi) if ok else (lo, m)
print("max dkq at margin 0 (reported k_q)", lo)
