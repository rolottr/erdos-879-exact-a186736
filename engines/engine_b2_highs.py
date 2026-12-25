#!/usr/bin/env python3
"""Independent Engine B2: Unrestricted full hypergraph matching MILP via HiGHS.

Includes ALL positive-gain radical supports R with |R| >= 2 (both omega = 2
including small-small pairs AND omega >= 3 hyperedges) with zero bipartite assumption.
Requires highspy.
"""

from __future__ import annotations

import gzip
import pathlib
import time
from typing import Tuple

import highspy


def solve_full_hypergraph(n: int) -> Tuple[int, int, int]:
    spf = [0] * (n + 1)
    primes = []
    for i in range(2, n + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            if p > spf[i] or i * p > n:
                break
            spf[i * p] = p

    P_n = {}
    for p in primes:
        v = p
        while v * p <= n:
            v *= p
        P_n[p] = v
    base = 1 + sum(P_n.values())

    rad_max = {}
    for m in range(2, n + 1):
        x = m
        supp = []
        while x > 1:
            p = spf[x]
            supp.append(p)
            while x % p == 0:
                x //= p
        if len(supp) >= 2:
            rad_max[tuple(supp)] = m

    edges = []
    n_omega3 = 0
    for supp, w in rad_max.items():
        delta = w - sum(P_n[p] for p in supp)
        if delta > 0:
            edges.append((supp, delta))
            if len(supp) >= 3:
                n_omega3 += 1

    if not edges:
        return base, 0, 0

    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", 1)
    h.setOptionValue("mip_rel_gap", 0.0)
    h.setOptionValue("mip_abs_gap", 0.0)
    h.changeObjectiveSense(highspy.ObjSense.kMaximize)

    for idx, (_, delta) in enumerate(edges):
        h.addVar(0.0, 1.0)
        h.changeColCost(idx, float(delta))
        h.changeColIntegrality(idx, highspy.HighsVarType.kInteger)

    prime_to_edges = {}
    for idx, (supp, _) in enumerate(edges):
        for p in supp:
            prime_to_edges.setdefault(p, []).append(idx)

    for eidxs in prime_to_edges.values():
        h.addRow(0.0, 1.0, len(eidxs), eidxs, [1.0] * len(eidxs))

    h.run()
    status = h.getModelStatus()
    if status != highspy.HighsModelStatus.kOptimal:
        raise RuntimeError(f"HiGHS non-optimal at n={n}: {status}")
    obj = round(h.getObjectiveValue())
    return base + obj, len(edges), n_omega3


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    raw = gzip.decompress((root / "data" / "a186736_1_100000.txt.gz").read_bytes()).decode("ascii")
    ref = {int(a): int(b) for a, b in (line.split() for line in raw.splitlines())}

    checkpoints = [
        20, 50, 100, 110, 175, 200, 500, 1000, 2000, 2500,
        5000, 10000, 20000, 25000, 50000, 75000, 100000,
    ]
    t0 = time.time()
    for n in checkpoints:
        g_milp, ne, no3 = solve_full_hypergraph(n)
        if g_milp != ref[n]:
            raise SystemExit(f"MISMATCH at n={n}: highs={g_milp} ref={ref[n]}")
        print(f"HIGHS_EXACT n={n} G={g_milp} pos_edges={ne} pos_omega3={no3} MATCH")
    print(f"ENGINE_B2_ALL_MATCH ({len(checkpoints)} checkpoints, t={time.time() - t0:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
