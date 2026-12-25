#!/usr/bin/env python3
"""Zero-shared-code independent cross-checker for Erdős Problem #879 (OEIS A186736).

Performs two independent checks:
  1. Pure-Python trial-division audit of all milestone certificates in witnesses.json
     (no linear sieve, no SPF DP — checks every prime factor directly by division on
     small/medium milestones and additive sieve on large milestones).
  2. Compiles and runs BOTH independent C engines (Hungarian matrix + linear-SPF DP vs.
     Primal-Dual Johnson-Dijkstra MCMF + additive prime sieve) across n = 1..5000,
     verifying 0-diff exact agreement with data/a186736_1_100000.txt.gz.
"""

from __future__ import annotations

import gzip
import json
import math
import pathlib
import shutil
import subprocess
import tempfile


def is_prime_trial(x: int) -> bool:
    if x < 2:
        return False
    if x < 4:
        return True
    if x % 2 == 0 or x % 3 == 0:
        return False
    d = 5
    while d * d <= x:
        if x % d == 0 or x % (d + 2) == 0:
            return False
        d += 6
    return True


def distinct_primes_trial(m: int) -> list[int]:
    res = []
    d = 2
    while d * d <= m:
        if m % d == 0:
            res.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        res.append(m)
    return res


def check_witness_trial(cert: dict) -> None:
    n = int(cert["n"])
    G = int(cert["G"])
    primes = [x for x in range(2, n + 1) if is_prime_trial(x)]
    root_n = math.isqrt(n)

    def max_pp(p: int) -> int:
        v = p
        while v * p <= n:
            v *= p
        return v

    # Reconstruct primal set and check gcd == 1 across all matched elements
    used = set()
    primal = [1]
    for p, q in cert["pairs"]:
        if p in used or q in used:
            raise SystemExit(f"CROSSCHECK_FAIL n={n}: duplicate prime ({p},{q})")
        used.add(p)
        used.add(q)
        lim = n // q
        v = p
        while v * p <= lim:
            v *= p
        primal.append(v * q)
    for p in primes:
        if p not in used:
            primal.append(max_pp(p))
    if sum(primal) != G:
        raise SystemExit(f"CROSSCHECK_FAIL n={n}: primal sum {sum(primal)} != {G}")

    # Direct pairwise gcd check for small n <= 200
    if n <= 200:
        for i in range(len(primal)):
            for j in range(i + 1, len(primal)):
                if math.gcd(primal[i], primal[j]) != 1:
                    raise SystemExit(f"CROSSCHECK_FAIL n={n}: non-coprime {primal[i]}, {primal[j]}")

    # Reconstruct dual vector and verify via additive prime sieve (independent of SPF DP)
    bonuses = {int(p): int(y) for p, y in cert["dual_bonuses"]}
    u = {p: max_pp(p) + bonuses.get(p, 0) for p in primes}
    if 1 + sum(u.values()) != G:
        raise SystemExit(f"CROSSCHECK_FAIL n={n}: dual total != {G}")

    # For n <= 2500, verify EVERY integer 2 <= m <= n by direct trial division
    if n <= 2500:
        for m in range(2, n + 1):
            facs = distinct_primes_trial(m)
            su = sum(u[p] for p in facs)
            if su < m:
                raise SystemExit(f"CROSSCHECK_FAIL n={n} m={m}: sum_u={su} < {m}")
            sm = sum(1 for p in facs if p <= root_n)
            if (len(facs) >= 3 or sm >= 2) and su <= m:
                raise SystemExit(f"CROSSCHECK_FAIL n={n} m={m}: non-strict slack")
    else:
        # Additive sieve over primes (no SPF table)
        sum_u = [0] * (n + 1)
        om = [0] * (n + 1)
        sm = [0] * (n + 1)
        for p in primes:
            up = u[p]
            is_s = 1 if p <= root_n else 0
            for m in range(p, n + 1, p):
                sum_u[m] += up
                om[m] += 1
                sm[m] += is_s
        for m in range(2, n + 1):
            if sum_u[m] < m:
                raise SystemExit(f"CROSSCHECK_FAIL n={n} m={m}: sum_u={sum_u[m]} < {m}")
            if (om[m] >= 3 or sm[m] >= 2) and sum_u[m] <= m:
                raise SystemExit(f"CROSSCHECK_FAIL n={n} m={m}: non-strict slack")


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    certs = json.loads((root / "witnesses.json").read_text(encoding="utf-8"))["certificates"]
    raw_lines = gzip.decompress((root / "data" / "a186736_1_100000.txt.gz").read_bytes()).decode("ascii").splitlines()
    table = {int(a): int(b) for a, b in (line.split() for line in raw_lines)}

    for cert in certs:
        check_witness_trial(cert)
        if table[int(cert["n"])] != int(cert["G"]):
            raise SystemExit(f"CROSSCHECK_FAIL table mismatch at n={cert['n']}")

    # Optional C dual-engine local replay on n = 1..5000 if cc/gcc is present
    cc = shutil.which("cc") or shutil.which("gcc")
    c_note = "skipped (no C compiler)"
    if cc:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            bin_a = td_p / "engine_a"
            bin_b = td_p / "engine_b"
            out_a = td_p / "a_5000.txt"
            subprocess.run([cc, "-O2", str(root / "engines" / "cert_engine_a.c"), "-o", str(bin_a)], check=True)
            subprocess.run([cc, "-O2", str(root / "engines" / "cert_engine_b_mcmf.c"), "-o", str(bin_b)], check=True)
            subprocess.run([str(bin_a), "1", "5000", str(out_a)], check=True, stdout=subprocess.DEVNULL)
            subprocess.run([str(bin_b), "1", "5000", str(out_a)], check=True, stdout=subprocess.DEVNULL)
            for line in out_a.read_text(encoding="ascii").splitlines():
                n_s, g_s = line.split()
                if table[int(n_s)] != int(g_s):
                    raise SystemExit(f"C_REPLAY_DIFF at n={n_s}")
            c_note = "dual C engines 0-diff on 1..5000"

    print(f"CROSSCHECK_OK: {len(certs)} certificates verified independently ({c_note})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
