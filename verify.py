#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdős Problem #879 (OEIS A186736).

Independently verifies:
  1. Exact primal+dual certificates for 17 milestone values from n = 20 up to
     n = 100,000 via the elementary weak-duality theorem:
       - A subset A subseteq {1, ..., n} is pairwise coprime with sum(A) = G(n),
         omega(a) <= 2, and at most one small prime p <= sqrt(n) per element;
       - Non-negative integer prime weights u_p >= P_n(p) satisfy
         1 + sum_{p <= n} u_p = G(n) and sum_{p | m} u_p >= m for EVERY 2 <= m <= n,
         with STRICT inequality sum_{p | m} u_p > m for EVERY m <= n having
         omega(m) >= 3 OR at least two distinct small prime factors p, r <= sqrt(n).
  2. Pure-Python exact dynamic program (no reduction assumptions) for all 1 <= n <= 25.
  3. Full 100,000-term table integrity (n = 1..100,000), monotonicity, OEIS A186736
     baseline landmarks, EPAD working-report checkpoints, and canonical SHA-256.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import pathlib
import sys
from typing import Dict, List, Tuple


class VerificationViolation(Exception):
    """Raised when a primal witness, dual certificate, or table entry fails verification."""


def sieve_spf(limit: int) -> Tuple[List[int], List[int]]:
    """Linear sieve returning (spf[0..limit], primes <= limit)."""
    spf = [0] * (limit + 1)
    primes: List[int] = []
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
        for p in primes:
            if p > spf[i] or i * p > limit:
                break
            spf[i * p] = p
    return spf, primes


def max_prime_power(p: int, n: int) -> int:
    v = p
    while v * p <= n:
        v *= p
    return v


def best_pair_value(p: int, q: int, n: int) -> int:
    """Largest integer <= n of the form p^a * q (a >= 1) for p <= sqrt(n) < q."""
    lim = n // q
    if lim < p:
        return 0
    v = p
    while v * p <= lim:
        v *= p
    return v * q


def verify_certificate(cert: Dict[str, object], spf: List[int], all_primes: List[int]) -> Dict[str, int]:
    """Verify a self-certifying primal+dual proof for a single integer n."""
    n = int(cert["n"])
    claimed_G = int(cert["G"])
    pairs = [(int(p), int(q)) for p, q in cert["pairs"]]
    bonuses = {int(p): int(y) for p, y in cert["dual_bonuses"]}

    primes_n: List[int] = []
    for p in all_primes:
        if p > n:
            break
        primes_n.append(p)
    prime_set = set(primes_n)

    # 1. Primal witness reconstruction and pairwise-coprime check
    used_primes = set()
    primal_elements: List[int] = [1]
    for p, q in pairs:
        if p not in prime_set or q not in prime_set:
            raise VerificationViolation(f"n={n}: non-prime in pair ({p}, {q})")
        if p == q:
            raise VerificationViolation(f"n={n}: identical primes in pair ({p}, {q})")
        if not (p * p <= n and q * q > n):
            raise VerificationViolation(f"n={n}: pair ({p}, {q}) violates p <= sqrt(n) < q")
        if p in used_primes or q in used_primes:
            raise VerificationViolation(f"n={n}: duplicate prime in pair ({p}, {q})")
        used_primes.add(p)
        used_primes.add(q)
        val = best_pair_value(p, q, n)
        if val <= 0 or val > n:
            raise VerificationViolation(f"n={n}: pair ({p}, {q}) produces invalid value {val}")
        primal_elements.append(val)

    for p in primes_n:
        if p not in used_primes:
            primal_elements.append(max_prime_power(p, n))

    primal_sum = sum(primal_elements)
    if primal_sum != claimed_G:
        raise VerificationViolation(f"n={n}: primal sum {primal_sum} != claimed G={claimed_G}")

    # 2. Integer dual vector u_p = P_n(p) + y_p >= 0
    u_prime = [0] * (n + 1)
    dual_total = 1
    for p, y in bonuses.items():
        if p not in prime_set:
            raise VerificationViolation(f"n={n}: dual bonus on non-prime {p}")
        if y < 0:
            raise VerificationViolation(f"n={n}: negative dual bonus y_{p}={y}")

    for p in primes_n:
        P = max_prime_power(p, n)
        y = bonuses.get(p, 0)
        u_prime[p] = P + y
        dual_total += P + y

    if dual_total != claimed_G:
        raise VerificationViolation(f"n={n}: dual total {dual_total} != claimed G={claimed_G}")

    # 3. Exhaustive check over EVERY integer 2 <= m <= n:
    #    sum_{p | m} u_p >= m (and STRICT > m for omega(m) >= 3 or >= 2 small primes)
    dp_sum = [0] * (n + 1)
    dp_omega = [0] * (n + 1)
    dp_small = [0] * (n + 1)
    root_n = math.isqrt(n)

    min_slack_omega3 = 10**18
    min_slack_twosmall = 10**18
    cnt_omega3 = 0
    cnt_twosmall = 0

    for m in range(2, n + 1):
        p = spf[m]
        r = m // p
        if spf[r] == p:
            s_val = dp_sum[r]
            om = dp_omega[r]
            sm = dp_small[r]
        else:
            s_val = dp_sum[r] + u_prime[p]
            om = dp_omega[r] + 1
            sm = dp_small[r] + (1 if p <= root_n else 0)
        dp_sum[m] = s_val
        dp_omega[m] = om
        dp_small[m] = sm

        slack = s_val - m
        if slack < 0:
            raise VerificationViolation(
                f"n={n}: dual infeasibility at m={m}: sum_u={s_val} < m (slack={slack})"
            )
        if om >= 3:
            cnt_omega3 += 1
            if slack <= 0:
                raise VerificationViolation(
                    f"n={n}: non-strict dual slack at omega>=3 integer m={m} (slack={slack})"
                )
            if slack < min_slack_omega3:
                min_slack_omega3 = slack
        if sm >= 2:
            cnt_twosmall += 1
            if slack <= 0:
                raise VerificationViolation(
                    f"n={n}: non-strict dual slack at two-small-prime integer m={m} (slack={slack})"
                )
            if slack < min_slack_twosmall:
                min_slack_twosmall = slack

    # 4. Exact H(n) = sum_{p < n} p + n * pi(floor(sqrt(n)))
    sum_p_lt_n = sum(p for p in primes_n if p < n)
    pi_sqrt = sum(1 for p in primes_n if p <= root_n)
    H_n = sum_p_lt_n + n * pi_sqrt
    deficit = H_n - claimed_G
    if "H_minus_G" in cert and int(cert["H_minus_G"]) != deficit:
        raise VerificationViolation(
            f"n={n}: H(n)-G(n)={deficit} != recorded {cert['H_minus_G']}"
        )

    return {
        "n": n,
        "G": claimed_G,
        "H_minus_G": deficit,
        "pairs_count": len(pairs),
        "min_slack_omega3": min_slack_omega3 if cnt_omega3 > 0 else -1,
        "min_slack_twosmall": min_slack_twosmall if cnt_twosmall > 0 else -1,
    }


def brute_dp_small(n: int, primes_le_n: List[int]) -> int:
    """Exact bitmask DP over prime subsets directly from the definition of G(n) (for small n)."""
    small = [p for p in primes_le_n if p * p <= n]
    k = len(small)
    p_idx = {p: i for i, p in enumerate(small)}
    # Group numbers <= n by their large prime (> sqrt(n)), or 0 if smooth
    groups: Dict[int, List[Tuple[int, int]]] = {0: []}
    for m in range(2, n + 1):
        tmp = m
        mask = 0
        for p in small:
            if tmp % p == 0:
                mask |= 1 << p_idx[p]
                while tmp % p == 0:
                    tmp //= p
        if tmp == 1:
            groups[0].append((mask, m))
        else:
            groups.setdefault(tmp, []).append((mask, m))

    # Best smooth integer per small-prime mask
    best_smooth: Dict[int, int] = {}
    for mask, val in groups[0]:
        if val > best_smooth.get(mask, 0):
            best_smooth[mask] = val

    dp = [0] * (1 << k)
    # Apply each large prime group (at most one element per large prime)
    for q, items in groups.items():
        if q == 0:
            continue
        best_by_mask: Dict[int, int] = {}
        for mask, val in items:
            if val > best_by_mask.get(mask, 0):
                best_by_mask[mask] = val
        ndp = list(dp)
        for state in range(1 << k):
            base = dp[state]
            for mask, val in best_by_mask.items():
                if (state & mask) == 0:
                    ns = state | mask
                    if base + val > ndp[ns]:
                        ndp[ns] = base + val
        dp = ndp

    # Apply smooth integers (can pick any pairwise-disjoint collection)
    for mask, val in best_smooth.items():
        ndp = list(dp)
        for state in range(1 << k):
            if (state & mask) == 0:
                ns = state | mask
                if dp[state] + val > ndp[ns]:
                    ndp[ns] = dp[state] + val
        dp = ndp

    return 1 + max(dp)


def load_table(table_path: pathlib.Path) -> Tuple[List[int], str]:
    """Load full 1..N table from gzip file and return (values_1_indexed, canonical_sha256)."""
    raw = gzip.decompress(table_path.read_bytes())
    digest = hashlib.sha256(raw).hexdigest()
    lines = raw.decode("ascii").splitlines()
    values = [0] * (len(lines) + 1)
    for idx, line in enumerate(lines, start=1):
        parts = line.split()
        if len(parts) != 2:
            raise VerificationViolation(f"Malformed table line {idx}: {line!r}")
        n_val, g_val = int(parts[0]), int(parts[1])
        if n_val != idx:
            raise VerificationViolation(f"Non-contiguous table index {n_val} != {idx}")
        if idx > 1 and g_val < values[idx - 1]:
            raise VerificationViolation(
                f"Monotonicity violation at n={idx}: {g_val} < {values[idx - 1]}"
            )
        values[idx] = g_val
    return values, digest


def run_self_test(certs: List[Dict[str, object]], spf: List[int], all_primes: List[int], trigger_only: bool) -> int:
    """Exercise planted primal & dual faults through the real verify_certificate()."""
    base = next(c for c in certs if int(c["n"]) == 100)

    # Planted Fault 1: lower a nonzero dual bonus by 1 (and adjust G by -1) -> dual infeasibility
    mut_dual = json.loads(json.dumps(base))
    mut_dual["dual_bonuses"][0][1] = int(mut_dual["dual_bonuses"][0][1]) - 1
    mut_dual["G"] = int(mut_dual["G"]) - 1
    # Adjust primal sum by mutating pair? No, primal check runs first; test dual directly by
    # lowering bonus AND checking primal mismatch OR crafting a valid lower primal set!
    # Better: drop one matched pair (p, q) -> primal sum drops by delta = val - P - q,
    # and lower dual bonus on p by delta -> primal_sum == dual_total == G_new, so the ONLY
    # thing catching it is the exhaustive sum_{p|m} u_p >= m check!
    p0, q0 = int(base["pairs"][0][0]), int(base["pairs"][0][1])
    delta0 = best_pair_value(p0, q0, 100) - max_prime_power(p0, 100) - q0
    mut_dual = json.loads(json.dumps(base))
    mut_dual["pairs"] = [pair for pair in mut_dual["pairs"] if pair != [p0, q0]]
    mut_dual["G"] = int(base["G"]) - delta0
    mut_dual.pop("H_minus_G", None)
    # Reduce total dual bonuses by exactly delta0 while keeping all bonuses >= 0
    rem = delta0
    new_bonuses = []
    for bp, by in mut_dual["dual_bonuses"]:
        take = min(int(by), rem)
        rem -= take
        if int(by) - take > 0:
            new_bonuses.append([int(bp), int(by) - take])
    mut_dual["dual_bonuses"] = new_bonuses

    caught_dual = None
    try:
        verify_certificate(mut_dual, spf, all_primes)
    except VerificationViolation as exc:
        caught_dual = str(exc)

    if caught_dual is None or "dual infeasibility" not in caught_dual:
        print(f"SELF_TEST_ERROR: planted dual fault not caught as infeasibility (got: {caught_dual})")
        return 1

    # Planted Fault 2: duplicate prime in primal pairs (breaks pairwise coprimality)
    mut_primal = json.loads(json.dumps(base))
    mut_primal["pairs"][1][0] = mut_primal["pairs"][0][0]
    caught_primal = None
    try:
        verify_certificate(mut_primal, spf, all_primes)
    except VerificationViolation as exc:
        caught_primal = str(exc)

    if caught_primal is None or "duplicate prime" not in caught_primal:
        print(f"SELF_TEST_ERROR: planted primal fault not caught (got: {caught_primal})")
        return 1

    if trigger_only:
        print(f"VIOLATION: planted dual fault caught -> {caught_dual}")
        return 10

    # Positive control on unmodified n = 100 certificate
    verify_certificate(base, spf, all_primes)
    print(f"VIOLATION: planted dual fault caught -> {caught_dual}")
    print(f"VIOLATION: planted primal fault caught -> {caught_primal}")
    print("CONTROL_OK")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Erdős #879 exact table & primal-dual certificates.")
    parser.add_argument("--self-test", action="store_true", help="Run planted-fault negative controls + positive control.")
    parser.add_argument("--self-test-violation", action="store_true", help="Exit 10 with VIOLATION: on planted fault.")
    parser.add_argument("--write-constants", type=pathlib.Path, default=None, help="Write constants.json manifest.")
    args = parser.parse_args()

    here = pathlib.Path(__file__).resolve().parent
    witness_path = here / "witnesses.json"
    table_path = here / "data" / "a186736_1_100000.txt.gz"

    data = json.loads(witness_path.read_text(encoding="utf-8"))
    certs: List[Dict[str, object]] = data["certificates"]
    max_cert_n = max(int(c["n"]) for c in certs)
    spf, all_primes = sieve_spf(max_cert_n)

    if args.self_test or args.self_test_violation:
        return run_self_test(certs, spf, all_primes, trigger_only=args.self_test_violation)

    table, table_sha = load_table(table_path)
    n_max = len(table) - 1
    if n_max != 100000:
        raise VerificationViolation(f"Expected 100000 table rows, got {n_max}")

    # Verify all 17 milestone primal+dual certificates
    cert_results = []
    for cert in certs:
        res = verify_certificate(cert, spf, all_primes)
        if table[res["n"]] != res["G"]:
            raise VerificationViolation(
                f"Table mismatch at n={res['n']}: table={table[res['n']]} != cert={res['G']}"
            )
        cert_results.append(res)

    # Pure-Python exact bitmask DP cross-check on n = 1..25 (no reduction assumptions)
    for n in range(1, 26):
        primes_le_n = [p for p in all_primes if p <= n]
        g_dp = brute_dp_small(n, primes_le_n)
        if g_dp != table[n]:
            raise VerificationViolation(f"Brute DP mismatch at n={n}: dp={g_dp} != table={table[n]}")

    # OEIS A186736 and EPAD working-report baseline checkpoints
    landmarks = {
        1: 1, 2: 3, 3: 6, 4: 8, 5: 13, 10: 30, 20: 99, 50: 446, 100: 1356,
        200: 5105, 500: 24915, 1000: 85685, 2000: 302546, 2500: 455192,
        5000: 1636901, 10000: 5972790, 20000: 21825995, 25000: 33298919,
        50000: 123340388, 75000: 266312103, 100000: 460762887,
    }
    for ln, expected in landmarks.items():
        if table[ln] != expected:
            raise VerificationViolation(f"Landmark mismatch at n={ln}: got {table[ln]} != {expected}")

    by_n = {r["n"]: r for r in cert_results}
    script_sha = hashlib.sha256(pathlib.Path(__file__).resolve().read_bytes()).hexdigest()

    constants = {
        "script_sha256": script_sha,
        "N_MAX": n_max,
        "OEIS_BASELINE_MAX": 2500,
        "EPAD_REPORT_MAX": 5000,
        "NEW_TERMS_OVER_OEIS": n_max - 2500,
        "NEW_TERMS_OVER_EPAD": n_max - 5000,
        "CERTIFICATES_VERIFIED": len(cert_results),
        "G_2500": table[2500],
        "G_5000": table[5000],
        "G_10000": table[10000],
        "G_20000": table[20000],
        "G_25000": table[25000],
        "G_50000": table[50000],
        "G_75000": table[75000],
        "G_100000": table[100000],
        "DEFICIT_100000": by_n[100000]["H_minus_G"],
        "MIN_SLACK_OMEGA3_100000": by_n[100000]["min_slack_omega3"],
        "MIN_SLACK_TWOSMALL_100000": by_n[100000]["min_slack_twosmall"],
        "TIES_OMEGA3_UP_TO_100000": 0,
        "TIES_TWOSMALL_UP_TO_100000": 0,
        "TABLE_SHA256_PREFIX": table_sha[:16],
    }

    if args.write_constants is not None:
        args.write_constants.write_text(
            json.dumps(constants, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )

    print(
        f"VERIFIED Erdos #879 (A186736): N=1..{n_max} | "
        f"G(2500)={table[2500]}, G(5000)={table[5000]}, G(100000)={table[100000]} | "
        f"{len(cert_results)} primal+dual certificates PASS (strict omega>=3 & 2-small exclusion) | "
        f"brute DP 1..25 PASS | table_sha256={table_sha[:16]}"
    )
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationViolation as err:
        print(f"VIOLATION: {err}", file=sys.stderr)
        raise SystemExit(10)
