# Erdős Problem #879: Exact Values of $G(n)$ (`A186736`) and Strict Universal Exclusion Through $n = 100{,}000$

> **Claim scope:** Partial result (exact finite computation with elementary integer primal–dual certificates). Does **not** settle Part I of [Erdős Problem #879](https://www.erdosproblems.com/879) ($G(n) > H(n) - n^{1+o(1)}$ for all $n$), which remains open.

## Overview

For an integer $n \ge 1$, let $G(n)$ ([OEIS A186736](https://oeis.org/A186736)) be the maximum possible sum of a pairwise coprime subset $A \subseteq \{1, 2, \dots, n\}$, and let
$$H(n) = \sum_{p < n} p + n\,\pi(\lfloor\sqrt{n}\rfloor).$$
Erdős Problem #879 asks:
1. *(Open)* Is $G(n) > H(n) - n^{1+o(1)}$ for every $n$?
2. *(Disproved asymptotically)* Must an optimal set eventually contain an integer with $\ge k$ distinct prime factors?

### Prior Work & Credits

- **OEIS [A186736](https://oeis.org/A186736)** (Matt Ready, `b186736.txt`): exact values of $G(n)$ for $1 \le n \le 2{,}500$ ($G(2{,}500) = 455{,}192$).
- **Erdős Problem a Day [working report #879](https://erdosproblemaday.com/report/879)** (July 2026): proved the baseline-plus-hypermatching reduction, verified $G(n) = G_{\le 2}(n)$ for every $1 \le n \le 5{,}000$ ($G(5{,}000) = 1{,}636{,}901$) plus isolated samples through $500{,}000$, and noted that naive prefix rebuilding through $20{,}000$ would cost $0.5\text{--}2$ core-hours.
- **Kenta Kitamura** ([`KitaKen1/erdos-879-lean`](https://github.com/KitaKen1/erdos-879-lean), Sept 2026): Lean 4 proof disproving Part II asymptotically (every element of every optimal set has $\omega(a) \le 2$ for all sufficiently large $n$).
- **Tuna Övül** ([`tunaovul/erdos879-coprime-structure-lean`](https://github.com/tunaovul/erdos879-coprime-structure-lean), Dec 2026): Lean 4 proof that for all sufficiently large $n$, no element of any optimal set is divisible by two distinct small primes $p, r \le \sqrt{n}$ (the Project Euler 355 folklore structure theorem).
- **0143g** ([`0143g/erdos-879`](https://github.com/0143g/erdos-879), Nov 2026): proved Part I for almost all $n$ (and evaluated $G(n)$ at $n = 10^3, 10^4, 10^5, 10^6$).

## Main Computational Results

Using an **elementary integer primal–dual certificate** (no hypergraph-reduction or floating-point assumptions in the certificate check), we certify for **every single integer $1 \le n \le$ <!-- const:N_MAX -->100000<!-- /const -->**:

1. **Complete exact table of $G(n)$ (`A186736`) for $1 \le n \le$ <!-- const:N_MAX -->100000<!-- /const -->** — extending OEIS `A186736` ($n \le$ <!-- const:OEIS_BASELINE_MAX -->2500<!-- /const -->) by **<!-- const:NEW_TERMS_OVER_OEIS -->97500<!-- /const --> new consecutive exact terms** ($40\times$ reach) and extending the EPAD working report's all-$n$ range ($n \le$ <!-- const:EPAD_REPORT_MAX -->5000<!-- /const -->) by **<!-- const:NEW_TERMS_OVER_EPAD -->95000<!-- /const --> consecutive exact terms** ($20\times$ reach).
2. **Strict universal exclusion of $\omega(m) \ge 3$ and two-small-prime composites with ZERO exceptions for all $1 \le n \le$ <!-- const:N_MAX -->100000<!-- /const -->:**
   For every $1 \le n \le$ <!-- const:N_MAX -->100000<!-- /const -->, there exist non-negative integer prime weights $u_p \in \mathbb{Z}_{\ge 0}$ ($p \le n$) and a pairwise coprime witness $A \subseteq \{1, \dots, n\}$ whose elements are $1$, prime powers $P_n(p)$, and bipartite products $p^a q$ ($p \le \sqrt{n} < q$), such that
   $$\sum_{a \in A} a \;=\; 1 + \sum_{p \le n} u_p \;=\; G(n), \qquad \sum_{p \mid m} u_p \;\ge\; m \quad \forall\, 2 \le m \le n,$$
   and moreover
   $$\sum_{p \mid m} u_p \;\ge\; m + 1 \quad \text{strictly}$$
   for **every** $m \le n$ with $\omega(m) \ge 3$ (**<!-- const:TIES_OMEGA3_UP_TO_100000 -->0<!-- /const --> ties** across $1 \le n \le$ <!-- const:N_MAX -->100000<!-- /const -->) and for **every** $m \le n$ divisible by two distinct small primes $p, r \le \sqrt{n}$ (**<!-- const:TIES_TWOSMALL_UP_TO_100000 -->0<!-- /const --> ties** across $1 \le n \le$ <!-- const:N_MAX -->100000<!-- /const -->).

### Elementary 2-Line Proof of Optimality & Strict Exclusion

For any pairwise coprime subset $B \subseteq \{1, \dots, n\}$, the prime factor sets $\{p : p \mid b\}$ for $b \in B \setminus \{1\}$ are pairwise disjoint, and $u_p \ge 0$ for all $p \le n$. Hence:
$$\sum_{b \in B} b \;\le\; 1 + \sum_{b \in B \setminus \{1\}} \sum_{p \mid b} u_p - \sum_{b \in B \setminus \{1\}} \Bigl(\sum_{p \mid b} u_p - b\Bigr) \;\le\; 1 + \sum_{p \le n} u_p - \sum_{b \in B \setminus \{1\}} \Bigl(\sum_{p \mid b} u_p - b\Bigr).$$
- Since $\sum_{p \mid b} u_p - b \ge 0$ for every $2 \le b \le n$, we get $\sum_{b \in B} b \le 1 + \sum_{p \le n} u_p = \sum_{a \in A} a$, proving $G(n) = \sum_{a \in A} a$ directly from definitions.
- Whenever $\sum_{p \mid m} u_p \ge m + 1$, including $m$ in $B$ forces $\sum_{b \in B} b \le G(n) - 1 < G(n)$, so **$m$ cannot belong to ANY optimal admissible set for $n$**.

Consequently, **every** optimal admissible set for every $1 \le n \le$ <!-- const:N_MAX -->100000<!-- /const --> consists exclusively of $1$, prime powers, and products $p^a q$ with $p \le \sqrt{n} < q$ (verifying the Project Euler 355 / Kitamura / Övül structural property with zero finite exceptions up to $100{,}000$), and the natural hypergraph set-packing LP relaxation is **integrally exact** with an exact integer dual for every $n \le 100{,}000$.

### Selected Exact Values & Milestones

| $n$ | Exact $G(n)$ | Source / Status |
|---:|---:|---|
| 2,500 | <!-- const:G_2500 -->455192<!-- /const --> | OEIS `A186736` endpoint (2,500/2,500 exact match) |
| 5,000 | <!-- const:G_5000 -->1636901<!-- /const --> | EPAD `/report/879` all-$n$ endpoint (exact match) |
| 10,000 | <!-- const:G_10000 -->5972790<!-- /const --> | All-$n$ certified (matches EPAD & `0143g` sample) |
| 20,000 | <!-- const:G_20000 -->21825995<!-- /const --> | All-$n$ certified (matches EPAD sample) |
| 25,000 | <!-- const:G_25000 -->33298919<!-- /const --> | All-$n$ certified (new milestone) |
| 50,000 | <!-- const:G_50000 -->123340388<!-- /const --> | All-$n$ certified (matches EPAD sample) |
| 75,000 | <!-- const:G_75000 -->266312103<!-- /const --> | All-$n$ certified (new milestone) |
| 100,000 | <!-- const:G_100000 -->460762887<!-- /const --> | All-$n$ certified ($H(n)-G(n) =$ <!-- const:DEFICIT_100000 -->133650<!-- /const -->; min dual slack $\omega \ge 3$: <!-- const:MIN_SLACK_OMEGA3_100000 -->93438<!-- /const -->, two-small: <!-- const:MIN_SLACK_TWOSMALL_100000 -->90569<!-- /const -->) |

- Full 100,000-term exact table: [`data/a186736_1_100000.txt.gz`](data/a186736_1_100000.txt.gz) (uncompressed SHA-256 prefix: `<!-- const:TABLE_SHA256_PREFIX -->a314512a88d5025f<!-- /const -->`).
- Self-certifying primal+dual JSON certificates for <!-- const:CERTIFICATES_VERIFIED -->17<!-- /const --> milestones ($n = 20$ through $n = 100{,}000$): [`witnesses.json`](witnesses.json).

## Triple-Independent Verification

1. **Engine A ([`engines/cert_engine_a.c`](engines/cert_engine_a.c)):** Dense Hungarian matrix matching + linear-SPF DP over every $2 \le m \le n$ across all $1 \le n \le 100{,}000$ (`100,000/100,000` certified, `0` fallbacks, `0` ties for $\omega \ge 3$ or two small primes, `46.2s`).
2. **Engine B1 ([`engines/cert_engine_b_mcmf.c`](engines/cert_engine_b_mcmf.c)):** Independent Primal–Dual Successive Shortest Path Min-Cost Max-Flow (Johnson potentials + binary-heap Dijkstra) + independent additive prime-sieve verification across all $1 \le n \le 100{,}000$ (`100,000/100,000` certified, `0` failures, `0` differences vs. Engine A).
3. **Engine B2 ([`engines/engine_b2_highs.py`](engines/engine_b2_highs.py)):** Unrestricted full hypergraph set-packing MILP via HiGHS including **all** positive-gain supports $R$ with $|R| \ge 2$ (both small-small pairs and $\omega \ge 3$ hyperedges, e.g. $4{,}072$ positive $\omega \ge 3$ supports at $n = 100{,}000$) — exact `0`-diff agreement at all 17 milestone values through $n = 100{,}000$.
4. **Standalone stdlib verifier ([`verify.py`](verify.py)) & independent cross-checker ([`independent/crosscheck.py`](independent/crosscheck.py)):**

```sh
python3 verify.py
python3 verify.py --self-test
python3 independent/crosscheck.py
```

- `verify.py` uses Python's standard library only, verifies all 17 milestone primal+dual certificates directly against every $2 \le m \le n$ (including strict exclusion of $\omega(m) \ge 3$ and two-small-prime composites), runs a pure-Python bitmask DP on $1 \le n \le 25$, checks the full 100,000-term table for contiguity, monotonicity, and OEIS/EPAD checkpoints, and passes planted-fault negative controls (`--self-test` / `--self-test-violation` exit `10`).
- `independent/crosscheck.py` independently audits all 17 milestone certificates by trial division / additive sieve and compiles & runs both C engines on $1 \le n \le 5{,}000$.
