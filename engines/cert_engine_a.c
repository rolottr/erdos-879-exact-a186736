#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXN 100005
#define MAXP 10000
#define MAXL 100
#define MAXR 4500

static int spf[MAXN];
static uint8_t omega[MAXN];
static int primes[MAXP];
static int n_primes = 0;

static void sieve(int N) {
    for (int i = 0; i <= N; i++) { spf[i] = 0; omega[i] = 0; }
    for (int i = 2; i <= N; i++) {
        if (spf[i] == 0) {
            spf[i] = i;
            omega[i] = 1;
            primes[n_primes++] = i;
        }
        for (int j = 0; j < n_primes; j++) {
            int p = primes[j];
            if (p > spf[i] || (long long)i * p > N) break;
            int m = i * p;
            spf[m] = p;
            omega[m] = (spf[i] == p) ? omega[i] : (uint8_t)(omega[i] + 1);
        }
    }
}

static inline int max_pow_le(int p, int n) {
    long long v = p;
    while (v * p <= n) v *= p;
    return (int)v;
}

static inline int best_pair_val(int p, int q, int n) {
    int lim = n / q;
    if (lim < p) return 0;
    long long v = p;
    while (v * p <= lim) v *= p;
    return (int)(v * q);
}

static int64_t W_mat[MAXL + 1][MAXR + 1];
static int64_t hu_u[MAXL + 1], hu_v[MAXR + 1];
static int hu_p[MAXR + 1], hu_way[MAXR + 1];
static int64_t hu_minv[MAXR + 1];
static uint8_t hu_used[MAXR + 1];

static int64_t hungarian_max(int L, int R, int *row_match) {
    int C = R + L;
    for (int i = 1; i <= L; i++) {
        for (int j = R + 1; j <= C; j++) W_mat[i][j] = 0;
    }
    for (int i = 0; i <= L; i++) hu_u[i] = 0;
    for (int j = 0; j <= C; j++) { hu_v[j] = 0; hu_p[j] = 0; hu_way[j] = 0; }

    for (int i = 1; i <= L; i++) {
        hu_p[0] = i;
        int j0 = 0;
        for (int j = 0; j <= C; j++) {
            hu_minv[j] = (1LL << 60);
            hu_used[j] = 0;
        }
        do {
            hu_used[j0] = 1;
            int i0 = hu_p[j0];
            int64_t delta = (1LL << 60);
            int j1 = 0;
            for (int j = 1; j <= C; j++) {
                if (!hu_used[j]) {
                    int64_t cur = -W_mat[i0][j] - hu_u[i0] - hu_v[j];
                    if (cur < hu_minv[j]) {
                        hu_minv[j] = cur;
                        hu_way[j] = j0;
                    }
                    if (hu_minv[j] < delta) {
                        delta = hu_minv[j];
                        j1 = j;
                    }
                }
            }
            for (int j = 0; j <= C; j++) {
                if (hu_used[j]) {
                    hu_u[hu_p[j]] += delta;
                    hu_v[j] -= delta;
                } else {
                    hu_minv[j] -= delta;
                }
            }
            j0 = j1;
        } while (hu_p[j0] != 0);
        do {
            int j1 = hu_way[j0];
            hu_p[j0] = hu_p[j1];
            j0 = j1;
        } while (j0);
    }

    for (int i = 1; i <= L; i++) row_match[i] = 0;
    int64_t ans = 0;
    for (int j = 1; j <= C; j++) {
        if (hu_p[j] > 0) {
            row_match[hu_p[j]] = (j <= R) ? j : 0;
            ans += W_mat[hu_p[j]][j];
        }
    }
    return ans;
}

static int64_t u_prime[MAXN];
static int64_t dp_sum[MAXN];
static uint8_t dp_small_cnt[MAXN];
static int q_col[MAXN];
static int col_q[MAXR + 1];
static int row_p[MAXL + 1];
static int row_P[MAXL + 1];
static uint8_t prime_used[MAXN];

typedef struct { int q; int64_t d; } Cand;

static int try_certify(int n, int64_t *out_G, int *out_fail_m,
                       int *out_tie_omega3, int *out_tie_two_small,
                       int *out_max_R) {
    int L = 0;
    int64_t base_sum = 1;
    int n_p_le_n = 0;

    for (int idx = 0; idx < n_primes; idx++) {
        int p = primes[idx];
        if (p > n) break;
        n_p_le_n++;
        int P = max_pow_le(p, n);
        u_prime[p] = P;
        base_sum += P;
        if ((long long)p * p <= n) {
            L++;
            row_p[L] = p;
            row_P[L] = P;
        }
    }

    *out_tie_omega3 = 0;
    *out_tie_two_small = 0;

    if (L == 0) {
        *out_G = base_sum;
        return 1;
    }

    /* For each small prime p, collect the TOP (L + 2) large primes q > sqrt(n) by delta */
    int R = 0;
    int K_top = L + 2;
    Cand top[MAXL + 8];
    for (int i = 1; i <= L; i++) {
        int p = row_p[i];
        int P = row_P[i];
        int n_top = 0;
        for (long long pa = p; pa <= n; pa *= p) {
            int lim = n / (int)pa;
            int lo = 0, hi = n_p_le_n - 1, pos = -1;
            while (lo <= hi) {
                int mid = (lo + hi) >> 1;
                if (primes[mid] <= lim) { pos = mid; lo = mid + 1; }
                else hi = mid - 1;
            }
            int scanned = 0;
            while (pos >= 0 && scanned < K_top) {
                int q = primes[pos];
                if ((long long)q * q <= n) break;
                int64_t delta = pa * (int64_t)q - P - q;
                if (delta <= 0) break;
                /* Maintain top K_top by delta (insertion, small K_top <= 70) */
                if (n_top == K_top && delta <= top[n_top - 1].d) break;
                /* Check if q already in top (a smaller power could have smaller delta, ignore duplicates) */
                int dup = 0;
                for (int t = 0; t < n_top; t++) {
                    if (top[t].q == q) {
                        dup = 1;
                        if (delta > top[t].d) {
                            top[t].d = delta;
                            while (t > 0 && top[t].d > top[t - 1].d) {
                                Cand tmp = top[t]; top[t] = top[t - 1]; top[t - 1] = tmp; t--;
                            }
                        }
                        break;
                    }
                }
                if (!dup) {
                    int ins = (n_top < K_top) ? n_top++ : (K_top - 1);
                    top[ins].q = q;
                    top[ins].d = delta;
                    while (ins > 0 && top[ins].d > top[ins - 1].d) {
                        Cand tmp = top[ins]; top[ins] = top[ins - 1]; top[ins - 1] = tmp; ins--;
                    }
                }
                scanned++;
                pos--;
            }
        }
        for (int t = 0; t < n_top; t++) {
            int q = top[t].q;
            if (q_col[q] == 0) {
                if (R >= MAXR - MAXL - 2) { *out_fail_m = -2; return 0; }
                R++;
                q_col[q] = R;
                col_q[R] = q;
            }
        }
    }
    if (R > *out_max_R) *out_max_R = R;

    if (R == 0) {
        dp_sum[1] = 0; dp_small_cnt[1] = 0;
        for (int m = 2; m <= n; m++) {
            int p = spf[m], r = m / p;
            if (spf[r] == p) {
                dp_sum[m] = dp_sum[r];
                dp_small_cnt[m] = dp_small_cnt[r];
            } else {
                dp_sum[m] = dp_sum[r] + u_prime[p];
                dp_small_cnt[m] = dp_small_cnt[r] + (((long long)p * p <= n) ? 1 : 0);
            }
            if (dp_sum[m] < m) { *out_fail_m = m; return 0; }
            if (dp_sum[m] == m) {
                if (omega[m] >= 3) *out_tie_omega3 = m;
                if (dp_small_cnt[m] >= 2) *out_tie_two_small = m;
            }
        }
        *out_G = base_sum;
        return 1;
    }

    for (int i = 1; i <= L; i++) {
        int p = row_p[i];
        int P = row_P[i];
        for (int j = 1; j <= R; j++) {
            int q = col_q[j];
            int val = best_pair_val(p, q, n);
            int64_t d = (int64_t)val - P - q;
            W_mat[i][j] = (d > 0) ? d : 0;
        }
    }

    int row_match[MAXL + 1];
    int64_t gain = hungarian_max(L, R, row_match);

    int64_t shift = (1LL << 60);
    for (int j = R + 1; j <= R + L; j++) {
        int64_t dj = -hu_v[j];
        if (dj < shift) shift = dj;
    }

    int64_t dual_sum = 0;
    int ok = 1;
    for (int i = 1; i <= L; i++) {
        int64_t ai = -hu_u[i] + shift;
        if (ai < 0) ok = 0;
        u_prime[row_p[i]] = row_P[i] + ai;
        dual_sum += ai;
    }
    for (int j = 1; j <= R; j++) {
        int64_t bj = -hu_v[j] - shift;
        if (bj < 0) ok = 0;
        u_prime[col_q[j]] = col_q[j] + bj;
        dual_sum += bj;
    }

    /* Independently reconstruct primal sum and check pairwise coprimality */
    int64_t primal_sum = 1;
    for (int i = 1; i <= L; i++) {
        int j = row_match[i];
        int p = row_p[i];
        if (j > 0 && W_mat[i][j] > 0) {
            int q = col_q[j];
            if (prime_used[p] || prime_used[q]) ok = 0;
            prime_used[p] = 1;
            prime_used[q] = 1;
            int val = best_pair_val(p, q, n);
            if (val <= 0 || val > n) ok = 0;
            primal_sum += val;
        }
    }
    for (int idx = 0; idx < n_p_le_n; idx++) {
        int p = primes[idx];
        if (!prime_used[p]) primal_sum += max_pow_le(p, n);
        else prime_used[p] = 0;
    }

    for (int j = 1; j <= R; j++) q_col[col_q[j]] = 0;

    if (!ok || dual_sum != gain || primal_sum != base_sum + dual_sum) {
        *out_fail_m = -1;
        return 0;
    }

    dp_sum[1] = 0; dp_small_cnt[1] = 0;
    for (int m = 2; m <= n; m++) {
        int p = spf[m], r = m / p;
        if (spf[r] == p) {
            dp_sum[m] = dp_sum[r];
            dp_small_cnt[m] = dp_small_cnt[r];
        } else {
            dp_sum[m] = dp_sum[r] + u_prime[p];
            dp_small_cnt[m] = dp_small_cnt[r] + (((long long)p * p <= n) ? 1 : 0);
        }
        if (dp_sum[m] < m) {
            *out_fail_m = m;
            return 0;
        }
        if (dp_sum[m] == m) {
            if (omega[m] >= 3) *out_tie_omega3 = m;
            if (dp_small_cnt[m] >= 2) *out_tie_two_small = m;
        }
    }

    *out_G = primal_sum;
    return 1;
}

int main(int argc, char **argv) {
    int n_lo = (argc >= 2) ? atoi(argv[1]) : 1;
    int n_hi = (argc >= 3) ? atoi(argv[2]) : 50000;
    const char *out_path = (argc >= 4) ? argv[3] : NULL;

    sieve(n_hi);
    FILE *out = out_path ? fopen(out_path, "w") : NULL;

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    int certified = 0, fallback = 0, ties_o3 = 0, ties_2s = 0, max_R = 0;
    for (int n = n_lo; n <= n_hi; n++) {
        int64_t G = 0;
        int fm = 0, to3 = 0, t2s = 0;
        int ok = try_certify(n, &G, &fm, &to3, &t2s, &max_R);
        if (ok) {
            certified++;
            if (to3) {
                ties_o3++;
                if (ties_o3 <= 15) printf("TIE_OMEGA3 n=%d m=%d\n", n, to3);
            }
            if (t2s) {
                ties_2s++;
                if (ties_2s <= 15) printf("TIE_TWOSMALL n=%d m=%d\n", n, t2s);
            }
            if (out) fprintf(out, "%d %lld\n", n, (long long)G);
        } else {
            fallback++;
            printf("FALLBACK n=%d fail_m=%d\n", n, fm);
        }
        if (n == 5000 || n == 10000 || n == 20000 || n == 25000 || n == 50000 || n == 75000 || n == 100000) {
            printf("CHECKPOINT n=%d G=%lld ok=%d max_R=%d\n", n, (long long)G, ok, max_R);
            fflush(stdout);
        }
    }
    if (out) fclose(out);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("SUMMARY [%d..%d] certified=%d fallback=%d ties_o3=%d ties_2s=%d max_R=%d t=%.3fs\n",
           n_lo, n_hi, certified, fallback, ties_o3, ties_2s, max_R, sec);
    return 0;
}
