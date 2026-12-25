#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/*
 * Independent Engine B1 for Erdos Problem #879 (OEIS A186736).
 * Uses:
 *  1) Sieve of Eratosthenes + additive prime-sieve dual verification (no spf DP).
 *  2) Primal-Dual Successive Shortest Path Min-Cost Flow with Johnson potentials
 *     + Dijkstra (completely independent of Engine A dense Hungarian matrix).
 *  3) Compares every single n in [n_lo..n_hi] against Engine A output and
 *     independently certifies G(n), G(n)=G_{<=2}(n), and strict universal exclusion
 *     of omega(m)>=3 and two-small-prime composites.
 */

#define MAXN 100005
#define MAXP 10000
#define MAXV 5000
#define MAXE 200000
#define INF64 (1LL << 58)

static uint8_t is_comp[MAXN];
static int primes[MAXP];
static int n_primes = 0;

static void simple_sieve(int N) {
    memset(is_comp, 0, (size_t)(N + 1));
    is_comp[0] = is_comp[1] = 1;
    for (int i = 2; (long long)i * i <= N; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= N; j += i) is_comp[j] = 1;
        }
    }
    n_primes = 0;
    for (int i = 2; i <= N; i++) {
        if (!is_comp[i]) primes[n_primes++] = i;
    }
}

typedef struct {
    int to, rev, cap;
    int64_t cost;
} Edge;

static Edge edges[MAXE];
static int head[MAXV];
static int next_e[MAXE];
static int e_cnt;

static void graph_init(int V) {
    for (int i = 0; i < V; i++) head[i] = -1;
    e_cnt = 0;
}

static void add_edge(int u, int v, int cap, int64_t cost) {
    edges[e_cnt] = (Edge){v, e_cnt + 1, cap, cost};
    next_e[e_cnt] = head[u];
    head[u] = e_cnt++;
    edges[e_cnt] = (Edge){u, e_cnt - 1, 0, -cost};
    next_e[e_cnt] = head[v];
    head[v] = e_cnt++;
}

static int64_t dist_arr[MAXV];
static int prev_v[MAXV], prev_e[MAXV];
static uint8_t vis[MAXV];

/* Binary min-heap for Dijkstra */
typedef struct { int64_t d; int v; } HNode;
static HNode heap[MAXE + MAXV];
static int h_sz;

static inline void h_push(int64_t d, int v) {
    int i = ++h_sz;
    while (i > 1 && d < heap[i >> 1].d) {
        heap[i] = heap[i >> 1];
        i >>= 1;
    }
    heap[i] = (HNode){d, v};
}

static inline HNode h_pop(void) {
    HNode ret = heap[1];
    HNode last = heap[h_sz--];
    int i = 1;
    while ((i << 1) <= h_sz) {
        int c = i << 1;
        if (c + 1 <= h_sz && heap[c + 1].d < heap[c].d) c++;
        if (last.d <= heap[c].d) break;
        heap[i] = heap[c];
        i = c;
    }
    heap[i] = last;
    return ret;
}

static int64_t solve_mcmf(int S, int T, int V, int L, int R, int64_t *pi) {
    /* Initial exact DAG potentials: pi[S]=0, pi[1..L]=0, pi[L+j]=min_i cost(i,j), pi[T]=min_j pi[L+j] */
    pi[S] = 0;
    for (int i = 1; i <= L; i++) pi[i] = 0;
    for (int j = 1; j <= R; j++) pi[L + j] = 0;
    for (int i = 1; i <= L; i++) {
        for (int e = head[i]; e != -1; e = next_e[e]) {
            if (edges[e].cap > 0) {
                int v = edges[e].to;
                if (edges[e].cost < pi[v]) pi[v] = edges[e].cost;
            }
        }
    }
    int64_t min_r = 0;
    for (int j = 1; j <= R; j++) {
        if (pi[L + j] < min_r) min_r = pi[L + j];
    }
    pi[T] = min_r;

    int64_t total_cost = 0;

    while (1) {
        for (int i = 0; i < V; i++) {
            dist_arr[i] = INF64;
            vis[i] = 0;
            prev_v[i] = -1;
        }
        dist_arr[S] = 0;
        h_sz = 0;
        h_push(0, S);

        while (h_sz > 0) {
            HNode cur = h_pop();
            int u = cur.v;
            if (vis[u]) continue;
            vis[u] = 1;
            for (int e = head[u]; e != -1; e = next_e[e]) {
                if (edges[e].cap > 0) {
                    int v = edges[e].to;
                    int64_t nd = cur.d + edges[e].cost + pi[u] - pi[v];
                    if (nd < dist_arr[v]) {
                        dist_arr[v] = nd;
                        prev_v[v] = u;
                        prev_e[v] = e;
                        h_push(nd, v);
                    }
                }
            }
        }

        int64_t D_cap = pi[S] - pi[T]; /* >= 0 */
        if (dist_arr[T] >= INF64 || dist_arr[T] >= D_cap) {
            /* Final potential adjustment so pi[T] == pi[S] while keeping rc >= 0 everywhere */
            for (int i = 0; i < V; i++) {
                int64_t add = (dist_arr[i] < D_cap) ? dist_arr[i] : D_cap;
                pi[i] += add;
            }
            break;
        }

        /* Augment along shortest path of negative true cost = dist_arr[T] - D_cap */
        total_cost += dist_arr[T] - D_cap;
        int64_t dT = dist_arr[T];
        for (int i = 0; i < V; i++) {
            int64_t add = (dist_arr[i] < dT) ? dist_arr[i] : dT;
            pi[i] += add;
        }
        for (int v = T; v != S; v = prev_v[v]) {
            int e = prev_e[v];
            edges[e].cap -= 1;
            edges[edges[e].rev].cap += 1;
        }
    }

    int64_t base_p = pi[S];
    for (int i = 0; i < V; i++) pi[i] -= base_p;
    return -total_cost;
}

static int64_t u_prime[MAXN];
static int q_node[MAXN];
static int node_q[MAXV];
static int small_p[128], small_P[128];
static int64_t pot_arr[MAXV];
static int64_t sum_u_arr[MAXN];
static uint8_t omega_arr[MAXN];
static uint8_t small_cnt_arr[MAXN];

static int verify_and_solve(int n, int64_t *out_G) {
    int L = 0, n_p_le_n = 0;
    int64_t base_sum = 1;
    for (int i = 0; i < n_primes; i++) {
        int p = primes[i];
        if (p > n) break;
        n_p_le_n++;
        long long P = p;
        while (P * p <= n) P *= p;
        u_prime[p] = P;
        base_sum += P;
        if ((long long)p * p <= n) {
            small_p[L] = p;
            small_P[L] = (int)P;
            L++;
        }
    }
    if (L == 0) {
        *out_G = base_sum;
        return 1;
    }

    int R = 0;
    int K_top = L + 2;
    typedef struct { int p_idx; int q; int64_t delta; } Tri;
    static Tri tris[MAXE / 4];
    int n_tris = 0;

    for (int i = 0; i < L; i++) {
        int p = small_p[i];
        int P = small_P[i];
        for (long long pa = p; pa <= n; pa *= p) {
            int lim = n / (int)pa;
            int lo = 0, hi = n_p_le_n - 1, pos = -1;
            while (lo <= hi) {
                int mid = (lo + hi) >> 1;
                if (primes[mid] <= lim) { pos = mid; lo = mid + 1; }
                else hi = mid - 1;
            }
            int cnt = 0;
            while (pos >= 0 && cnt < K_top) {
                int q = primes[pos];
                if ((long long)q * q <= n) break;
                int64_t d = pa * (int64_t)q - P - q;
                if (d <= 0) break;
                if (q_node[q] == 0) {
                    R++;
                    q_node[q] = L + R;
                    node_q[L + R] = q;
                }
                tris[n_tris++] = (Tri){i, q, d};
                cnt++;
                pos--;
            }
        }
    }

    int S = 0, T = L + R + 1, V = T + 1;
    graph_init(V);
    for (int i = 0; i < L; i++) add_edge(S, 1 + i, 1, 0);
    for (int j = 1; j <= R; j++) add_edge(L + j, T, 1, 0);
    for (int t = 0; t < n_tris; t++) {
        add_edge(1 + tris[t].p_idx, q_node[tris[t].q], 1, -tris[t].delta);
    }

    int64_t gain = solve_mcmf(S, T, V, L, R, pot_arr);

    int64_t dual_sum = 0;
    for (int i = 0; i < L; i++) {
        int64_t ai = pot_arr[1 + i];
        if (ai < 0) ai = 0;
        u_prime[small_p[i]] = small_P[i] + ai;
        dual_sum += ai;
    }
    for (int j = 1; j <= R; j++) {
        int q = node_q[L + j];
        int64_t bj = -pot_arr[L + j];
        if (bj < 0) bj = 0;
        u_prime[q] = q + bj;
        dual_sum += bj;
        q_node[q] = 0;
    }

    if (dual_sum != gain) return 0;

    memset(sum_u_arr, 0, (size_t)(n + 1) * sizeof(int64_t));
    memset(omega_arr, 0, (size_t)(n + 1));
    memset(small_cnt_arr, 0, (size_t)(n + 1));
    for (int idx = 0; idx < n_p_le_n; idx++) {
        int p = primes[idx];
        int64_t up = u_prime[p];
        if (up < 0) return 0;
        uint8_t is_sm = ((long long)p * p <= n) ? 1 : 0;
        for (int m = p; m <= n; m += p) {
            sum_u_arr[m] += up;
            omega_arr[m] += 1;
            small_cnt_arr[m] += is_sm;
        }
    }
    for (int m = 2; m <= n; m++) {
        if (sum_u_arr[m] < m) return 0;
        if (sum_u_arr[m] == m && (omega_arr[m] >= 3 || small_cnt_arr[m] >= 2)) return 0;
    }

    *out_G = base_sum + gain;
    return 1;
}

int main(int argc, char **argv) {
    (void)argc;
    int n_lo = atoi(argv[1]);
    int n_hi = atoi(argv[2]);
    const char *ref_path = argv[3];

    simple_sieve(n_hi);

    static int64_t ref_G[MAXN];
    memset(ref_G, 0, sizeof(ref_G));
    FILE *fp = fopen(ref_path, "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", ref_path); return 2; }
    int rn; long long rv;
    while (fscanf(fp, "%d %lld", &rn, &rv) == 2) {
        if (rn >= 1 && rn < MAXN) ref_G[rn] = rv;
    }
    fclose(fp);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    int ok_cnt = 0, fail_cnt = 0, diff_cnt = 0;
    for (int n = n_lo; n <= n_hi; n++) {
        int64_t G = 0;
        int ok = verify_and_solve(n, &G);
        if (!ok) {
            fail_cnt++;
            if (fail_cnt <= 10) printf("MCMF_FAIL n=%d\n", n);
        } else {
            ok_cnt++;
            if (G != ref_G[n]) {
                diff_cnt++;
                if (diff_cnt <= 10) printf("DIFF n=%d mcmf=%lld ref=%lld\n", n, (long long)G, (long long)ref_G[n]);
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double sec = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("ENGINE_B1 [%d..%d] ok=%d fail=%d diff=%d t=%.3fs\n", n_lo, n_hi, ok_cnt, fail_cnt, diff_cnt, sec);
    return (fail_cnt == 0 && diff_cnt == 0) ? 0 : 1;
}
