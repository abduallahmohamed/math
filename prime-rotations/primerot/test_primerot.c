/* Correctness tests for primerot.h.  Build: cc -std=c99 -O2 -Wall test_primerot.c -lm */
#include "primerot.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int fails = 0, checks = 0;
#define CHECK(cond, ...) do { checks++; if (!(cond)) { fails++; \
    printf("FAIL %s:%d: ", __FILE__, __LINE__); printf(__VA_ARGS__); printf("\n"); } } while (0)

static void imat3_mul(int A[3][3], int B[3][3], int C[3][3]) {
    int i, j, k;
    for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) {
        C[i][j] = 0; for (k = 0; k < 3; k++) C[i][j] += A[i][k] * B[k][j];
    }
}
static int det3i(int M[3][3]) {
    return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
         + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]);
}

/* deterministic PRNG */
static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t next_u64(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static int64_t rand_range(int64_t lo, int64_t hi) { return lo + (int64_t)(next_u64() % (uint64_t)(hi - lo + 1)); }
static int rnd_mod6(void) { return (int)(next_u64() % 6); }
static double rand_unit(void) { return (double)(next_u64() >> 11) / 9007199254740992.0; }

static void test_cube_group(void) {
    pr_cube G[24]; int i, j, k;
    for (i = 0; i < 24; i++) {
        int M[3][3];
        G[i] = pr_cube_from_index(i);
        CHECK(pr_cube_valid(G[i]), "index %d invalid", i);
        CHECK(pr_cube_to_index(G[i]) == i, "index roundtrip %d", i);
        pr_cube_to_matrix(G[i], M);
        CHECK(det3i(M) == 1, "det of %d", i);
        CHECK(pr_cube_det(G[i]) == 1, "pr_cube_det of %d", i);
    }
    /* all distinct */
    for (i = 0; i < 24; i++) for (j = i + 1; j < 24; j++)
        CHECK(!pr_cube_eq(G[i], G[j]), "duplicate %d %d", i, j);
    /* brute force: exactly 24 of the 48 signed permutations have det +1 */
    {
        int count = 0, p, s;
        static const int P[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        for (p = 0; p < 6; p++) for (s = 0; s < 8; s++) {
            pr_cube r = pr_cube_make(P[p][0], P[p][1], P[p][2],
                                     (s&1)?-1:1, (s&2)?-1:1, (s&4)?-1:1);
            if (pr_cube_valid(r)) count++;
        }
        CHECK(count == 24, "brute-force count %d", count);
    }
    /* closure, compose == matrix product, inverse, apply == matrix */
    for (i = 0; i < 24; i++) {
        int Mi[3][3], Minv[3][3], P[3][3];
        pr_cube inv = pr_cube_inverse(G[i]);
        pr_cube_to_matrix(G[i], Mi); pr_cube_to_matrix(inv, Minv);
        imat3_mul(Mi, Minv, P);
        for (j = 0; j < 3; j++) for (k = 0; k < 3; k++) CHECK(P[j][k] == (j == k), "inverse %d", i);
        CHECK(pr_cube_eq(pr_cube_compose(G[i], inv), pr_cube_identity()), "inv compose %d", i);
        CHECK(pr_cube_index_inverse(i) == pr_cube_to_index(inv), "index inverse %d", i);
        for (j = 0; j < 24; j++) {
            int Mj[3][3], Mc[3][3], C[3][3], a, b, found = 0;
            pr_cube c = pr_cube_compose(G[i], G[j]);
            for (k = 0; k < 24; k++) found += pr_cube_eq(c, G[k]);
            CHECK(found == 1, "closure %d %d", i, j);
            CHECK(pr_cube_index_compose(i, j) == pr_cube_to_index(c), "index table %d %d", i, j);
            pr_cube_to_matrix(G[j], Mj); pr_cube_to_matrix(c, Mc);
            imat3_mul(Mi, Mj, C);
            for (a = 0; a < 3; a++) for (b = 0; b < 3; b++)
                CHECK(C[a][b] == Mc[a][b], "compose!=matmul %d %d", i, j);
        }
        /* apply == matrix * v, for every numeric type */
        {
            int a; int32_t v[3] = {7, -11, 13}, o[3]; int64_t v64[3] = {7, -11, 13}, o64[3];
            float vf[3] = {7.f, -11.f, 13.f}, of[3]; double vd[3] = {7, -11, 13}, od[3];
            pr_cube_apply_i32(G[i], v, o); pr_cube_apply_i64(G[i], v64, o64);
            pr_cube_apply_f(G[i], vf, of); pr_cube_apply_d(G[i], vd, od);
            for (a = 0; a < 3; a++) {
                int e = Mi[a][0]*v[0] + Mi[a][1]*v[1] + Mi[a][2]*v[2];
                CHECK(o[a] == e && o64[a] == e && of[a] == (float)e && od[a] == (double)e, "apply %d", i);
            }
        }
    }
    /* array apply (24 specialized loops) == per-vector apply, all types */
    for (i = 0; i < 24; i++) {
        enum { NV = 37 };
        int32_t vi[3*NV], oi[3*NV], ri[3]; int64_t vl[3*NV], ol[3*NV]; float vf[3*NV], of[3*NV]; double vd[3*NV], od[3*NV];
        int n;
        for (n = 0; n < 3*NV; n++) { vi[n] = (int32_t)rand_range(-100000, 100000); vl[n] = vi[n]; vf[n] = (float)vi[n] + 0.25f; vd[n] = vi[n] + 0.5; }
        pr_cube_apply_array_i32(G[i], vi, oi, NV); pr_cube_apply_array_i64(G[i], vl, ol, NV);
        pr_cube_apply_array_f(G[i], vf, of, NV);   pr_cube_apply_array_d(G[i], vd, od, NV);
        for (n = 0; n < NV; n++) {
            float rf[3]; double rd[3]; int64_t rl[3];
            pr_cube_apply_i32(G[i], vi + 3*n, ri); pr_cube_apply_i64(G[i], vl + 3*n, rl);
            pr_cube_apply_f(G[i], vf + 3*n, rf);   pr_cube_apply_d(G[i], vd + 3*n, rd);
            CHECK(memcmp(ri, oi + 3*n, sizeof ri) == 0 && memcmp(rl, ol + 3*n, sizeof rl) == 0 &&
                  memcmp(rf, of + 3*n, sizeof rf) == 0 && memcmp(rd, od + 3*n, sizeof rd) == 0, "array apply %d", i);
        }
    }
    CHECK(!pr_cube_eq(pr_cube_compose(pr_cube_rx(), pr_cube_ry()),
                      pr_cube_compose(pr_cube_ry(), pr_cube_rx())), "non-commutative");
}

static void apply_seq(const int32_t v[3], const pr_cube *seq, int n, int32_t out[3]) {
    int32_t t[3]; int i;
    memcpy(out, v, sizeof t);
    for (i = 0; i < n; i++) { pr_cube_apply_i32(seq[i], out, t); memcpy(out, t, sizeof t); }
}

static void test_python_points(void) {
    /* Outputs printed by prime_rotations.py */
    struct { int32_t v[3]; pr_cube seq[2]; int n; int32_t want[3]; const char *name; } T[6];
    int i;
    pr_cube X = pr_cube_rx(), Y = pr_cube_ry(), Z = pr_cube_rz();
    int32_t tv[6][3] = {{1,0,0},{3,4,0},{0,0,5},{1,0,1},{0,0,5},{0,0,5}};
    int32_t tw[6][3] = {{0,0,1},{-4,3,0},{0,0,5},{0,1,1},{0,-5,0},{5,0,0}};
    pr_cube s0[6] = {Z, Z, Z, Z, X, Y}, s1[6] = {X, X, X, X, Y, X};
    int nn[6] = {2, 1, 1, 1, 2, 2};
    const char *nm[6] = {"(1,0,0) Z-then-X", "(3,4,0) Z", "(0,0,5) Z", "(1,0,1) Z",
                         "(0,0,5) X-then-Y", "(0,0,5) Y-then-X"};
    for (i = 0; i < 6; i++) {
        int32_t out[3];
        memcpy(T[i].v, tv[i], sizeof tv[i]); memcpy(T[i].want, tw[i], sizeof tw[i]);
        T[i].seq[0] = s0[i]; T[i].seq[1] = s1[i]; T[i].n = nn[i]; T[i].name = nm[i];
        apply_seq(T[i].v, T[i].seq, T[i].n, out);
        CHECK(out[0] == T[i].want[0] && out[1] == T[i].want[1] && out[2] == T[i].want[2],
              "%s -> (%d,%d,%d)", T[i].name, out[0], out[1], out[2]);
        /* composed rotation gives the same answer: second after first */
        if (T[i].n == 2) {
            int32_t o2[3];
            pr_cube_apply_i32(pr_cube_compose(T[i].seq[1], T[i].seq[0]), T[i].v, o2);
            CHECK(memcmp(o2, out, sizeof o2) == 0, "%s via compose", T[i].name);
        }
    }
    /* 3-4-5 rotation: q = 2+k, N = 5, M (5,0,0) = (15,20,0) = 5*(3,4,0) */
    {
        int64_t v[3] = {5, 0, 0}, o[3], N;
        N = pr_quat_apply(pr_quat_make(2, 0, 0, 1), v, o);
        CHECK(N == 5, "norm of 2+k");
        CHECK(o[0] % N == 0 && o[1] % N == 0 && o[2] % N == 0 &&
              o[0] / N == 3 && o[1] / N == 4 && o[2] / N == 0,
              "3-4-5: got (%lld,%lld,%lld)/%lld", (long long)o[0], (long long)o[1], (long long)o[2], (long long)N);
    }
    /* Python's matrices: 1+k -> 90 deg Z, 3+2k -> 5/13, 12/13 */
    {
        pr_imat R = pr_quat_matrix(pr_quat_make(3, 0, 0, 2));
        CHECK(R.N == 13 && R.m[0][0] == 5 && R.m[0][1] == -12 && R.m[1][0] == 12 && R.m[2][2] == 13, "3+2k");
    }
    /* quarter-turn quaternions 1+i, 1+j, 1+k equal the cube RX, RY, RZ times N = 2 */
    {
        pr_quat qs[3]; pr_cube cs[3]; int k, a, b;
        qs[0] = pr_quat_make(1,1,0,0); qs[1] = pr_quat_make(1,0,1,0); qs[2] = pr_quat_make(1,0,0,1);
        cs[0] = X; cs[1] = Y; cs[2] = Z;
        for (k = 0; k < 3; k++) {
            pr_imat R = pr_quat_matrix(qs[k]); int M[3][3];
            pr_cube_to_matrix(cs[k], M);
            for (a = 0; a < 3; a++) for (b = 0; b < 3; b++)
                CHECK(R.m[a][b] == 2 * M[a][b], "quarter-turn quaternion %d", k);
        }
    }
    /* factorization example from the Python file: product of the word */
    {
        pr_quat w[5], q = pr_quat_make(1, 0, 0, 0); int k;
        w[0] = pr_quat_make(2,0,0,1); w[1] = pr_quat_make(1,1,1,0); w[2] = pr_quat_make(2,1,0,0);
        w[3] = pr_quat_make(3,0,2,0); w[4] = pr_quat_make(1,2,1,1);
        for (k = 0; k < 5; k++) q = pr_quat_mul(q, w[k]);
        CHECK(q.a == -65 && q.b == 26 && q.c == 18 && q.d == -40 && pr_quat_norm(q) == 6825,
              "python composite quaternion");
    }
}

static void mat_mul64(const int64_t A[3][3], const int64_t B[3][3], int64_t C[3][3]) {
    int i, j, k;
    for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) {
        C[i][j] = 0; for (k = 0; k < 3; k++) C[i][j] += A[i][k] * B[k][j];
    }
}

static void test_quaternions(void) {
    int t, i, j;
    for (t = 0; t < 20000; t++) {
        int64_t lim = (t < 10000) ? 10 : 3000;   /* N(p)N(q) <= (4*lim^2)^2 = 1.3e15: safe */
        pr_quat p = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
        pr_quat q = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
        pr_quat pq = pr_quat_mul(p, q), pq2;
        pr_imat Mp = pr_quat_matrix(p), Mq = pr_quat_matrix(q), Mpq = pr_quat_matrix(pq);
        int64_t P[3][3], MtM[3][3], Mt[3][3];
        CHECK(pr_quat_mul_checked(p, q, &pq2) && memcmp(&pq, &pq2, sizeof pq) == 0, "mul_checked");
        CHECK(Mpq.N == Mp.N * Mq.N, "N(pq) = N(p)N(q)");
        mat_mul64(Mp.m, Mq.m, P);
        for (i = 0; i < 3; i++) for (j = 0; j < 3; j++)
            CHECK(P[i][j] == Mpq.m[i][j], "M(pq) != M(p)M(q) at t=%d", t);
        /* M^T M = N^2 I  (on M(p); on M(pq) too when N(pq)^2 fits in int64) */
        {
            const pr_imat *Ms[2]; int k, nk = (lim == 10) ? 2 : 1;
            Ms[0] = &Mp; Ms[1] = &Mpq;
            for (k = 0; k < nk; k++) {
                for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) Mt[i][j] = Ms[k]->m[j][i];
                mat_mul64((const int64_t (*)[3])Mt, Ms[k]->m, MtM);
                for (i = 0; i < 3; i++) for (j = 0; j < 3; j++)
                    CHECK(MtM[i][j] == (i == j ? Ms[k]->N * Ms[k]->N : 0), "MtM at t=%d", t);
            }
        }
        /* det M = N^3 (proper rotation) for small cases */
        if (lim == 10 && Mp.N) {
            const int64_t (*m)[3] = Mp.m;
            int64_t det = m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
                        + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
            CHECK(det == Mp.N * Mp.N * Mp.N, "det = N^3");
        }
        /* apply: M(pq) v == M(p) (M(q) v), and checked == unchecked */
        {
            int64_t v[3] = {rand_range(-1000, 1000), rand_range(-1000, 1000), rand_range(-1000, 1000)};
            int64_t a[3], b[3], c[3], d[3];
            pr_imat_apply(&Mpq, v, a);
            pr_imat_apply(&Mq, v, b); pr_imat_apply(&Mp, b, c);
            CHECK(memcmp(a, c, sizeof a) == 0, "apply composition");
            CHECK(pr_imat_apply_checked(&Mpq, v, d) && memcmp(a, d, sizeof a) == 0, "apply_checked");
#if PR_HAVE_INT128
            { pr_i128 e[3]; pr_imat_apply_i128(&Mpq, v, e);
              CHECK(e[0] == a[0] && e[1] == a[1] && e[2] == a[2], "apply_i128"); }
            { pr_quat128 r = pr_quat_mul_i128(p, q);
              CHECK(r.a == pq.a && r.b == pq.b && r.c == pq.c && r.d == pq.d, "mul_i128"); }
#endif
        }
        /* conj: q q* = N */
        {
            pr_quat n = pr_quat_mul(q, pr_quat_conj(q));
            CHECK(n.a == pr_quat_norm(q) && n.b == 0 && n.c == 0 && n.d == 0, "q q* = N");
        }
    }
    /* reduce keeps the rotation */
    {
        pr_quat q = pr_quat_make(6, -9, 3, 12), r = pr_quat_reduce(q);
        double A[3][3], B[3][3];
        CHECK(r.a == 2 && r.b == -3 && r.c == 1 && r.d == 4, "reduce");
        pr_quat_to_double_matrix(q, A); pr_quat_to_double_matrix(r, B);
        for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) CHECK(A[i][j] == B[i][j], "reduce rotation");
    }
}

static void test_overflow_checks(void) {
    int64_t N, out[3];
    pr_quat big = pr_quat_make(INT64_C(2000000000), INT64_C(2000000000), INT64_C(1000000000), 0); /* N = 9e18 fits */
    pr_quat huge = pr_quat_make(INT64_C(3100000000), 0, 0, 0);                                   /* N = 9.61e18 > max */
    pr_quat r; pr_imat R;
    CHECK(pr_quat_norm_checked(big, &N) && N == INT64_C(9000000000000000000), "norm near limit");
    CHECK(!pr_quat_norm_checked(huge, &N), "norm overflow detected");
    CHECK(!pr_quat_matrix_checked(huge, &R), "matrix overflow detected");
    CHECK(pr_quat_matrix_checked(big, &R), "matrix at limit ok");
    {
        int64_t v1[3] = {1, 0, 0}, v2[3] = {1000, 0, 0};
        CHECK(pr_imat_apply_checked(&R, v1, out), "apply at limit ok");
        CHECK(!pr_imat_apply_checked(&R, v2, out), "apply overflow detected");
#if PR_HAVE_INT128
        { int64_t v3[3] = {INT64_MAX, INT64_MIN + 1, INT64_MAX}; pr_i128 o[3];
          pr_imat_apply_i128(&R, v3, o); /* must not overflow: bound (c) */
          CHECK(o[0] == (pr_i128)R.m[0][0]*v3[0] + (pr_i128)R.m[0][1]*v3[1] + (pr_i128)R.m[0][2]*v3[2], "i128 apply"); }
#endif
    }
    {   /* components overflow: checked mul must reject */
        pr_quat p = pr_quat_make(INT64_C(4000000000), 0, 0, 0);  /* 1.6e19 > max */
        CHECK(!pr_quat_mul_checked(p, p, &r), "mul overflow detected");
        CHECK(pr_quat_mul_checked(pr_quat_make(2,0,0,1), pr_quat_make(2,0,0,1), &r) && r.a == 3 && r.d == 4, "mul ok");
    }
    {   /* components of the product FIT in int64 but its norm does not:
           (2e9,2e9,0,0)^2 = (0, 8e18, 0, 0), norm 6.4e37.  Checked mul must reject,
           so that a successful result is always safe for pr_quat_matrix. */
        pr_quat p = pr_quat_make(INT64_C(2000000000), INT64_C(2000000000), 0, 0), u = pr_quat_mul(p, p);
        CHECK(u.a == 0 && u.b == INT64_C(8000000000000000000), "unchecked components fit");
        CHECK(!pr_quat_norm_checked(u, &N), "product norm overflows");
        CHECK(!pr_quat_mul_checked(p, p, &r), "mul_checked rejects product-norm overflow");
        /* and every successful checked product gives a matrix that checks out */
        {
            int t, ok = 1, nsucc = 0;
            for (t = 0; t < 20000; t++) {
                int64_t lim = INT64_C(1) << (1 + t % 31);
                pr_quat a = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
                pr_quat b = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
                if (pr_quat_mul_checked(a, b, &r)) { pr_imat Mr; nsucc++; ok &= pr_quat_matrix_checked(r, &Mr); }
            }
            CHECK(ok && nsucc > 1000 && nsucc < 20000, "mul_checked success => matrix_checked success (%d successes)", nsucc);
        }
        /* pr_quat_mul_checked (int128 fast path where available) == portable path
           == the exact criterion N(p) N(q) <= INT64_MAX, on random, near-boundary,
           and extreme inputs */
        {
            int t, agree = 1, nyes = 0, nno = 0, n31 = 0;
            for (t = 0; t < 200000; t++) {
                pr_quat a, b, r1, r2; int ok1, ok2, want;
                int mode = t % 5;
                if (mode == 0) {            /* random scale 2^1..2^31 */
                    int64_t lim = INT64_C(1) << (1 + t % 31);
                    a = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
                    b = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
                } else if (mode == 1) {     /* product norm near 2^63 */
                    int64_t la = INT64_C(1) << (8 + t % 20), lb = (INT64_C(1) << 31) / la * 2;
                    a = pr_quat_make(rand_range(-la, la), rand_range(-la, la), rand_range(-la, la), rand_range(-la, la));
                    b = pr_quat_make(rand_range(-lb, lb), rand_range(-lb, lb), rand_range(-lb, lb), rand_range(-lb, lb));
                } else if (mode == 2) {     /* one factor zero / unit, other huge (fallback path) */
                    int64_t big[4] = {INT64_MIN, INT64_MAX, INT64_C(1) << 62, -(INT64_C(1) << 62)};
                    a = pr_quat_make(big[t % 4], big[(t / 4) % 4], rand_range(-5, 5), 0);
                    b = (t / 16) % 2 ? pr_quat_make(0, 0, 0, 0) : pr_quat_make(rand_range(-1, 1), 0, 0, 0);
                    if ((t / 32) % 2) { pr_quat tmp = a; a = b; b = tmp; }
                } else if (mode == 4) {     /* components at the 2^31 boundary */
                    int64_t v[6] = {-(INT64_C(1) << 31), (INT64_C(1) << 31) - 1, INT64_C(1) << 31, -(INT64_C(1) << 31) - 1, 0, 1};
                    a = pr_quat_make(v[rnd_mod6()], v[rnd_mod6()], v[rnd_mod6()], v[rnd_mod6()]);
                    b = pr_quat_make(v[rnd_mod6()], v[rnd_mod6()] * (t % 3 == 0), 0, v[rnd_mod6()] * (t % 7 == 0));
                    if (t % 11 == 0) b = pr_quat_make(rand_range(-1, 1), 0, 0, 0);
                } else {                    /* components around 2^62 boundary */
                    int64_t c = (INT64_C(1) << 62) + rand_range(-2, 2);
                    a = pr_quat_make(rand_range(-1, 1) * c, 0, 0, 0);
                    b = pr_quat_make(rand_range(-1, 1), 0, 0, 0);
                }
                ok1 = pr_quat_mul_checked(a, b, &r1);
                ok2 = pr__quat_mul_checked_portable(a, b, &r2);
#if defined(__SIZEOF_INT128__)
                {   /* exact criterion in 128-bit unsigned arithmetic */
                    unsigned __int128 na = 0, nb = 0; int64_t xa[4] = {a.a, a.b, a.c, a.d}, xb[4] = {b.a, b.b, b.c, b.d}; int j;
                    int fa = 1, fb = 1;
                    for (j = 0; j < 4; j++) {
                        unsigned __int128 sa = (unsigned __int128)((__int128)xa[j] * xa[j]), sb = (unsigned __int128)((__int128)xb[j] * xb[j]);
                        if (na + sa < na) fa = 0; na += sa; if (nb + sb < nb) fb = 0; nb += sb;
                    }
                    if (na == 0 || nb == 0) want = 1;
                    else if (!fa || !fb) want = 0;
                    else want = na <= (unsigned __int128)INT64_MAX / nb;
                }
#else
                want = ok2;
#endif
                if (ok1 != ok2 || ok1 != want || (ok1 && memcmp(&r1, &r2, sizeof r1) != 0)) agree = 0;
                if (ok1) nyes++; else nno++;
                if (mode == 4 && ok1) n31++;
            }
            CHECK(agree && nyes > 10000 && nno > 10000 && n31 > 1000, "mul_checked fast == portable == exact criterion (%d ok, %d rejected)", nyes, nno);
        }
    }
    {   /* product of 27 factors 2+k fits (5^27 = 7.45e18); a product of 28 does not */
        pr_quat q = pr_quat_make(1, 0, 0, 0), g = pr_quat_make(2, 0, 0, 1); int n, ok = 1;
        for (n = 1; n <= 27; n++) { ok &= pr_quat_mul_checked(q, g, &q); ok &= pr_quat_norm_checked(q, &N); }
        CHECK(ok && N == INT64_C(7450580596923828125), "product of 27 factors fits");
        CHECK(!pr_quat_mul_checked(q, g, &r), "product of 28 factors rejected by mul_checked alone");
    }
}

static double approx_max_err(double K, int nsamp);
static void test_approximation(void) {
    double K; double prev = 1e9; int ki = 0;
    /* small K, where the bound is loosest relative to typical errors: K = 1.5 .. 9 */
    {
        static const double Ks[] = {1.5, 2, 2.5, 3, 4, 5, 7, 9}; int k;
        for (k = 0; k < 8; k++) {
            double w = approx_max_err(Ks[k], 20000);
            if (k == 0) printf("  small K (max over 20000 samples): err*K =");
            printf(" %.3f@K=%g", w * Ks[k], Ks[k]);
            if (k == 7) printf("   (bound 2*sqrt(2) = 2.828)\n");
            CHECK(w <= 2.0 * sqrt(2.0) / Ks[k] + 1e-12, "Lean bound 2*sqrt(2)/K at small K=%g (err*K=%.3f)", Ks[k], w * Ks[k]);
        }
    }
    printf("  approximation error vs K (max over 2000 random axis-angles, Frobenius norm):\n");
    for (K = 10; K <= 1e8; K *= 10, ki++) {
        double worst = approx_max_err(K, 2000);
        printf("    K=%-8.0e max err=%.3e  err*K=%.3f\n", K, worst, worst * K);
        /* machine-checked bound (Lean: round_rotation_frobenius): <= 2 sqrt(2) / K
           for K > 1; 1e-12 slack covers double rounding in this test only */
        CHECK(worst <= 2.0 * sqrt(2.0) / K + 1e-12, "Lean bound 2*sqrt(2)/K, K=%g", K);
        CHECK(worst < prev, "error must shrink");
        if (ki > 0) CHECK(worst < prev / 5, "error should shrink ~10x per 10x K");
        prev = worst;
    }
    {
        pr_quat q;
        CHECK(!pr_quat_from_axis_angle(0, 0, 0, 1, 100, &q), "zero axis rejected");
        CHECK(!pr_quat_from_axis_angle(1, 0, 0, 1, 1e10, &q), "huge K rejected");
        /* 90 deg about z at K=1000 gives (707, 0, 0, 707) */
        CHECK(pr_quat_from_axis_angle(0, 0, 1, 3.14159265358979 / 2, 1000, &q) &&
              q.a == 707 && q.d == 707 && q.b == 0 && q.c == 0, "approx 90z");
    }
}

/* max Frobenius error of the K-approximation over nsamp random axis-angles (seed fixed) */
static double approx_max_err(double K, int nsamp) {
        double worst = 0; int t;
        rng = 12345;
        for (t = 0; t < nsamp; t++) {
            double ax = rand_unit() - 0.5, ay = rand_unit() - 0.5, az = rand_unit() - 0.5;
            double th = (rand_unit() * 2 - 1) * 3.14159265358979, n = sqrt(ax*ax+ay*ay+az*az);
            double x = ax/n, y = ay/n, z = az/n, c = cos(th), s = sin(th), C = 1 - c;
            double T[3][3] = {{c + x*x*C, x*y*C - z*s, x*z*C + y*s},
                              {y*x*C + z*s, c + y*y*C, y*z*C - x*s},
                              {z*x*C - y*s, z*y*C + x*s, c + z*z*C}};
            double A[3][3], e = 0; pr_quat q; int i, j;
            CHECK(pr_quat_from_axis_angle(ax, ay, az, th, K, &q), "approx K=%g", K);
            pr_quat_to_double_matrix(q, A);
            for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) e += (A[i][j]-T[i][j])*(A[i][j]-T[i][j]);
            e = sqrt(e); if (e > worst) worst = e;
        }
        return worst;
}


/* ---- tests added for coverage of edge branches (v1.2) ---- */
#if defined(__SIZEOF_INT128__)
/* exact oracle for pr_quat_mul_checked: 1 iff N(p) N(q) <= INT64_MAX */
static int exact_mul_ok(pr_quat a, pr_quat b) {
    unsigned __int128 na = 0, nb = 0; int64_t xa[4], xb[4]; int j, fa = 1, fb = 1;
    xa[0] = a.a; xa[1] = a.b; xa[2] = a.c; xa[3] = a.d; xb[0] = b.a; xb[1] = b.b; xb[2] = b.c; xb[3] = b.d;
    for (j = 0; j < 4; j++) {
        unsigned __int128 sa = (unsigned __int128)((__int128)xa[j] * xa[j]), sb = (unsigned __int128)((__int128)xb[j] * xb[j]);
        if (na + sa < na) fa = 0;
        na += sa;
        if (nb + sb < nb) fb = 0;
        nb += sb;
    }
    if ((fa && na == 0) || (fb && nb == 0)) return 1;
    if (!fa || !fb) return 0;
    return na <= (unsigned __int128)INT64_MAX / nb;
}
#endif
static void test_coverage_extras(void) {
    int i;
    /* invalid cube structs are rejected; array apply on an invalid cube is a no-op */
    {
        pr_cube bad[5]; int32_t in[6] = {1, 2, 3, 4, 5, 6}, out[6] = {9, 9, 9, 9, 9, 9};
        bad[0] = pr_cube_make(3, 1, 2, 1, 1, 1);   /* perm out of range */
        bad[1] = pr_cube_make(0, 1, 2, 0, 1, 1);   /* sign 0 */
        bad[2] = pr_cube_make(0, 1, 2, 1, 2, 1);   /* sign 2 */
        bad[3] = pr_cube_make(0, 0, 2, 1, 1, 1);   /* not a permutation */
        bad[4] = pr_cube_make(0, 1, 2, 1, 1, -1);  /* det -1 (reflection) */
        for (i = 0; i < 5; i++) CHECK(!pr_cube_valid(bad[i]), "invalid cube %d rejected", i);
        /* index of an out-of-range struct is >= 24 -> default branch, output untouched */
        pr_cube_apply_array_i32(pr_cube_make(3, 0, 0, 1, 1, 1), in, out, 2);
        CHECK(out[0] == 9 && out[5] == 9, "array apply on invalid cube is a no-op");
    }
    /* pr_quat_apply_checked: success and overflow; double conversions */
    {
        int64_t v[3] = {5, 0, 0}, o[3], N; double d[4], od[3]; pr_imat R = pr_quat_matrix(pr_quat_make(2, 0, 0, 1));
        int64_t big[3] = {INT64_C(4000000000000000000), 0, 0};
        CHECK(pr_quat_apply_checked(pr_quat_make(2, 0, 0, 1), v, o, &N) && N == 5 && o[0] == 15 && o[1] == 20 && o[2] == 0, "apply_checked ok");
        CHECK(!pr_quat_apply_checked(pr_quat_make(2, 0, 0, 1), big, o, &N), "apply_checked overflow");
        CHECK(!pr_quat_apply_checked(pr_quat_make(INT64_C(3100000000), 0, 0, 0), v, o, &N), "apply_checked norm overflow");
        pr_quat_to_double(pr_quat_make(2, 0, 0, 1), d);
        CHECK(fabs(d[0] - 2 / sqrt(5.0)) < 1e-15 && d[1] == 0 && fabs(d[3] - 1 / sqrt(5.0)) < 1e-15, "to_double");
        pr_imat_apply_to_double(&R, v, od);
        CHECK(od[0] == 3.0 && od[1] == 4.0 && od[2] == 0.0, "apply_to_double 3-4-5");
    }
    /* reduce: zero quaternion and negative components */
    {
        pr_quat z = pr_quat_reduce(pr_quat_make(0, 0, 0, 0)), n = pr_quat_reduce(pr_quat_make(-4, -6, 0, 2));
        CHECK(z.a == 0 && z.b == 0 && z.c == 0 && z.d == 0, "reduce zero");
        CHECK(n.a == -2 && n.b == -3 && n.c == 0 && n.d == 1, "reduce negative");
    }
    /* approximation argument checks */
    {
        pr_quat q;
        CHECK(!pr_quat_from_axis_angle(1, 0, 0, 1, 0.5, &q), "K < 1 rejected");
        CHECK(!pr_quat_from_axis_angle(1, 0, 0, 1, NAN, &q), "K NaN rejected");
        CHECK(!pr_quat_from_axis_angle(NAN, 0, 0, 1, 10, &q), "axis NaN rejected");
    }
    /* apply_checked: overflow in each row and at each partial sum */
    {
        pr_imat R; int r, k; int64_t o[3];
        for (r = 0; r < 3; r++) for (k = 0; k < 3; k++) {
            int64_t v[3] = {0, 0, 0}; int rr, kk;
            for (rr = 0; rr < 3; rr++) for (kk = 0; kk < 3; kk++) R.m[rr][kk] = 0;
            R.N = 1; R.m[r][k] = INT64_C(3000000000);
            v[k] = INT64_C(4000000000);              /* product 1.2e19 overflows */
            CHECK(!pr_imat_apply_checked(&R, v, o), "apply_checked product overflow r=%d k=%d", r, k);
            R.m[r][k] = INT64_C(2000000000); v[k] = INT64_C(4000000000);   /* 8e18 fits */
            if (k < 2) { R.m[r][k + 1] = INT64_C(2000000000); v[k + 1] = INT64_C(4000000000); }
            else       { R.m[r][0] = INT64_C(2000000000); v[0] = INT64_C(4000000000); }
            CHECK(!pr_imat_apply_checked(&R, v, o), "apply_checked sum overflow r=%d k=%d", r, k);
        }
    }
    /* exact limit: N(p) N(q) == INT64_MAX must be ACCEPTED, and one more must be rejected
       (INT64_MAX = 7 * 1317624576693539401; the big factor is a 4-square representation) */
    {
        pr_quat small[4], big[4], r; int64_t n; int k;
        small[0] = pr_quat_make(2, 1, 1, 1);  big[0] = pr_quat_make(1058390888, 133410820, 423832124, 1090259);
        small[1] = pr_quat_make(6, 3, 2, 0);  big[1] = pr_quat_make(363180939, 18325818, 236633553, 643367);
        small[2] = pr_quat_make(8, 3, 0, 0);  big[2] = pr_quat_make(257551622, 10127767, 244767619, 982435);
        small[3] = pr_quat_make(11, 2, 1, 1); big[3] = pr_quat_make(190787587, 97612070, 163390564, 693326);
        for (k = 0; k < 4; k++) {
            pr_quat bp = big[k]; bp.d += 1;
            CHECK(pr_quat_mul_checked(small[k], big[k], &r) && pr_quat_norm_checked(r, &n) && n == INT64_MAX, "exact limit accepted k=%d", k);
            CHECK(pr_quat_mul_checked(big[k], small[k], &r) && pr_quat_norm_checked(r, &n) && n == INT64_MAX, "exact limit accepted (swapped) k=%d", k);
            CHECK(pr__quat_mul_checked_portable(small[k], big[k], &r) && n == INT64_MAX, "exact limit accepted (portable) k=%d", k);
            CHECK(!pr_quat_mul_checked(small[k], bp, &r) && !pr__quat_mul_checked_portable(small[k], bp, &r), "just above limit rejected k=%d", k);
        }
        CHECK(pr_quat_norm_checked(pr_quat_make(INT64_C(2737858237), 1280216078, 297573727, 990745), &n) && n == INT64_MAX, "N == INT64_MAX accepted");
        CHECK(!pr_quat_norm_checked(pr_quat_make(INT64_C(2737858237), 1280216078, 297573727, 990746), &n), "N == INT64_MAX + something rejected");
    }
#if defined(__SIZEOF_INT128__)
    /* exhaustive cancellation sweep: p in {0, 1, -1, INT64_MAX, INT64_MIN}^4, q in {0, 1, -1}^4.
       Catches wrapped intermediate sums that cancel to a small, wrong, "valid-looking"
       product, e.g. p = (MAX, MIN, 0, 0), q = (1, 1, 0, 0). */
    {
        static const int64_t PV[5] = {0, 1, -1, INT64_MAX, INT64_MIN}, QV[3] = {0, 1, -1};
        int ip, iq, agree = 1, cnt = 0;
        for (ip = 0; ip < 625; ip++) for (iq = 0; iq < 81; iq++) {
            pr_quat a = pr_quat_make(PV[ip % 5], PV[ip / 5 % 5], PV[ip / 25 % 5], PV[ip / 125]);
            pr_quat b = pr_quat_make(QV[iq % 3], QV[iq / 3 % 3], QV[iq / 9 % 3], QV[iq / 27]);
            pr_quat r1, r2; int ok1 = pr_quat_mul_checked(a, b, &r1), ok2 = pr__quat_mul_checked_portable(a, b, &r2);
            int want = exact_mul_ok(a, b);
            if (ok1 != want || ok2 != want || (ok1 && memcmp(&r1, &r2, sizeof r1))) agree = 0;
            cnt++;
        }
        CHECK(agree && cnt == 50625, "exhaustive cancellation sweep");
    }
#endif
#if defined(__SIZEOF_INT128__)
    /* checked multiply on combinations of extreme component values, against the
       exact criterion; exercises every overflow exit of the fast and portable paths */
    {
        static const int64_t E[] = {0, 1, -1, 2, -2, 3, INT64_C(3037000499), -INT64_C(3037000499),
            INT64_C(2147483647), -INT64_C(2147483648), INT64_C(2147483648), INT64_C(4294967296),
            -INT64_C(4294967296), INT64_C(1) << 40, -(INT64_C(1) << 40), INT64_C(1) << 61,
            -(INT64_C(1) << 61), (INT64_C(1) << 62) - 1, -(INT64_C(1) << 62), INT64_C(1) << 62,
            INT64_MAX, INT64_MIN, INT64_MIN + 1};
        const int NE = (int)(sizeof E / sizeof E[0]);
        int t, agree = 1, nyes = 0, nno = 0;
        for (t = 0; t < 400000; t++) {
            pr_quat a, b, r1, r2; int ok1, ok2, want;
            /* mostly sparse: each component is 0 with probability 1/2 */
            a = pr_quat_make(next_u64() & 1 ? 0 : E[next_u64() % NE], next_u64() & 1 ? 0 : E[next_u64() % NE],
                             next_u64() & 1 ? 0 : E[next_u64() % NE], next_u64() & 1 ? 0 : E[next_u64() % NE]);
            b = pr_quat_make(next_u64() & 1 ? 0 : E[next_u64() % NE], next_u64() & 1 ? 0 : E[next_u64() % NE],
                             next_u64() & 1 ? 0 : E[next_u64() % NE], next_u64() & 1 ? 0 : E[next_u64() % NE]);
            ok1 = pr_quat_mul_checked(a, b, &r1); ok2 = pr__quat_mul_checked_portable(a, b, &r2);
            want = exact_mul_ok(a, b);
            if (ok1 != want || ok2 != want || (ok1 && memcmp(&r1, &r2, sizeof r1))) agree = 0;
            if (want) nyes++; else nno++;
        }
        CHECK(agree && nyes > 1000 && nno > 1000, "extreme-value checked multiply == exact criterion (%d ok, %d rejected)", nyes, nno);
    }
#endif
}

int main(void) {
    test_cube_group();
    test_python_points();
    test_quaternions();
    test_overflow_checks();
    test_approximation();
    test_coverage_extras();
#if defined(__SIZEOF_INT128__) && !defined(PR_NO_INT128)
    CHECK(PR_HAVE_INT128 == 1, "library int128 paths must be enabled when the compiler has __int128");
#endif
#if defined(PR_NO_INT128)
    CHECK(PR_HAVE_INT128 == 0, "PR_NO_INT128 disables the library int128 paths");
#endif
    printf("%d checks, %d failures\n", checks, fails);
    if (fails) { printf("TESTS FAILED\n"); return 1; }
    printf("ALL TESTS PASSED\n");
    return 0;
}
