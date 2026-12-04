/*
 * primerot.h -- exact 3D rotations, header-only C99.
 *
 * Reference: ../prime_rotations.py (math verified in ../lean/PrimeRotations).
 *
 * Three layers:
 *   1. Cube layer (pr_cube): the 24 rotations of the cube as signed
 *      permutations.  perm[i] = where axis i goes, sign[i] = its sign,
 *      matrix M[perm[i]][i] = sign[i], det M = +1.  Applying one is pure data
 *      movement plus sign flips; exact for any numeric type.
 *   2. Integer-quaternion layer (pr_quat, pr_imat): q = (a,b,c,d) in int64,
 *      N = a^2+b^2+c^2+d^2.  M(q) is the un-normalized Euler-Rodrigues integer
 *      matrix; the rotation is M(q)/N.  M(pq) = M(p) M(q).  Applying M(q) to an
 *      integer vector gives an exact integer vector; the true rotated vector
 *      is that result divided by N.
 *   3. Approximation: round(K * unit quaternion) -> integer quaternion whose
 *      rotation is within 2*sqrt(2)/K (Frobenius) of the target, for K >= 2.
 *
 * ----------------------------------------------------------------------------
 * OVERFLOW LIMITS (int64, INT64_MAX = 2^63-1 ~ 9.22e18).  Proven bounds:
 *
 *  (a) Norm.  N = a^2+b^2+c^2+d^2 must be <= INT64_MAX.  Each component is then
 *      <= sqrt(N) <= 3.04e9.  For q = round(K * unit quaternion), N ~ K^2, so
 *      K <= ~3.0e9.
 *
 *  (b) Matrix M(q).  Every entry and every intermediate of the formula is
 *      bounded by N in absolute value (each row of M has Euclidean length N,
 *      and |2(bc-ad)| <= b^2+c^2+a^2+d^2).  So pr_quat_matrix never overflows
 *      when (a) holds.
 *
 *  (c) Apply M(q) to v.  By Cauchy-Schwarz every partial sum of row_i . v is
 *      bounded by N * |v|_2 <= sqrt(3) * N * V, where V = max |v_i|.
 *      Safe iff  sqrt(3) * N * V <= INT64_MAX, i.e.  N * V <= 5.32e18:
 *          K = 2^10 (N ~ 2^20):  V <= 5.0e12
 *          K = 2^16 (N ~ 2^32):  V <= 1.2e9
 *          K = 2^20 (N ~ 2^40):  V <= 4.8e6
 *          K = 2^24 (N ~ 2^48):  V <= 1.8e4
 *      pr_imat_apply_i128 (when __int128 exists) is safe for ALL int64 v
 *      as long as (a) holds: sqrt(3) * 2^63 * 2^63 < 2^127.
 *
 *  (d) Composition.  |components of p*q| and all partial sums are bounded by
 *      sqrt(N(p) N(q)) (Cauchy-Schwarz), and N(pq) = N(p) N(q).  So
 *      pr_quat_mul is safe iff the PRODUCT norm satisfies (a).  Composing n
 *      quaternions of norm ~K^2 gives N ~ K^(2n): need n * log2(K) <= 31.5.
 *          2+k (norm 5):       n <= 27
 *          K = 1000:           n <= 3
 *          K = 2^16:           n <= 1  (cannot compose even two)
 *      Dividing out the gcd of the components (pr_quat_reduce) keeps the same
 *      rotation but rarely helps for generic products.  Exact composition
 *      genuinely needs ~2n*log2(K) bits; there is no free lunch.
 *
 *  (e) Cube layer on integers: negating INT32_MIN / INT64_MIN overflows.  Keep
 *      coordinates > INT_MIN.
 *
 *  Unchecked functions assume the caller respects these limits (overflow is
 *  undefined behaviour in C).  *_checked variants return 0 on overflow and 1
 *  on success, and never overflow internally.
 * ----------------------------------------------------------------------------
 */
#ifndef PRIMEROT_H
#define PRIMEROT_H

#include <stddef.h>
#include <stdint.h>
#include <math.h>

#define PR_INLINE static inline

/* ============================================================ helpers */

#if defined(__GNUC__) || defined(__clang__)
PR_INLINE int pr__mul_ok(int64_t a, int64_t b, int64_t *r) { return !__builtin_mul_overflow(a, b, r); }
PR_INLINE int pr__add_ok(int64_t a, int64_t b, int64_t *r) { return !__builtin_add_overflow(a, b, r); }
#else
PR_INLINE int pr__mul_ok(int64_t a, int64_t b, int64_t *r) {
    if (a > 0) {
        if (b > 0) { if (a > INT64_MAX / b) return 0; }
        else       { if (b < INT64_MIN / a) return 0; }
    } else if (a < 0) {
        if (b > 0) { if (a < INT64_MIN / b) return 0; }
        else       { if (b < 0 && a < INT64_MAX / b) return 0; }
    }
    *r = a * b; return 1;
}
PR_INLINE int pr__add_ok(int64_t a, int64_t b, int64_t *r) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) return 0;
    *r = a + b; return 1;
}
#endif
PR_INLINE int pr__sub_ok(int64_t a, int64_t b, int64_t *r) {
    if (b == INT64_MIN) return 0;
    return pr__add_ok(a, -b, r);
}
/* r = x0*y0 + x1*y1 + x2*y2 (+ x3*y3 if n == 4), checked */
PR_INLINE int pr__dot_ok(int n, const int64_t *x, const int64_t *y, int64_t *r) {
    int64_t acc = 0, t; int i;
    for (i = 0; i < n; i++) {
        if (!pr__mul_ok(x[i], y[i], &t) || !pr__add_ok(acc, t, &acc)) return 0;
    }
    *r = acc; return 1;
}

/* ============================================================ 1. cube layer */

typedef struct { uint8_t perm[3]; int8_t sign[3]; } pr_cube;

PR_INLINE pr_cube pr_cube_make(int p0, int p1, int p2, int s0, int s1, int s2) {
    pr_cube r;
    r.perm[0] = (uint8_t)p0; r.perm[1] = (uint8_t)p1; r.perm[2] = (uint8_t)p2;
    r.sign[0] = (int8_t)s0;  r.sign[1] = (int8_t)s1;  r.sign[2] = (int8_t)s2;
    return r;
}
PR_INLINE pr_cube pr_cube_identity(void) { return pr_cube_make(0, 1, 2, 1, 1, 1); }
/* Quarter turns, right-hand rule (same as RX, RY, RZ in the Python file). */
PR_INLINE pr_cube pr_cube_rx(void) { return pr_cube_make(0, 2, 1, 1, 1, -1); }  /* y->z, z->-y */
PR_INLINE pr_cube pr_cube_ry(void) { return pr_cube_make(2, 1, 0, -1, 1, 1); }  /* z->x, x->-z */
PR_INLINE pr_cube pr_cube_rz(void) { return pr_cube_make(1, 0, 2, 1, -1, 1); }  /* x->y, y->-x */

PR_INLINE int pr_cube_eq(pr_cube a, pr_cube b) {
    int i;
    for (i = 0; i < 3; i++) if (a.perm[i] != b.perm[i] || a.sign[i] != b.sign[i]) return 0;
    return 1;
}

/* Parity of a permutation of {0,1,2}: +1 even, -1 odd. */
PR_INLINE int pr__perm_parity(const uint8_t p[3]) {
    int inv = (p[0] > p[1]) + (p[0] > p[2]) + (p[1] > p[2]);
    return (inv & 1) ? -1 : 1;
}
PR_INLINE int pr_cube_det(pr_cube r) {
    return pr__perm_parity(r.perm) * r.sign[0] * r.sign[1] * r.sign[2];
}
/* 1 iff perm is a permutation, signs are +-1 and det = +1. */
PR_INLINE int pr_cube_valid(pr_cube r) {
    int i, seen = 0;
    for (i = 0; i < 3; i++) {
        if (r.perm[i] > 2 || (r.sign[i] != 1 && r.sign[i] != -1)) return 0;
        seen |= 1 << r.perm[i];
    }
    return seen == 7 && pr_cube_det(r) == 1;
}

/* Packed index 0..23 <-> pr_cube, without a table.
 * idx = 4*permIndex + (two free sign bits); the third sign is fixed by det = +1. */
PR_INLINE pr_cube pr_cube_from_index(int idx) {
    static const uint8_t P[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    const uint8_t *p = P[idx >> 2];
    int s0 = (idx & 1) ? -1 : 1, s1 = (idx & 2) ? -1 : 1;
    int s2 = pr__perm_parity(p) * s0 * s1;
    return pr_cube_make(p[0], p[1], p[2], s0, s1, s2);
}
PR_INLINE int pr_cube_to_index(pr_cube r) {
    int pi = r.perm[0] * 2 + (r.perm[1] > r.perm[2]);   /* lexicographic rank */
    return 4 * pi + (r.sign[0] < 0) + 2 * (r.sign[1] < 0);
}

/* Packed-index composition: pr_cube_index_compose(a, b) == to_index(compose(a, b)).
 * One table load (576 bytes).  Table generated from pr_cube_compose and checked
 * exhaustively in test_primerot.c. */
static const uint8_t pr__cube_mul_table[24][24] = {
    { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15,16,17,18,19,20,21,22,23},
    { 1, 0, 3, 2, 7, 6, 5, 4,10,11, 8, 9,14,15,12,13,19,18,17,16,21,20,23,22},
    { 2, 3, 0, 1, 6, 7, 4, 5, 9, 8,11,10,15,14,13,12,17,16,19,18,23,22,21,20},
    { 3, 2, 1, 0, 5, 4, 7, 6,11,10, 9, 8,13,12,15,14,18,19,16,17,22,23,20,21},
    { 4, 5, 6, 7, 2, 3, 0, 1,16,17,18,19,22,23,20,21, 9, 8,11,10,13,12,15,14},
    { 5, 4, 7, 6, 1, 0, 3, 2,18,19,16,17,20,21,22,23,10,11, 8, 9,12,13,14,15},
    { 6, 7, 4, 5, 0, 1, 2, 3,17,16,19,18,21,20,23,22, 8, 9,10,11,14,15,12,13},
    { 7, 6, 5, 4, 3, 2, 1, 0,19,18,17,16,23,22,21,20,11,10, 9, 8,15,14,13,12},
    { 8, 9,10,11,14,15,12,13, 0, 1, 2, 3, 6, 7, 4, 5,21,20,23,22,17,16,19,18},
    { 9, 8,11,10,13,12,15,14, 2, 3, 0, 1, 4, 5, 6, 7,22,23,20,21,16,17,18,19},
    {10,11, 8, 9,12,13,14,15, 1, 0, 3, 2, 5, 4, 7, 6,20,21,22,23,18,19,16,17},
    {11,10, 9, 8,15,14,13,12, 3, 2, 1, 0, 7, 6, 5, 4,23,22,21,20,19,18,17,16},
    {12,13,14,15, 8, 9,10,11,20,21,22,23,16,17,18,19, 0, 1, 2, 3, 4, 5, 6, 7},
    {13,12,15,14,11,10, 9, 8,22,23,20,21,18,19,16,17, 3, 2, 1, 0, 5, 4, 7, 6},
    {14,15,12,13,10,11, 8, 9,21,20,23,22,19,18,17,16, 1, 0, 3, 2, 7, 6, 5, 4},
    {15,14,13,12, 9, 8,11,10,23,22,21,20,17,16,19,18, 2, 3, 0, 1, 6, 7, 4, 5},
    {16,17,18,19,20,21,22,23, 4, 5, 6, 7, 0, 1, 2, 3,12,13,14,15, 8, 9,10,11},
    {17,16,19,18,23,22,21,20, 6, 7, 4, 5, 2, 3, 0, 1,15,14,13,12, 9, 8,11,10},
    {18,19,16,17,22,23,20,21, 5, 4, 7, 6, 3, 2, 1, 0,13,12,15,14,11,10, 9, 8},
    {19,18,17,16,21,20,23,22, 7, 6, 5, 4, 1, 0, 3, 2,14,15,12,13,10,11, 8, 9},
    {20,21,22,23,18,19,16,17,12,13,14,15,10,11, 8, 9, 5, 4, 7, 6, 1, 0, 3, 2},
    {21,20,23,22,17,16,19,18,14,15,12,13, 8, 9,10,11, 6, 7, 4, 5, 0, 1, 2, 3},
    {22,23,20,21,16,17,18,19,13,12,15,14, 9, 8,11,10, 4, 5, 6, 7, 2, 3, 0, 1},
    {23,22,21,20,19,18,17,16,15,14,13,12,11,10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0}
};
static const uint8_t pr__cube_inv_table[24] = {0,1,2,3,6,5,4,7,8,10,9,11,16,19,17,18,12,14,15,13,21,20,22,23};
PR_INLINE int pr_cube_index_compose(int a, int b) { return pr__cube_mul_table[a][b]; }
PR_INLINE int pr_cube_index_inverse(int a) { return pr__cube_inv_table[a]; }

/* self after other:  perm[i] = a.perm[b.perm[i]], sign[i] = a.sign[b.perm[i]] * b.sign[i] */
PR_INLINE pr_cube pr_cube_compose(pr_cube a, pr_cube b) {
    pr_cube r; int i;
    for (i = 0; i < 3; i++) {
        r.perm[i] = a.perm[b.perm[i]];
        r.sign[i] = (int8_t)(a.sign[b.perm[i]] * b.sign[i]);
    }
    return r;
}
/* Inverse = transpose. */
PR_INLINE pr_cube pr_cube_inverse(pr_cube r) {
    pr_cube s; int i;
    for (i = 0; i < 3; i++) { s.perm[r.perm[i]] = (uint8_t)i; s.sign[r.perm[i]] = r.sign[i]; }
    return s;
}
PR_INLINE void pr_cube_to_matrix(pr_cube r, int M[3][3]) {
    int i, j;
    for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) M[i][j] = 0;
    for (i = 0; i < 3; i++) M[r.perm[i]][i] = r.sign[i];
}

/* out = M v.  out must not alias v. */
#define PR__CUBE_APPLY(NAME, T)                                               \
PR_INLINE void NAME(pr_cube r, const T v[3], T out[3]) {                      \
    out[r.perm[0]] = (T)(r.sign[0] * v[0]);                                   \
    out[r.perm[1]] = (T)(r.sign[1] * v[1]);                                   \
    out[r.perm[2]] = (T)(r.sign[2] * v[2]);                                   \
}
PR__CUBE_APPLY(pr_cube_apply_f,   float)
PR__CUBE_APPLY(pr_cube_apply_d,   double)
PR__CUBE_APPLY(pr_cube_apply_i32, int32_t)
PR__CUBE_APPLY(pr_cube_apply_i64, int64_t)
#undef PR__CUBE_APPLY

/* Array apply: out[3i..3i+2] = M in[3i..3i+2] for i < n (AoS layout).
 * Dispatches ONCE on the cube index to one of 24 loops whose permutation and
 * signs are compile-time constants, so the compiler can turn each into pure
 * shuffles + negations (vectorizable).  The per-vector pr_cube_apply_* above
 * uses runtime indices and generally does not vectorize.  in/out must not overlap. */
#define PR__CC(T, par, p0, p1, p2, s0, s1)                                     \
    case 4 * ((p0) * 2 + ((p1) > (p2))) + ((s0) < 0) + 2 * ((s1) < 0):         \
        for (i = 0; i < n; i++) {                                              \
            T x = in[3*i], y = in[3*i+1], z = in[3*i+2];                       \
            out[3*i+(p0)] = (s0) > 0 ? x : (T)-x;                              \
            out[3*i+(p1)] = (s1) > 0 ? y : (T)-y;                              \
            out[3*i+(p2)] = ((par)*(s0)*(s1)) > 0 ? z : (T)-z;                 \
        }                                                                      \
        break;
#define PR__CC4(T, par, p0, p1, p2)                                            \
    PR__CC(T, par, p0, p1, p2, 1, 1)  PR__CC(T, par, p0, p1, p2, -1, 1)       \
    PR__CC(T, par, p0, p1, p2, 1, -1) PR__CC(T, par, p0, p1, p2, -1, -1)
#define PR__CUBE_ARRAY(NAME, T)                                                \
PR_INLINE void NAME(pr_cube r, const T *restrict in, T *restrict out, size_t n) { \
    size_t i;                                                                  \
    switch (pr_cube_to_index(r)) {                                             \
    PR__CC4(T,  1, 0, 1, 2) PR__CC4(T, -1, 0, 2, 1) PR__CC4(T, -1, 1, 0, 2)    \
    PR__CC4(T,  1, 1, 2, 0) PR__CC4(T,  1, 2, 0, 1) PR__CC4(T, -1, 2, 1, 0)    \
    default: break;                                                            \
    }                                                                          \
}
PR__CUBE_ARRAY(pr_cube_apply_array_f,   float)
PR__CUBE_ARRAY(pr_cube_apply_array_d,   double)
PR__CUBE_ARRAY(pr_cube_apply_array_i32, int32_t)
PR__CUBE_ARRAY(pr_cube_apply_array_i64, int64_t)
#undef PR__CUBE_ARRAY
#undef PR__CC4
#undef PR__CC

/* ============================================================ 2. integer quaternions */

typedef struct { int64_t a, b, c, d; } pr_quat;

/* Integer rotation matrix with its denominator: rotation = m / N. */
typedef struct { int64_t m[3][3]; int64_t N; } pr_imat;

PR_INLINE pr_quat pr_quat_make(int64_t a, int64_t b, int64_t c, int64_t d) {
    pr_quat q; q.a = a; q.b = b; q.c = c; q.d = d; return q;
}
PR_INLINE pr_quat pr_quat_conj(pr_quat q) { return pr_quat_make(q.a, -q.b, -q.c, -q.d); }

PR_INLINE int64_t pr_quat_norm(pr_quat q) { return q.a*q.a + q.b*q.b + q.c*q.c + q.d*q.d; }
PR_INLINE int pr_quat_norm_checked(pr_quat q, int64_t *N) {
    int64_t x[4]; x[0] = q.a; x[1] = q.b; x[2] = q.c; x[3] = q.d;
    return pr__dot_ok(4, x, x, N);
}

/* Hamilton product p*q (same formula as qmul in the Python file). */
PR_INLINE pr_quat pr_quat_mul(pr_quat p, pr_quat q) {
    return pr_quat_make(p.a*q.a - p.b*q.b - p.c*q.c - p.d*q.d,
                        p.a*q.b + p.b*q.a + p.c*q.d - p.d*q.c,
                        p.a*q.c - p.b*q.d + p.c*q.a + p.d*q.b,
                        p.a*q.d + p.b*q.c - p.c*q.b + p.d*q.a);
}
PR_INLINE int pr_quat_mul_checked(pr_quat p, pr_quat q, pr_quat *out) {
    int64_t A[4], r[4];
    int64_t x0[4], x1[4], x2[4], x3[4];
    if (q.b == INT64_MIN || q.c == INT64_MIN || q.d == INT64_MIN) return 0;
    A[0] = p.a; A[1] = p.b; A[2] = p.c; A[3] = p.d;
    x0[0] =  q.a; x0[1] = -q.b; x0[2] = -q.c; x0[3] = -q.d;
    x1[0] =  q.b; x1[1] =  q.a; x1[2] =  q.d; x1[3] = -q.c;
    x2[0] =  q.c; x2[1] = -q.d; x2[2] =  q.a; x2[3] =  q.b;
    x3[0] =  q.d; x3[1] =  q.c; x3[2] = -q.b; x3[3] =  q.a;
    if (!pr__dot_ok(4, A, x0, &r[0]) || !pr__dot_ok(4, A, x1, &r[1]) ||
        !pr__dot_ok(4, A, x2, &r[2]) || !pr__dot_ok(4, A, x3, &r[3])) return 0;
    *out = pr_quat_make(r[0], r[1], r[2], r[3]);
    return 1;
}

PR_INLINE int64_t pr__gcd(int64_t x, int64_t y) {
    uint64_t a = x < 0 ? (uint64_t)0 - (uint64_t)x : (uint64_t)x;
    uint64_t b = y < 0 ? (uint64_t)0 - (uint64_t)y : (uint64_t)y;
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return (int64_t)a;
}
/* Divide out the gcd of the components: same rotation, smaller N. */
PR_INLINE pr_quat pr_quat_reduce(pr_quat q) {
    int64_t g = pr__gcd(pr__gcd(q.a, q.b), pr__gcd(q.c, q.d));
    if (g <= 1) return q;
    return pr_quat_make(q.a / g, q.b / g, q.c / g, q.d / g);
}

/* Un-normalized Euler-Rodrigues matrix (qrot in the Python file, times N). */
PR_INLINE pr_imat pr_quat_matrix(pr_quat q) {
    pr_imat R;
    int64_t a = q.a, b = q.b, c = q.c, d = q.d;
    int64_t aa = a*a, bb = b*b, cc = c*c, dd = d*d;
    R.m[0][0] = aa + bb - cc - dd; R.m[0][1] = 2*(b*c - a*d);     R.m[0][2] = 2*(b*d + a*c);
    R.m[1][0] = 2*(b*c + a*d);     R.m[1][1] = aa - bb + cc - dd; R.m[1][2] = 2*(c*d - a*b);
    R.m[2][0] = 2*(b*d - a*c);     R.m[2][1] = 2*(c*d + a*b);     R.m[2][2] = aa - bb - cc + dd;
    R.N = aa + bb + cc + dd;
    return R;
}
/* By bound (b), the matrix is overflow-free iff the norm is. */
PR_INLINE int pr_quat_matrix_checked(pr_quat q, pr_imat *R) {
    int64_t N;
    if (!pr_quat_norm_checked(q, &N)) return 0;
    *R = pr_quat_matrix(q);
    return 1;
}

/* out = m v (exact).  The rotated vector is out / R->N.  out must not alias v. */
PR_INLINE void pr_imat_apply(const pr_imat *R, const int64_t v[3], int64_t out[3]) {
    int i;
    for (i = 0; i < 3; i++)
        out[i] = R->m[i][0]*v[0] + R->m[i][1]*v[1] + R->m[i][2]*v[2];
}
PR_INLINE int pr_imat_apply_checked(const pr_imat *R, const int64_t v[3], int64_t out[3]) {
    int i; int64_t t[3];
    for (i = 0; i < 3; i++) if (!pr__dot_ok(3, R->m[i], v, &t[i])) return 0;
    out[0] = t[0]; out[1] = t[1]; out[2] = t[2];
    return 1;
}
/* Convenience: compute M(q) v and return N (unchecked; see bound (c)). */
PR_INLINE int64_t pr_quat_apply(pr_quat q, const int64_t v[3], int64_t out[3]) {
    pr_imat R = pr_quat_matrix(q);
    pr_imat_apply(&R, v, out);
    return R.N;
}
PR_INLINE int pr_quat_apply_checked(pr_quat q, const int64_t v[3], int64_t out[3], int64_t *N) {
    pr_imat R;
    if (!pr_quat_matrix_checked(q, &R) || !pr_imat_apply_checked(&R, v, out)) return 0;
    *N = R.N;
    return 1;
}

#if defined(__SIZEOF_INT128__)
typedef __int128 pr_i128;
/* Safe for every int64 v whenever R came from a quaternion satisfying (a). */
PR_INLINE void pr_imat_apply_i128(const pr_imat *R, const int64_t v[3], pr_i128 out[3]) {
    int i;
    for (i = 0; i < 3; i++)
        out[i] = (pr_i128)R->m[i][0]*v[0] + (pr_i128)R->m[i][1]*v[1] + (pr_i128)R->m[i][2]*v[2];
}
/* Hamilton product with 128-bit output: safe for any int64 inputs, so two
 * quaternions of norm up to 2^63 can be composed (result norm up to 2^126;
 * compute that norm yourself in wider arithmetic if needed). */
typedef struct { pr_i128 a, b, c, d; } pr_quat128;
PR_INLINE pr_quat128 pr_quat_mul_i128(pr_quat p, pr_quat q) {
    pr_quat128 r;
    r.a = (pr_i128)p.a*q.a - (pr_i128)p.b*q.b - (pr_i128)p.c*q.c - (pr_i128)p.d*q.d;
    r.b = (pr_i128)p.a*q.b + (pr_i128)p.b*q.a + (pr_i128)p.c*q.d - (pr_i128)p.d*q.c;
    r.c = (pr_i128)p.a*q.c - (pr_i128)p.b*q.d + (pr_i128)p.c*q.a + (pr_i128)p.d*q.b;
    r.d = (pr_i128)p.a*q.d + (pr_i128)p.b*q.c - (pr_i128)p.c*q.b + (pr_i128)p.d*q.a;
    return r;
}
#endif

/* ---- conversion to floating point ---- */
PR_INLINE void pr_imat_to_double(const pr_imat *R, double out[3][3]) {
    int i, j; double n = (double)R->N;
    for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) out[i][j] = (double)R->m[i][j] / n;
}
PR_INLINE void pr_quat_to_double_matrix(pr_quat q, double out[3][3]) {
    pr_imat R = pr_quat_matrix(q);
    pr_imat_to_double(&R, out);
}
/* Unit double quaternion (w, x, y, z). */
PR_INLINE void pr_quat_to_double(pr_quat q, double out[4]) {
    double n = sqrt((double)pr_quat_norm(q));
    out[0] = (double)q.a / n; out[1] = (double)q.b / n;
    out[2] = (double)q.c / n; out[3] = (double)q.d / n;
}
/* Exact integer apply, then one division by N per component (correctly
 * rounded double of the exact rational result, up to the int64->double
 * conversion when |m v| > 2^53). */
PR_INLINE void pr_imat_apply_to_double(const pr_imat *R, const int64_t v[3], double out[3]) {
    int64_t t[3]; double n = (double)R->N;
    pr_imat_apply(R, v, t);
    out[0] = (double)t[0] / n; out[1] = (double)t[1] / n; out[2] = (double)t[2] / n;
}

/* ============================================================ 3. approximation */

/* q = round(K * (cos(t/2), sin(t/2) * axis/|axis|)).  Returns 0 if the axis is
 * zero, K is not in [1, 3.0e9], or the rounded quaternion is zero.
 * Error: rotation(q) differs from the exact rotation by at most
 * 2*sqrt(2) * asin(1/K)  (Frobenius norm) ~ 2.83/K. */
PR_INLINE int pr_quat_from_axis_angle(double ax, double ay, double az, double angle,
                                      double K, pr_quat *out) {
    double n = sqrt(ax*ax + ay*ay + az*az), s, c;
    pr_quat q;
    if (!(n > 0.0) || !(K >= 1.0) || !(K <= 3.0e9)) return 0;
    s = sin(0.5 * angle) / n; c = cos(0.5 * angle);
    q = pr_quat_make((int64_t)llround(K * c),      (int64_t)llround(K * s * ax),
                     (int64_t)llround(K * s * ay), (int64_t)llround(K * s * az));
    if (q.a == 0 && q.b == 0 && q.c == 0 && q.d == 0) return 0;
    *out = q;
    return 1;
}

#endif /* PRIMEROT_H */
