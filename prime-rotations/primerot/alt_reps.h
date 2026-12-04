/*
 * alt_reps.h -- comparison representations for primerot (not part of the library API).
 *
 * (a) ar_ratmat: rational 3x3 rotation matrix with a common denominator,
 *     9 int64 numerators + 1 int64 denominator, value = m / den.  Exact.
 *     Composition = integer matrix product, den = denA * denB; optionally
 *     gcd-reduced (divide all 9 numerators and den by their gcd).
 *     Overflow: for rotation matrices every row/column of m has Euclidean length
 *     den, so by Cauchy-Schwarz every product and partial sum of the matrix
 *     product is bounded by denA*denB: composition is safe if denA*denB <=
 *     INT64_MAX -- the same limit as the quaternion product N(p)N(q), unless
 *     gcd reduction shrinks den (it can, e.g. for factors of even norm).
 *     Apply: m v (int64), the same arithmetic as pr_imat_apply.
 *
 * (b) ar_fxq: fixed-point quaternion, int32 Q1.30 (value = x / 2^30).
 *     Reproducible (pure integer arithmetic, bit-identical everywhere) but NOT
 *     exact: every product is rounded to Q1.30 (round half up, i.e.
 *     floor(x + 1/2), implemented with shifts of non-negative values only, so it
 *     does not rely on implementation-defined right shifts of negative numbers).
 *     |components| <= 2^30 for |q| <= 1; products < 2^60, sums of 4 < 2^62: no
 *     int64 overflow while |q| stays <= ~1.9.
 */
#ifndef ALT_REPS_H
#define ALT_REPS_H

#include "primerot.h"

/* ------------------------------------------------------------ (a) rational matrix */
typedef struct { int64_t m[9]; int64_t den; } ar_ratmat;

PR_INLINE ar_ratmat ar_ratmat_from_quat(pr_quat q) {
    pr_imat R = pr_quat_matrix(q); ar_ratmat A; int i, j;
    for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) A.m[3*i+j] = R.m[i][j];
    A.den = R.N;
    return A;
}
PR_INLINE ar_ratmat ar_ratmat_mul(const ar_ratmat *A, const ar_ratmat *B) {
    ar_ratmat C; const int64_t *a = A->m, *b = B->m;
    C.m[0] = a[0]*b[0] + a[1]*b[3] + a[2]*b[6]; C.m[1] = a[0]*b[1] + a[1]*b[4] + a[2]*b[7]; C.m[2] = a[0]*b[2] + a[1]*b[5] + a[2]*b[8];
    C.m[3] = a[3]*b[0] + a[4]*b[3] + a[5]*b[6]; C.m[4] = a[3]*b[1] + a[4]*b[4] + a[5]*b[7]; C.m[5] = a[3]*b[2] + a[4]*b[5] + a[5]*b[8];
    C.m[6] = a[6]*b[0] + a[7]*b[3] + a[8]*b[6]; C.m[7] = a[6]*b[1] + a[7]*b[4] + a[8]*b[7]; C.m[8] = a[6]*b[2] + a[7]*b[5] + a[8]*b[8];
    C.den = A->den * B->den;
    return C;
}
/* 1 iff every product, partial sum and the denominator product fit in int64. */
PR_INLINE int ar_ratmat_mul_checked(const ar_ratmat *A, const ar_ratmat *B, ar_ratmat *C) {
    ar_ratmat T; int i, j;
    for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) {
        int64_t row[3], col[3];
        row[0] = A->m[3*i]; row[1] = A->m[3*i+1]; row[2] = A->m[3*i+2];
        col[0] = B->m[j];   col[1] = B->m[3+j];   col[2] = B->m[6+j];
        if (!pr__dot_ok(3, row, col, &T.m[3*i+j])) return 0;
    }
    if (!pr__mul_ok(A->den, B->den, &T.den)) return 0;
    *C = T;
    return 1;
}
/* Divide numerators and denominator by their gcd; keeps den > 0. */
PR_INLINE void ar_ratmat_reduce(ar_ratmat *A) {
    int64_t g = A->den; int i;
    for (i = 0; i < 9 && g != 1; i++) g = pr__gcd(g, A->m[i]);
    if (g > 1) { for (i = 0; i < 9; i++) A->m[i] /= g; A->den /= g; }
    if (A->den < 0) { for (i = 0; i < 9; i++) A->m[i] = -A->m[i]; A->den = -A->den; }
}
PR_INLINE void ar_ratmat_apply(const ar_ratmat *A, const int64_t v[3], int64_t out[3]) {
    out[0] = A->m[0]*v[0] + A->m[1]*v[1] + A->m[2]*v[2];
    out[1] = A->m[3]*v[0] + A->m[4]*v[1] + A->m[5]*v[2];
    out[2] = A->m[6]*v[0] + A->m[7]*v[1] + A->m[8]*v[2];
}

/* ------------------------------------------------------------ (b) fixed-point Q1.30 */
#define AR_FX_SHIFT 30
typedef struct { int32_t w, x, y, z; } ar_fxq;

/* floor((s + 2^(k-1)) / 2^k) for any int64 s with |s| < 2^62: round half up,
   using only shifts of non-negative values (portable, no implementation-defined
   behaviour). */
PR_INLINE int64_t ar__round_shift(int64_t s, int k) {
    int64_t t = s + ((int64_t)1 << (k - 1));
    if (t >= 0) return t >> k;
    return -((-t + ((int64_t)1 << k) - 1) >> k);
}
PR_INLINE int32_t ar__fx_from_double(double x) {
    double s = floor(x * 1073741824.0 + 0.5);
    if (s > 2147483647.0) s = 2147483647.0;
    if (s < -2147483648.0) s = -2147483648.0;
    return (int32_t)s;
}
PR_INLINE ar_fxq ar_fxq_from_double(const double q[4]) {
    ar_fxq r;
    r.w = ar__fx_from_double(q[0]); r.x = ar__fx_from_double(q[1]);
    r.y = ar__fx_from_double(q[2]); r.z = ar__fx_from_double(q[3]);
    return r;
}
PR_INLINE void ar_fxq_to_double(ar_fxq q, double out[4]) {
    out[0] = q.w / 1073741824.0; out[1] = q.x / 1073741824.0;
    out[2] = q.y / 1073741824.0; out[3] = q.z / 1073741824.0;
}
/* Hamilton product, one rounding per output component. */
PR_INLINE ar_fxq ar_fxq_mul(ar_fxq p, ar_fxq q) {
    int64_t pw = p.w, px = p.x, py = p.y, pz = p.z, qw = q.w, qx = q.x, qy = q.y, qz = q.z;
    ar_fxq r;
    r.w = (int32_t)ar__round_shift(pw*qw - px*qx - py*qy - pz*qz, AR_FX_SHIFT);
    r.x = (int32_t)ar__round_shift(pw*qx + px*qw + py*qz - pz*qy, AR_FX_SHIFT);
    r.y = (int32_t)ar__round_shift(pw*qy - px*qz + py*qw + pz*qx, AR_FX_SHIFT);
    r.z = (int32_t)ar__round_shift(pw*qz + px*qy - py*qx + pz*qw, AR_FX_SHIFT);
    return r;
}
/* Q1.30 rotation matrix of a (near-)unit fixed quaternion: Euler-Rodrigues terms
   in Q2.60, rounded once to Q1.30.  Assumes |q| ~ 1 (no division by the norm). */
PR_INLINE void ar_fxq_to_mat(ar_fxq q, int32_t M[9]) {
    int64_t a = q.w, b = q.x, c = q.y, d = q.z;
    M[0] = (int32_t)ar__round_shift(a*a + b*b - c*c - d*d, AR_FX_SHIFT);
    M[1] = (int32_t)ar__round_shift(2*(b*c - a*d), AR_FX_SHIFT);
    M[2] = (int32_t)ar__round_shift(2*(b*d + a*c), AR_FX_SHIFT);
    M[3] = (int32_t)ar__round_shift(2*(b*c + a*d), AR_FX_SHIFT);
    M[4] = (int32_t)ar__round_shift(a*a - b*b + c*c - d*d, AR_FX_SHIFT);
    M[5] = (int32_t)ar__round_shift(2*(c*d - a*b), AR_FX_SHIFT);
    M[6] = (int32_t)ar__round_shift(2*(b*d - a*c), AR_FX_SHIFT);
    M[7] = (int32_t)ar__round_shift(2*(c*d + a*b), AR_FX_SHIFT);
    M[8] = (int32_t)ar__round_shift(a*a - b*b - c*c + d*d, AR_FX_SHIFT);
}
/* out = round(M v / 2^30) for int32 vectors with |v_i| <= 2^30 (then |M v| <=
   3 * 2^60 < 2^62 before the shift, and the rotated result fits in int32 for
   |v|_2 < 2^31). */
PR_INLINE void ar_fxmat_apply(const int32_t M[9], const int32_t v[3], int32_t out[3]) {
    int64_t x = v[0], y = v[1], z = v[2];
    out[0] = (int32_t)ar__round_shift((int64_t)M[0]*x + (int64_t)M[1]*y + (int64_t)M[2]*z, AR_FX_SHIFT);
    out[1] = (int32_t)ar__round_shift((int64_t)M[3]*x + (int64_t)M[4]*y + (int64_t)M[5]*z, AR_FX_SHIFT);
    out[2] = (int32_t)ar__round_shift((int64_t)M[6]*x + (int64_t)M[7]*y + (int64_t)M[8]*z, AR_FX_SHIFT);
}

#endif /* ALT_REPS_H */
