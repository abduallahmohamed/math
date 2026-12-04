/* Storage (bits per rotation) versus approximation error.
 *
 *   clang -std=c99 -O2 storage_primerot.c -o storage -lm && ./storage
 *
 * Error metric: max over NS = 10,000 random rotations (uniform on SO(3): unit
 * quaternions uniform on S^3, fixed seed) of the Frobenius norm
 * || R(stored) - R(exact) ||_F, with R computed in double.
 *
 * Encodings:
 *  (a) integer quaternion q = round(K * unit quaternion), K fixed and known to
 *      the decoder.  |components| <= K.
 *        signed:     4 components in two's complement, ceil(log2(K+1)) + 1 bits
 *                    each (the minimum width holding [-K, K]).
 *        canonical:  use q ~ -q to make a >= 0, store 4 magnitudes of
 *                    ceil(log2(K+1)) bits + 3 sign bits for b, c, d.
 *      K = smallest K found with max error <= eps: bisection on K, then an
 *      exhaustive downward scan (all K <= 5000 exhaustively; otherwise the
 *      window [0.95 K*, K*) capped at 3000 values), because the max error is not
 *      strictly monotone in K.
 *  (b) "smallest three": flip q so its largest-magnitude component is positive,
 *      drop it (2-bit index), quantize the other three uniformly to b bits on
 *      [-1/sqrt2, 1/sqrt2] (2^b levels including both endpoints), and
 *      reconstruct the dropped one as sqrt(1 - sum of squares).  3b + 2 bits.
 *      b = smallest b (scanning up from 1) with max error <= eps.
 *  (c) float32 quaternion, 128 bits; R = M(q)/|q|^2 from the stored floats.
 *  (d) cube index, 5 bits: exact for the 24 cube rotations only, not a general
 *      encoding.
 *
 * Output: a human table on stdout and storage_results.csv in the cwd.
 */
#include "alt_reps.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NS 10000

static uint64_t rng = 0x2545F4914F6CDD1Dull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static double rndu(void) { return (double)(rnd() >> 11) / 9007199254740992.0; }

static double Q[NS][4];        /* exact unit quaternions */
static double R[NS][9];        /* exact rotation matrices */

/* rotation matrix of an arbitrary non-zero quaternion: M(q)/|q|^2, in double */
static void rot_of(const double q[4], double M[9]) {
    double w = q[0], a = q[1], b = q[2], c = q[3], n = w*w + a*a + b*b + c*c;
    M[0] = (w*w + a*a - b*b - c*c) / n; M[1] = 2*(a*b - w*c) / n;           M[2] = 2*(a*c + w*b) / n;
    M[3] = 2*(a*b + w*c) / n;           M[4] = (w*w - a*a + b*b - c*c) / n; M[5] = 2*(b*c - w*a) / n;
    M[6] = 2*(a*c - w*b) / n;           M[7] = 2*(b*c + w*a) / n;           M[8] = (w*w - a*a - b*b + c*c) / n;
}
static double frob(const double A[9], const double B[9]) {
    double s = 0; int i; for (i = 0; i < 9; i++) s += (A[i] - B[i]) * (A[i] - B[i]); return sqrt(s);
}

/* (a) integer quaternion at scale K: exact integer matrix, then / N */
static double err_int(int64_t K) {
    double worst = 0; int s;
    for (s = 0; s < NS; s++) {
        pr_quat q = pr_quat_make(llround(K * Q[s][0]), llround(K * Q[s][1]), llround(K * Q[s][2]), llround(K * Q[s][3]));
        double M[9], e; int i, j; double D[3][3];
        if (q.a == 0 && q.b == 0 && q.c == 0 && q.d == 0) return 1e9;
        pr_quat_to_double_matrix(q, D);
        for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) M[3*i+j] = D[i][j];
        e = frob(M, R[s]); if (e > worst) worst = e;
    }
    return worst;
}
static int bits_for(int64_t K) { int b = 0; while (((int64_t)1 << b) < K + 1) b++; return b; }  /* ceil(log2(K+1)) */

/* (b) smallest three at b bits */
static double err_s3(int b) {
    double worst = 0, s = 1.0 / sqrt(2.0), L = ldexp(1.0, b) - 1.0; int t;
    for (t = 0; t < NS; t++) {
        double q[4], r[4], M[9], ss = 0, e; int i, big = 0;
        memcpy(q, Q[t], sizeof q);
        for (i = 1; i < 4; i++) if (fabs(q[i]) > fabs(q[big])) big = i;
        if (q[big] < 0) for (i = 0; i < 4; i++) q[i] = -q[i];
        for (i = 0; i < 4; i++) {
            double x, idx;
            if (i == big) continue;
            x = q[i]; if (x > s) x = s; if (x < -s) x = -s;
            idx = floor((x + s) / (2 * s) * L + 0.5);
            r[i] = -s + idx * (2 * s / L); ss += r[i] * r[i];
        }
        r[big] = sqrt(ss < 1 ? 1 - ss : 0);
        rot_of(r, M);
        e = frob(M, R[t]); if (e > worst) worst = e;
    }
    return worst;
}
/* (c) float32 */
static double err_f32(void) {
    double worst = 0; int t;
    for (t = 0; t < NS; t++) {
        double r[4], M[9], e; int i;
        for (i = 0; i < 4; i++) r[i] = (double)(float)Q[t][i];
        rot_of(r, M); e = frob(M, R[t]); if (e > worst) worst = e;
    }
    return worst;
}

/* (e) rational 3x3 matrix with common denominator, from the K-approximation:
   M(q)/N(q) reduced by the gcd of all 9 numerators and N; returns the largest
   reduced denominator over the samples (|numerators| <= den). */
static int64_t ratmat_maxden(int64_t K) {
    int64_t worst = 0; int s;
    for (s = 0; s < NS; s++) {
        pr_quat q = pr_quat_make(llround(K * Q[s][0]), llround(K * Q[s][1]), llround(K * Q[s][2]), llround(K * Q[s][3]));
        ar_ratmat A = ar_ratmat_from_quat(q);
        ar_ratmat_reduce(&A);
        if (A.den > worst) worst = A.den;
    }
    return worst;
}
/* (f) Q1.30 fixed-point quaternion: 4 x int32 */
static double err_q130(void) {
    double worst = 0; int t;
    for (t = 0; t < NS; t++) {
        double r[4], M[9], e; ar_fxq F = ar_fxq_from_double(Q[t]);
        ar_fxq_to_double(F, r); rot_of(r, M); e = frob(M, R[t]); if (e > worst) worst = e;
    }
    return worst;
}

int main(void) {
    static const double eps[5] = {1e-2, 1e-3, 1e-4, 1e-5, 1e-6};
    FILE *csv; int t, e;
    for (t = 0; t < NS; t++) {
        double n; int i;
        do { n = 0; for (i = 0; i < 4; i++) { Q[t][i] = 2 * rndu() - 1; n += Q[t][i] * Q[t][i]; } } while (n > 1 || n < 1e-6);
        n = sqrt(n); for (i = 0; i < 4; i++) Q[t][i] /= n;
        rot_of(Q[t], R[t]);
    }
    csv = fopen("storage_results.csv", "w");
    if (!csv) { perror("storage_results.csv"); return 1; }
    fprintf(csv, "eps,intquat_K,intquat_maxerr,intquat_bits_signed,intquat_bits_canonical,"
                 "smallest3_b,smallest3_maxerr,smallest3_bits,float32_bits,float32_maxerr,cube_index_bits,"
                 "ratmat_K,ratmat_max_reduced_den,ratmat_bits,fixedq130_bits,fixedq130_maxerr\n");
    {
        double f32 = err_f32(), q130 = err_q130();
        printf("max Frobenius error over %d random rotations\n\n", NS);
        printf("| eps | int-quat K | its max err | bits (signed) | bits (canonical q~-q) | smallest-3 b | its max err | bits (3b+2) | float32 quat (bits, max err) | cube index |\n");
        printf("|---|---|---|---|---|---|---|---|---|---|\n");
        for (e = 0; e < 5; e++) {
            int64_t lo = 1, hi = 1, K, k, lowest; double eK; int b; double eb;
            while (err_int(hi) > eps[e]) hi *= 2;
            while (lo < hi) { int64_t mid = lo + (hi - lo) / 2; if (err_int(mid) <= eps[e]) hi = mid; else lo = mid + 1; }
            K = lo; lowest = K;
            {
                int64_t start = K <= 5000 ? 1 : (int64_t)(0.95 * (double)K);
                if (K > 5000 && K - start > 3000) start = K - 3000;
                for (k = start; k < K; k++) if (err_int(k) <= eps[e]) { lowest = k; break; }
            }
            K = lowest; eK = err_int(K);
            for (b = 1; b < 40; b++) if ((eb = err_s3(b)) <= eps[e]) break;
            printf("| %.0e | %lld | %.3e | %d | %d | %d | %.3e | %d | 128, %.2e | 5, exact for 24 rotations only |\n",
                   eps[e], (long long)K, eK, 4 * (bits_for(K) + 1), 4 * bits_for(K) + 3, b, eb, 3 * b + 2, f32);
            {
                int64_t md = ratmat_maxden(K); int bd = bits_for(md);
                fprintf(csv, "%g,%lld,%.6e,%d,%d,%d,%.6e,%d,128,%.6e,5,%lld,%lld,%d,128,%.6e\n", eps[e], (long long)K, eK,
                        4 * (bits_for(K) + 1), 4 * bits_for(K) + 3, b, eb, 3 * b + 2, f32,
                        (long long)K, (long long)md, 9 * (bd + 1) + bd, q130);
                printf("    rational matrix at the same K: max reduced denominator %lld -> 9 x %d + %d = %d bits;"
                       " Q1.30 quaternion: 128 bits, max err %.2e\n", (long long)md, bd + 1, bd, 9 * (bd + 1) + bd, q130);
            }
        }
    }
    fclose(csv);
    return 0;
}
