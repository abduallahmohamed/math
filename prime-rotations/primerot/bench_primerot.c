/* Microbenchmarks for primerot.h vs standard floating-point rotation methods.
 *
 *   clang -std=c99 -O2 bench_primerot.c -o bench -lm
 *   clang -std=c99 -O3 -mcpu=native bench_primerot.c -o bench -lm
 *
 * Output: one CSV row per benchmark on stdout
 *   group,method,setting,ops_per_run,ns_median,ns_mean,ns_std,ns_min
 * (ns per op over REPS timed runs after WARM warm-up runs; std is the sample
 * standard deviation).  Optional argv[1] = integer offset that rotates the order
 * of kernels within each group.  run_bench.py runs this binary as several
 * processes (offset = process index) and aggregates across processes.
 *
 * Groups
 *   apply    : out[i] = R v[i] over AoS arrays (x,y,z adjacent), separate in/out.
 *              settings: "1M" (2^20 vectors) and "L1_2K" (2048 vectors x 512 calls;
 *              <= 96 KB working set for the 8-byte types, 48 KB for 4-byte ones).
 *   compose  : C[i] = A[i] o B[i], independent (throughput).
 *              "L1_256": 256 elements per array for EVERY method, repeated 4096x.
 *                        Largest working set = double 3x3: 3 * 256 * 72 B = 54 KB.
 *              "large_1M": 2^20 elements per array for every method, 1 pass.
 *                        Working sets: double 3x3 216 MB, double quat 96 MB,
 *                        int64 quat 96 MB, cube struct 18 MB, cube index 3 MB.
 *   latency  : x = x o R[i] for i = 0..n-1, each step depends on the previous
 *              (NCHAIN = 4080 factors, L1-resident, repeated 257x).
 *              int64 qmul: factors have norm <= 5 (components in -2..2); every 24
 *              steps x is replaced by ((x.a >> 63) | 1, 0, 0, 0), a unit that
 *              depends on x, so the chain is never broken and N <= 5^24 = 6e16.
 *              The reset costs ~2 integer ops per 24 steps and is included.
 *
 * All baseline kernels take restrict-qualified pointers and are written so the
 * compiler can vectorize them.  Every kernel is noinline; rotation parameters
 * are read from volatiles so nothing is constant-folded; outputs are folded into
 * a checksum stored to a volatile sink after every run.
 */
#define _POSIX_C_SOURCE 199309L
#include "alt_reps.h"   /* includes primerot.h */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NOINLINE __attribute__((noinline))
#define NVEC     (1u << 20)
#define NSMALL   2048u
#define NC_L1    256u
#define NC_BIG   (1u << 20)
#define NCHAIN   4080u          /* multiple of 24 */
#define CHAINREP 257u
#define REPS     15
#define WARM     3

static volatile double  sink_d;
static volatile int64_t sink_i;

static double now_ns(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}
static int cmpd(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y);
}
static uint64_t rng = 88172645463325252ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static double rndu(void) { return (double)(rnd() >> 11) / 9007199254740992.0; }
static void *xmalloc(size_t n) { void *p = malloc(n); if (!p) { fprintf(stderr, "oom\n"); exit(1); } return p; }

static void rand_unit_quat(double q[4]) {
    double n;
    do {
        int j; n = 0;
        for (j = 0; j < 4; j++) { q[j] = 2 * rndu() - 1; n += q[j] * q[j]; }
    } while (n > 1 || n < 1e-6);
    n = sqrt(n); q[0] /= n; q[1] /= n; q[2] /= n; q[3] /= n;
}
static void quat_to_mat(const double q[4], double M[9]) {
    double w = q[0], a = q[1], b = q[2], c = q[3];
    M[0] = 1 - 2*(b*b + c*c); M[1] = 2*(a*b - w*c);     M[2] = 2*(a*c + w*b);
    M[3] = 2*(a*b + w*c);     M[4] = 1 - 2*(a*a + c*c); M[5] = 2*(b*c - w*a);
    M[6] = 2*(a*c - w*b);     M[7] = 2*(b*c + w*a);     M[8] = 1 - 2*(a*a + b*b);
}
static pr_quat rand_small_iquat(int64_t lim, int64_t maxnorm) {
    pr_quat q; int64_t n;
    do {
        q = pr_quat_make((int64_t)(rnd() % (uint64_t)(2*lim+1)) - lim, (int64_t)(rnd() % (uint64_t)(2*lim+1)) - lim,
                         (int64_t)(rnd() % (uint64_t)(2*lim+1)) - lim, (int64_t)(rnd() % (uint64_t)(2*lim+1)) - lim);
        n = pr_quat_norm(q);
    } while (n == 0 || n > maxnorm);
    return q;
}

/* ================================================================ apply kernels */
NOINLINE static void k_mat_f(const float *restrict M, const float *restrict in, float *restrict out, size_t n) {
    float m0 = M[0], m1 = M[1], m2 = M[2], m3 = M[3], m4 = M[4], m5 = M[5], m6 = M[6], m7 = M[7], m8 = M[8];
    size_t i;
    for (i = 0; i < n; i++) {
        float x = in[3*i], y = in[3*i+1], z = in[3*i+2];
        out[3*i]   = m0*x + m1*y + m2*z;
        out[3*i+1] = m3*x + m4*y + m5*z;
        out[3*i+2] = m6*x + m7*y + m8*z;
    }
}
NOINLINE static void k_mat_d(const double *restrict M, const double *restrict in, double *restrict out, size_t n) {
    double m0 = M[0], m1 = M[1], m2 = M[2], m3 = M[3], m4 = M[4], m5 = M[5], m6 = M[6], m7 = M[7], m8 = M[8];
    size_t i;
    for (i = 0; i < n; i++) {
        double x = in[3*i], y = in[3*i+1], z = in[3*i+2];
        out[3*i]   = m0*x + m1*y + m2*z;
        out[3*i+1] = m3*x + m4*y + m5*z;
        out[3*i+2] = m6*x + m7*y + m8*z;
    }
}
/* literal sandwich (q * (0,v)) * conj(q) */
NOINLINE static void k_qsandwich_d(const double *restrict q, const double *restrict in, double *restrict out, size_t n) {
    double w = q[0], a = q[1], b = q[2], c = q[3];
    size_t i;
    for (i = 0; i < n; i++) {
        double x = in[3*i], y = in[3*i+1], z = in[3*i+2];
        double tw = -a*x - b*y - c*z;
        double tx =  w*x + b*z - c*y;
        double ty =  w*y - a*z + c*x;
        double tz =  w*z + a*y - b*x;
        out[3*i]   = -tw*a + tx*w - ty*c + tz*b;
        out[3*i+1] = -tw*b + tx*c + ty*w - tz*a;
        out[3*i+2] = -tw*c - tx*b + ty*a + tz*w;
    }
}
/* optimized: t = 2 (u x v); v' = v + w t + u x t */
NOINLINE static void k_qrot_fast_d(const double *restrict q, const double *restrict in, double *restrict out, size_t n) {
    double w = q[0], a = q[1], b = q[2], c = q[3];
    size_t i;
    for (i = 0; i < n; i++) {
        double x = in[3*i], y = in[3*i+1], z = in[3*i+2];
        double tx = 2.0*(b*z - c*y), ty = 2.0*(c*x - a*z), tz = 2.0*(a*y - b*x);
        out[3*i]   = x + w*tx + (b*tz - c*ty);
        out[3*i+1] = y + w*ty + (c*tx - a*tz);
        out[3*i+2] = z + w*tz + (a*ty - b*tx);
    }
}
NOINLINE static void k_q2mat_d(const double *restrict q, const double *restrict in, double *restrict out, size_t n) {
    double M[9]; quat_to_mat(q, M); k_mat_d(M, in, out, n);
}
NOINLINE static void k_cube_f(pr_cube r, const float *restrict in, float *restrict out, size_t n) {
    size_t i; for (i = 0; i < n; i++) pr_cube_apply_f(r, in + 3*i, out + 3*i);
}
NOINLINE static void k_cube_d(pr_cube r, const double *restrict in, double *restrict out, size_t n) {
    size_t i; for (i = 0; i < n; i++) pr_cube_apply_d(r, in + 3*i, out + 3*i);
}
NOINLINE static void k_cube_i32(pr_cube r, const int32_t *restrict in, int32_t *restrict out, size_t n) {
    size_t i; for (i = 0; i < n; i++) pr_cube_apply_i32(r, in + 3*i, out + 3*i);
}
NOINLINE static void k_cubeA_f(pr_cube r, const float *restrict in, float *restrict out, size_t n)       { pr_cube_apply_array_f(r, in, out, n); }
NOINLINE static void k_cubeA_d(pr_cube r, const double *restrict in, double *restrict out, size_t n)     { pr_cube_apply_array_d(r, in, out, n); }
NOINLINE static void k_cubeA_i32(pr_cube r, const int32_t *restrict in, int32_t *restrict out, size_t n) { pr_cube_apply_array_i32(r, in, out, n); }
NOINLINE static void k_imat_i64(const pr_imat *R, const int64_t *restrict in, int64_t *restrict out, size_t n) {
    pr_imat L = *R; size_t i; for (i = 0; i < n; i++) pr_imat_apply(&L, in + 3*i, out + 3*i);
}
NOINLINE static void k_imat_to_d(const pr_imat *R, const int64_t *restrict in, double *restrict out, size_t n) {
    pr_imat L = *R; size_t i; for (i = 0; i < n; i++) pr_imat_apply_to_double(&L, in + 3*i, out + 3*i);
}
NOINLINE static int k_imat_checked(const pr_imat *R, const int64_t *restrict in, int64_t *restrict out, size_t n) {
    pr_imat L = *R; size_t i; int ok = 1;
    for (i = 0; i < n; i++) ok &= pr_imat_apply_checked(&L, in + 3*i, out + 3*i);
    return ok;
}

/* g) rational matrix (alt_reps.h): numerators m v, denominator unchanged.  Same arithmetic as f). */
NOINLINE static void k_ratmat_i64(const ar_ratmat *A, const int64_t *restrict in, int64_t *restrict out, size_t n) {
    ar_ratmat L = *A; size_t i; for (i = 0; i < n; i++) ar_ratmat_apply(&L, in + 3*i, out + 3*i);
}
/* h) Q1.30 fixed-point matrix on int32 vectors, rounded result (reproducible, not exact) */
NOINLINE static void k_fxmat_i32(const int32_t *restrict M, const int32_t *restrict in, int32_t *restrict out, size_t n) {
    int32_t L[9]; size_t i; memcpy(L, M, sizeof L);
    for (i = 0; i < n; i++) ar_fxmat_apply(L, in + 3*i, out + 3*i);
}

/* ================================================================ compose kernels (throughput) */
NOINLINE static void c_mat_d(const double *restrict A, const double *restrict B, double *restrict C, size_t n) {
    size_t t;
    for (t = 0; t < n; t++) {
        const double *a = A + 9*t, *b = B + 9*t; double *c = C + 9*t;
        c[0] = a[0]*b[0] + a[1]*b[3] + a[2]*b[6]; c[1] = a[0]*b[1] + a[1]*b[4] + a[2]*b[7]; c[2] = a[0]*b[2] + a[1]*b[5] + a[2]*b[8];
        c[3] = a[3]*b[0] + a[4]*b[3] + a[5]*b[6]; c[4] = a[3]*b[1] + a[4]*b[4] + a[5]*b[7]; c[5] = a[3]*b[2] + a[4]*b[5] + a[5]*b[8];
        c[6] = a[6]*b[0] + a[7]*b[3] + a[8]*b[6]; c[7] = a[6]*b[1] + a[7]*b[4] + a[8]*b[7]; c[8] = a[6]*b[2] + a[7]*b[5] + a[8]*b[8];
    }
}
NOINLINE static void c_quat_d(const double *restrict A, const double *restrict B, double *restrict C, size_t n) {
    size_t t;
    for (t = 0; t < n; t++) {
        const double *p = A + 4*t, *q = B + 4*t; double *r = C + 4*t;
        r[0] = p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3];
        r[1] = p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2];
        r[2] = p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1];
        r[3] = p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0];
    }
}
NOINLINE static void c_cube(const pr_cube *restrict A, const pr_cube *restrict B, pr_cube *restrict C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = pr_cube_compose(A[t], B[t]);
}
NOINLINE static void c_cube_idx(const uint8_t *restrict A, const uint8_t *restrict B, uint8_t *restrict C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = (uint8_t)pr_cube_index_compose(A[t], B[t]);
}
NOINLINE static void c_qmul(const pr_quat *restrict A, const pr_quat *restrict B, pr_quat *restrict C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = pr_quat_mul(A[t], B[t]);
}
NOINLINE static int c_qmul_ck(const pr_quat *restrict A, const pr_quat *restrict B, pr_quat *restrict C, size_t n) {
    size_t t; int ok = 1; for (t = 0; t < n; t++) ok &= pr_quat_mul_checked(A[t], B[t], &C[t]);
    return ok;
}

NOINLINE static void c_rat(const ar_ratmat *restrict A, const ar_ratmat *restrict B, ar_ratmat *restrict C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = ar_ratmat_mul(&A[t], &B[t]);
}
NOINLINE static int c_rat_ck(const ar_ratmat *restrict A, const ar_ratmat *restrict B, ar_ratmat *restrict C, size_t n) {
    size_t t; int ok = 1; for (t = 0; t < n; t++) ok &= ar_ratmat_mul_checked(&A[t], &B[t], &C[t]);
    return ok;
}
NOINLINE static void c_rat_red(const ar_ratmat *restrict A, const ar_ratmat *restrict B, ar_ratmat *restrict C, size_t n) {
    size_t t; for (t = 0; t < n; t++) { C[t] = ar_ratmat_mul(&A[t], &B[t]); ar_ratmat_reduce(&C[t]); }
}
NOINLINE static void c_fxq(const ar_fxq *restrict A, const ar_fxq *restrict B, ar_fxq *restrict C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = ar_fxq_mul(A[t], B[t]);
}

/* ================================================================ latency kernels (dependent chain) */
NOINLINE static void l_mat_d(const double *restrict R, size_t n, double *restrict x) {
    double x0 = x[0], x1 = x[1], x2 = x[2], x3 = x[3], x4 = x[4], x5 = x[5], x6 = x[6], x7 = x[7], x8 = x[8];
    size_t t;
    for (t = 0; t < n; t++) {
        const double *b = R + 9*t;
        double y0 = x0*b[0] + x1*b[3] + x2*b[6], y1 = x0*b[1] + x1*b[4] + x2*b[7], y2 = x0*b[2] + x1*b[5] + x2*b[8];
        double y3 = x3*b[0] + x4*b[3] + x5*b[6], y4 = x3*b[1] + x4*b[4] + x5*b[7], y5 = x3*b[2] + x4*b[5] + x5*b[8];
        double y6 = x6*b[0] + x7*b[3] + x8*b[6], y7 = x6*b[1] + x7*b[4] + x8*b[7], y8 = x6*b[2] + x7*b[5] + x8*b[8];
        x0 = y0; x1 = y1; x2 = y2; x3 = y3; x4 = y4; x5 = y5; x6 = y6; x7 = y7; x8 = y8;
    }
    x[0] = x0; x[1] = x1; x[2] = x2; x[3] = x3; x[4] = x4; x[5] = x5; x[6] = x6; x[7] = x7; x[8] = x8;
}
NOINLINE static void l_quat_d(const double *restrict R, size_t n, double *restrict x) {
    double w = x[0], a = x[1], b = x[2], c = x[3]; size_t t;
    for (t = 0; t < n; t++) {
        const double *q = R + 4*t;
        double nw = w*q[0] - a*q[1] - b*q[2] - c*q[3];
        double na = w*q[1] + a*q[0] + b*q[3] - c*q[2];
        double nb = w*q[2] - a*q[3] + b*q[0] + c*q[1];
        double nc = w*q[3] + a*q[2] - b*q[1] + c*q[0];
        w = nw; a = na; b = nb; c = nc;
    }
    x[0] = w; x[1] = a; x[2] = b; x[3] = c;
}
NOINLINE static pr_cube l_cube(const pr_cube *restrict R, size_t n, pr_cube x) {
    size_t t; for (t = 0; t < n; t++) x = pr_cube_compose(x, R[t]); return x;
}
NOINLINE static int l_cube_idx(const uint8_t *restrict R, size_t n, int x) {
    size_t t; for (t = 0; t < n; t++) x = pr_cube_index_compose(x, R[t]); return x;
}
NOINLINE static pr_quat l_qmul(const pr_quat *restrict R, size_t n, pr_quat x) {
    size_t t, j;
    for (t = 0; t < n; t += 24) {
        for (j = 0; j < 24; j++) x = pr_quat_mul(x, R[t + j]);
        x = pr_quat_make((x.a >> 63) | 1, 0, 0, 0);       /* dependent renormalization to a unit */
    }
    return x;
}
NOINLINE static pr_quat l_qmul_ck(const pr_quat *restrict R, size_t n, pr_quat x, int *ok) {
    size_t t, j; int o = 1;
    for (t = 0; t < n; t += 24) {
        for (j = 0; j < 24; j++) o &= pr_quat_mul_checked(x, R[t + j], &x);
        x = pr_quat_make((x.a >> 63) | 1, 0, 0, 0);
    }
    *ok = o; return x;
}

/* ratmat chains: factors of norm <= 5; every 24 steps x is replaced by s*I / s with
   s = (x.m[0] >> 63) | 1 (a dependent identity), as for int64 qmul. */
NOINLINE static ar_ratmat l_rat(const ar_ratmat *restrict R, size_t n, ar_ratmat x, int mode, int *ok) {
    size_t t, j; int o = 1;
    for (t = 0; t < n; t += 24) {
        for (j = 0; j < 24; j++) {
            if (mode == 0) x = ar_ratmat_mul(&x, &R[t + j]);
            else if (mode == 1) { ar_ratmat y; o &= ar_ratmat_mul_checked(&x, &R[t + j], &y); x = y; }
            else { x = ar_ratmat_mul(&x, &R[t + j]); ar_ratmat_reduce(&x); }
        }
        { int64_t sgn = (x.m[0] >> 63) | 1; int i; for (i = 0; i < 9; i++) x.m[i] = (i % 4 == 0) ? sgn : 0; x.den = sgn; }
    }
    *ok = o; return x;
}
NOINLINE static ar_fxq l_fxq(const ar_fxq *restrict R, size_t n, ar_fxq x) {
    size_t t; for (t = 0; t < n; t++) x = ar_fxq_mul(x, R[t]); return x;
}

/* clock calibration: a dependent chain of 64-bit multiplies (latency 3 cycles on
   Apple M-series and on current x86 cores), so effective GHz ~= 3 / (ns per step).
   Reported so that absolute timings from different runs/machines can be put on
   the same footing; it says nothing about the methods themselves. */
NOINLINE static uint64_t l_calib(uint64_t x, uint64_t m, size_t n) {
    size_t i;
    for (i = 0; i < n; i++) {
        x *= m;
#if defined(__GNUC__) || defined(__clang__)
        __asm__ volatile("" : "+r"(x));   /* empty barrier: forbids reassociating x*m*m*m -> x*m^3 */
#endif
    }
    return x;
}
static volatile uint64_t vCalibM = 0x9E3779B97F4A7C15ull;
static void run_calib(int k) { (void)k; sink_i = (int64_t)l_calib(1, vCalibM, (size_t)NCHAIN * CHAINREP); }

/* ================================================================ harness */
typedef void (*runfn)(int);
static void report(const char *group, const char *method, const char *setting, double ops, runfn fn, int k) {
    double t[REPS], mean = 0, var = 0; int r;
    for (r = 0; r < WARM; r++) fn(k);
    for (r = 0; r < REPS; r++) { double t0 = now_ns(); fn(k); t[r] = (now_ns() - t0) / ops; }
    for (r = 0; r < REPS; r++) mean += t[r];
    mean /= REPS;
    for (r = 0; r < REPS; r++) var += (t[r] - mean) * (t[r] - mean);
    var /= (REPS - 1);
    qsort(t, REPS, sizeof t[0], cmpd);
    printf("%s,%s,%s,%.0f,%.4f,%.4f,%.4f,%.4f\n", group, method, setting, ops, t[REPS / 2], mean, sqrt(var), t[0]);
    fflush(stdout);
}

/* ---- apply ---- */
static float  *Fi, *Fo; static double *Di, *Do; static int32_t *Ii, *Io; static int64_t *Li, *Lo;
static volatile float  vM_f[9];
static volatile double vM_d[9], vQ_d[4];
static volatile int    vCubeIdx;
static pr_imat gR; static ar_ratmat gA; static int32_t gFM[9];
static size_t g_len, g_reps;

enum { K_MAT_F, K_MAT_D, K_QSAND, K_QFAST, K_Q2MAT, K_CUBE_F, K_CUBE_D, K_CUBE_I, K_CUBEA_F, K_CUBEA_D, K_CUBEA_I,
       K_IMAT, K_IMAT_D, K_IMAT_CK, K_RAT, K_FX, NK };
static const char *knames[NK] = {
    "a_float_matrix", "a_double_matrix", "b_double_quat_sandwich_literal", "b_double_quat_rotate_fast",
    "c_double_quat_to_matrix_then_apply", "d_cube_generic_float", "d_cube_generic_double", "e_cube_generic_int32",
    "d_cube_array_float", "d_cube_array_double", "e_cube_array_int32",
    "f_intquat_int64", "f_intquat_int64_div_N_to_double", "f_intquat_int64_checked",
    "g_ratmat_int64", "h_fixedq130_matrix_int32",
};
static void run_apply(int k) {
    float Mf[9]; double Md[9], Qd[4]; pr_cube cube = pr_cube_from_index(vCubeIdx);
    size_t r, i;
    for (i = 0; i < 9; i++) { Mf[i] = vM_f[i]; Md[i] = vM_d[i]; }
    for (i = 0; i < 4; i++) Qd[i] = vQ_d[i];
    for (r = 0; r < g_reps; r++) {
        switch (k) {
        case K_MAT_F:   k_mat_f(Mf, Fi, Fo, g_len); break;
        case K_MAT_D:   k_mat_d(Md, Di, Do, g_len); break;
        case K_QSAND:   k_qsandwich_d(Qd, Di, Do, g_len); break;
        case K_QFAST:   k_qrot_fast_d(Qd, Di, Do, g_len); break;
        case K_Q2MAT:   k_q2mat_d(Qd, Di, Do, g_len); break;
        case K_CUBE_F:  k_cube_f(cube, Fi, Fo, g_len); break;
        case K_CUBE_D:  k_cube_d(cube, Di, Do, g_len); break;
        case K_CUBE_I:  k_cube_i32(cube, Ii, Io, g_len); break;
        case K_CUBEA_F: k_cubeA_f(cube, Fi, Fo, g_len); break;
        case K_CUBEA_D: k_cubeA_d(cube, Di, Do, g_len); break;
        case K_CUBEA_I: k_cubeA_i32(cube, Ii, Io, g_len); break;
        case K_IMAT:    k_imat_i64(&gR, Li, Lo, g_len); break;
        case K_IMAT_D:  k_imat_to_d(&gR, Li, Do, g_len); break;
        case K_IMAT_CK: sink_i = k_imat_checked(&gR, Li, Lo, g_len); break;
        case K_RAT:     k_ratmat_i64(&gA, Li, Lo, g_len); break;
        case K_FX:      k_fxmat_i32(gFM, Ii, Io, g_len); break;
        }
    }
    {
        size_t m = 3 * g_len; double s = 0; int64_t si = 0;
        switch (k) {
        case K_MAT_F: case K_CUBE_F: case K_CUBEA_F: for (i = 0; i < m; i += 97) s += Fo[i]; sink_d = s; break;
        case K_CUBE_I: case K_CUBEA_I: case K_FX: for (i = 0; i < m; i += 97) si += Io[i]; sink_i = si; break;
        case K_IMAT: case K_IMAT_CK: case K_RAT: for (i = 0; i < m; i += 97) si += Lo[i]; sink_i = si; break;
        default: for (i = 0; i < m; i += 97) s += Do[i]; sink_d = s; break;
        }
    }
}

/* ---- compose / latency ---- */
static size_t c_n, c_reps;
static double *cMA, *cMB, *cMC, *cQA, *cQB, *cQC;
static pr_cube *cCA, *cCB, *cCC;
static uint8_t *cXA, *cXB, *cXC;
static pr_quat *cIA, *cIB, *cIC;
static ar_ratmat *cRA, *cRB, *cRC;
static ar_fxq *cFA, *cFB, *cFC;
enum { C_MAT, C_QUAT, C_CUBE, C_CUBE_IDX, C_QMUL, C_QMUL_CK, C_RAT, C_RAT_CK, C_RAT_RED, C_FXQ, NC };
static const char *cnames[NC] = {
    "double_matrix", "double_quat", "cube_struct", "cube_index_table", "int64_qmul", "int64_qmul_checked",
    "ratmat", "ratmat_checked", "ratmat_gcd_reduced", "fixedq130_qmul",
};
static size_t celem[NC] = { 9 * sizeof(double), 4 * sizeof(double), sizeof(pr_cube), 1, sizeof(pr_quat), sizeof(pr_quat),
                            sizeof(ar_ratmat), sizeof(ar_ratmat), sizeof(ar_ratmat), sizeof(ar_fxq) };

static void comp_alloc(int k, size_t n) {
    size_t i;
    switch (k) {
    case C_MAT:
        cMA = xmalloc(9 * n * sizeof(double)); cMB = xmalloc(9 * n * sizeof(double)); cMC = xmalloc(9 * n * sizeof(double));
        for (i = 0; i < n; i++) { double q[4]; rand_unit_quat(q); quat_to_mat(q, cMA + 9*i); rand_unit_quat(q); quat_to_mat(q, cMB + 9*i); }
        memset(cMC, 0, 9 * n * sizeof(double)); break;
    case C_QUAT:
        cQA = xmalloc(4 * n * sizeof(double)); cQB = xmalloc(4 * n * sizeof(double)); cQC = xmalloc(4 * n * sizeof(double));
        for (i = 0; i < n; i++) { rand_unit_quat(cQA + 4*i); rand_unit_quat(cQB + 4*i); }
        memset(cQC, 0, 4 * n * sizeof(double)); break;
    case C_CUBE:
        cCA = xmalloc(n * sizeof(pr_cube)); cCB = xmalloc(n * sizeof(pr_cube)); cCC = xmalloc(n * sizeof(pr_cube));
        for (i = 0; i < n; i++) { cCA[i] = pr_cube_from_index((int)(rnd() % 24)); cCB[i] = pr_cube_from_index((int)(rnd() % 24)); }
        memset(cCC, 0, n * sizeof(pr_cube)); break;
    case C_CUBE_IDX:
        cXA = xmalloc(n); cXB = xmalloc(n); cXC = xmalloc(n);
        for (i = 0; i < n; i++) { cXA[i] = (uint8_t)(rnd() % 24); cXB[i] = (uint8_t)(rnd() % 24); }
        memset(cXC, 0, n); break;
    case C_RAT: case C_RAT_CK: case C_RAT_RED:
        cRA = xmalloc(n * sizeof(ar_ratmat)); cRB = xmalloc(n * sizeof(ar_ratmat)); cRC = xmalloc(n * sizeof(ar_ratmat));
        for (i = 0; i < n; i++) { cRA[i] = ar_ratmat_from_quat(rand_small_iquat(1000, INT64_C(4000000))); cRB[i] = ar_ratmat_from_quat(rand_small_iquat(1000, INT64_C(4000000))); }
        memset(cRC, 0, n * sizeof(ar_ratmat)); break;
    case C_FXQ:
        cFA = xmalloc(n * sizeof(ar_fxq)); cFB = xmalloc(n * sizeof(ar_fxq)); cFC = xmalloc(n * sizeof(ar_fxq));
        for (i = 0; i < n; i++) { double q[4]; rand_unit_quat(q); cFA[i] = ar_fxq_from_double(q); rand_unit_quat(q); cFB[i] = ar_fxq_from_double(q); }
        memset(cFC, 0, n * sizeof(ar_fxq)); break;
    default:
        cIA = xmalloc(n * sizeof(pr_quat)); cIB = xmalloc(n * sizeof(pr_quat)); cIC = xmalloc(n * sizeof(pr_quat));
        for (i = 0; i < n; i++) { cIA[i] = rand_small_iquat(1000, INT64_C(4000000)); cIB[i] = rand_small_iquat(1000, INT64_C(4000000)); }
        memset(cIC, 0, n * sizeof(pr_quat)); break;
    }
}
static void comp_free(int k) {
    switch (k) {
    case C_MAT: free(cMA); free(cMB); free(cMC); break;
    case C_QUAT: free(cQA); free(cQB); free(cQC); break;
    case C_CUBE: free(cCA); free(cCB); free(cCC); break;
    case C_CUBE_IDX: free(cXA); free(cXB); free(cXC); break;
    case C_RAT: case C_RAT_CK: case C_RAT_RED: free(cRA); free(cRB); free(cRC); break;
    case C_FXQ: free(cFA); free(cFB); free(cFC); break;
    default: free(cIA); free(cIB); free(cIC); break;
    }
}
static void run_comp(int k) {
    size_t r, i, step = c_n / 64 + 1; int64_t s = 0; double sd = 0;
    for (r = 0; r < c_reps; r++) {
        switch (k) {
        case C_MAT:      c_mat_d(cMA, cMB, cMC, c_n); break;
        case C_QUAT:     c_quat_d(cQA, cQB, cQC, c_n); break;
        case C_CUBE:     c_cube(cCA, cCB, cCC, c_n); break;
        case C_CUBE_IDX: c_cube_idx(cXA, cXB, cXC, c_n); break;
        case C_QMUL:     c_qmul(cIA, cIB, cIC, c_n); break;
        case C_QMUL_CK:  sink_i = c_qmul_ck(cIA, cIB, cIC, c_n); break;
        case C_RAT:      c_rat(cRA, cRB, cRC, c_n); break;
        case C_RAT_CK:   sink_i = c_rat_ck(cRA, cRB, cRC, c_n); break;
        case C_RAT_RED:  c_rat_red(cRA, cRB, cRC, c_n); break;
        case C_FXQ:      c_fxq(cFA, cFB, cFC, c_n); break;
        }
    }
    for (i = 0; i < c_n; i += step) {
        switch (k) {
        case C_MAT: sd += cMC[9*i]; break;
        case C_QUAT: sd += cQC[4*i]; break;
        case C_CUBE: s += cCC[i].perm[0] + cCC[i].sign[1]; break;
        case C_CUBE_IDX: s += cXC[i]; break;
        case C_RAT: case C_RAT_CK: case C_RAT_RED: s += cRC[i].m[0] + cRC[i].den; break;
        case C_FXQ: s += cFC[i].w + cFC[i].z; break;
        default: s += cIC[i].a + cIC[i].d; break;
        }
    }
    sink_d = sd; sink_i = s;
}

/* latency chain state */
static double *lM, *lQ; static pr_cube *lC; static uint8_t *lX; static pr_quat *lI; static ar_ratmat *lR; static ar_fxq *lF;
static void run_lat(int k) {
    size_t r;
    switch (k) {
    case C_MAT: { double x[9] = {1,0,0, 0,1,0, 0,0,1}; for (r = 0; r < CHAINREP; r++) l_mat_d(lM, NCHAIN, x); sink_d = x[0] + x[4]; break; }
    case C_QUAT: { double x[4] = {1,0,0,0}; for (r = 0; r < CHAINREP; r++) l_quat_d(lQ, NCHAIN, x); sink_d = x[0] + x[3]; break; }
    case C_CUBE: { pr_cube x = pr_cube_identity(); for (r = 0; r < CHAINREP; r++) x = l_cube(lC, NCHAIN, x); sink_i = x.perm[0] + x.sign[2]; break; }
    case C_CUBE_IDX: { int x = 0; for (r = 0; r < CHAINREP; r++) x = l_cube_idx(lX, NCHAIN, x); sink_i = x; break; }
    case C_QMUL: { pr_quat x = pr_quat_make(1,0,0,0); for (r = 0; r < CHAINREP; r++) x = l_qmul(lI, NCHAIN, x); sink_i = x.a; break; }
    case C_QMUL_CK: { pr_quat x = pr_quat_make(1,0,0,0); int ok = 1, o;
        for (r = 0; r < CHAINREP; r++) { x = l_qmul_ck(lI, NCHAIN, x, &o); ok &= o; }
        if (!ok) { fprintf(stderr, "latency chain overflowed\n"); exit(1); }
        sink_i = x.a; break; }
    case C_RAT: case C_RAT_CK: case C_RAT_RED: {
        ar_ratmat x = ar_ratmat_from_quat(pr_quat_make(1, 0, 0, 0)); int ok = 1, o, mode = k - C_RAT;
        for (r = 0; r < CHAINREP; r++) { x = l_rat(lR, NCHAIN, x, mode, &o); ok &= o; }
        if (!ok) { fprintf(stderr, "ratmat latency chain overflowed\n"); exit(1); }
        sink_i = x.m[0] + x.den; break; }
    case C_FXQ: { ar_fxq x; x.w = 1 << 30; x.x = x.y = x.z = 0;
        for (r = 0; r < CHAINREP; r++) x = l_fxq(lF, NCHAIN, x);
        sink_i = x.w; break; }
    }
}

static int sanity(void) {
    double maxdiff = 0, maxrel_int = 0; int bad = 0; size_t i;
    double *ref = xmalloc(3 * NVEC * sizeof *ref);
    int ks[3] = {K_QSAND, K_QFAST, K_Q2MAT}, j, pass, M[3][3];
    g_len = NVEC; g_reps = 1;
    run_apply(K_MAT_D); memcpy(ref, Do, 3 * NVEC * sizeof *ref);
    for (j = 0; j < 3; j++) { run_apply(ks[j]); for (i = 0; i < 3 * NVEC; i++) { double d = fabs(Do[i] - ref[i]); if (d > maxdiff) maxdiff = d; } }
    run_apply(K_MAT_F); for (i = 0; i < 3 * NVEC; i++) if (fabs(Fo[i] - ref[i]) / 1e6 > 1e-5) bad++;
    run_apply(K_IMAT_D); for (i = 0; i < 3 * NVEC; i++) { double d = fabs(Do[i] - ref[i]) / 1e6; if (d > maxrel_int) maxrel_int = d; }
    run_apply(K_IMAT); for (i = 0; i < 3 * NVEC; i++) if (Do[i] != (double)Lo[i] / (double)gR.N) bad++;
    if (!k_imat_checked(&gR, Li, Lo, NVEC)) bad++;
    pr_cube_to_matrix(pr_cube_from_index(vCubeIdx), M);
    for (pass = 0; pass < 2; pass++) {
        run_apply(pass ? K_CUBEA_I : K_CUBE_I); run_apply(pass ? K_CUBEA_F : K_CUBE_F);
        for (i = 0; i < NVEC; i++) { int r_;
            for (r_ = 0; r_ < 3; r_++) {
                int64_t e = (int64_t)M[r_][0]*Ii[3*i] + (int64_t)M[r_][1]*Ii[3*i+1] + (int64_t)M[r_][2]*Ii[3*i+2];
                if (Io[3*i+r_] != e || Fo[3*i+r_] != (float)e) bad++;
            } }
    }
    /* g) ratmat apply == f) int-quat apply exactly; h) Q1.30 apply within 2 units of the
       exact double rotation (Q1.30 quantization ~1e-9 relative * |v| <= 1e6, plus rounding) */
    run_apply(K_IMAT); memcpy(ref, Do, 0);
    {
        int64_t *L2 = xmalloc(3 * NVEC * sizeof *L2); double maxfx = 0;
        memcpy(L2, Lo, 3 * NVEC * sizeof *L2);
        run_apply(K_RAT); for (i = 0; i < 3 * NVEC; i++) if (Lo[i] != L2[i]) bad++;
        free(L2);
        run_apply(K_MAT_D); memcpy(ref, Do, 3 * NVEC * sizeof *ref);
        run_apply(K_FX); for (i = 0; i < 3 * NVEC; i++) { double d = fabs((double)Io[i] - ref[i]); if (d > maxfx) maxfx = d; }
        if (maxfx > 2.0) bad++;
        fprintf(stderr, "sanity: Q1.30 apply max abs deviation from double rotation %.3f (|v| <= 1e6)\n", maxfx);
    }
    free(ref);
    fprintf(stderr, "sanity: double methods agree to %.2e abs (|v|<=1e6); int-quat K=1000 vs exact max rel err %.2e; mismatches %d\n",
            maxdiff, maxrel_int, bad);
    return bad == 0 && maxdiff < 1e-6;
}

int main(int argc, char **argv) {
    size_t i; int k, kk, off = argc > 1 ? atoi(argv[1]) : 0;
    Fi = xmalloc(3 * NVEC * sizeof *Fi); Fo = xmalloc(3 * NVEC * sizeof *Fo);
    Di = xmalloc(3 * NVEC * sizeof *Di); Do = xmalloc(3 * NVEC * sizeof *Do);
    Ii = xmalloc(3 * NVEC * sizeof *Ii); Io = xmalloc(3 * NVEC * sizeof *Io);
    Li = xmalloc(3 * NVEC * sizeof *Li); Lo = xmalloc(3 * NVEC * sizeof *Lo);
    for (i = 0; i < 3 * NVEC; i++) {
        int32_t v = (int32_t)(rnd() % 2000001) - 1000000;
        Ii[i] = v; Li[i] = v; Fi[i] = (float)v; Di[i] = (double)v;
    }
    {   /* generic rotation: axis (1,2,3), 0.7 rad; integer version at K = 1000 */
        double ax = 1, ay = 2, az = 3, th = 0.7, n = sqrt(ax*ax + ay*ay + az*az);
        double s = sin(th / 2) / n, q[4], M[9]; pr_quat iq;
        q[0] = cos(th / 2); q[1] = s*ax; q[2] = s*ay; q[3] = s*az; quat_to_mat(q, M);
        for (i = 0; i < 9; i++) { vM_d[i] = M[i]; vM_f[i] = (float)M[i]; }
        for (i = 0; i < 4; i++) vQ_d[i] = q[i];
        if (!pr_quat_from_axis_angle(ax, ay, az, th, 1000.0, &iq) || !pr_quat_matrix_checked(iq, &gR)) return 1;
        gA = ar_ratmat_from_quat(iq);
        { ar_fxq F = ar_fxq_from_double(q); ar_fxq_to_mat(F, gFM); }
    }
    vCubeIdx = 13;
    if (!sanity()) { fprintf(stderr, "SANITY FAILED\n"); return 1; }

    printf("group,method,setting,ops_per_run,ns_median,ns_mean,ns_std,ns_min\n");
    g_len = NVEC; g_reps = 1;
    /* kernel order within each group is rotated by `off` (argv[1]) so that no kernel
       always runs first/last; run_bench.py passes the process index */
    for (kk = 0; kk < NK; kk++) { k = (kk + off) % NK; report("apply", knames[k], "1M", (double)NVEC, run_apply, k); }
    g_len = NSMALL; g_reps = NVEC / NSMALL;
    for (kk = 0; kk < NK; kk++) { k = (kk + off) % NK; report("apply", knames[k], "L1_2K", (double)NVEC, run_apply, k); }
    free(Fi); free(Fo); free(Di); free(Do); free(Ii); free(Io); free(Li); free(Lo);

    for (kk = 0; kk < NC; kk++) {
        k = (kk + off) % NC; c_n = NC_L1; c_reps = NVEC / NC_L1; comp_alloc(k, c_n);
        report("compose", cnames[k], "L1_256", (double)(c_n * c_reps), run_comp, k); comp_free(k);
    }
    for (kk = 0; kk < NC; kk++) {
        k = (kk + off) % NC; c_n = NC_BIG; c_reps = 1; comp_alloc(k, c_n);
        report("compose", cnames[k], "large_1M", (double)(c_n * c_reps), run_comp, k); comp_free(k);
    }
    fprintf(stderr, "compose working sets (3 arrays): L1_256 max %zu B (double matrix); large_1M: ", 3 * NC_L1 * celem[C_MAT]);
    for (k = 0; k < NC; k++) fprintf(stderr, "%s %.1f MB%s", cnames[k], 3.0 * NC_BIG * celem[k] / 1048576.0, k + 1 < NC ? ", " : "\n");

    lM = xmalloc(9 * NCHAIN * sizeof *lM); lQ = xmalloc(4 * NCHAIN * sizeof *lQ);
    lC = xmalloc(NCHAIN * sizeof *lC); lX = xmalloc(NCHAIN); lI = xmalloc(NCHAIN * sizeof *lI);
    lR = xmalloc(NCHAIN * sizeof *lR); lF = xmalloc(NCHAIN * sizeof *lF);
    for (i = 0; i < NCHAIN; i++) {
        double q[4]; rand_unit_quat(q); memcpy(lQ + 4*i, q, sizeof q); quat_to_mat(q, lM + 9*i);
        lX[i] = (uint8_t)(rnd() % 24); lC[i] = pr_cube_from_index(lX[i]);
        lI[i] = rand_small_iquat(2, 5);
        lR[i] = ar_ratmat_from_quat(lI[i]);
        lF[i] = ar_fxq_from_double(q);
    }
    report("latency", "calib_int64_mul_chain", "chain_4080", (double)(NCHAIN * CHAINREP), run_calib, 0);
    for (kk = 0; kk < NC; kk++) { k = (kk + off) % NC; report("latency", cnames[k], "chain_4080", (double)(NCHAIN * CHAINREP), run_lat, k); }
    report("latency", "calib_int64_mul_chain", "chain_4080_end", (double)(NCHAIN * CHAINREP), run_calib, 0);
    return 0;
}
