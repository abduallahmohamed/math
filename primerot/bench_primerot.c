/* Microbenchmarks for primerot.h vs standard float rotation methods.
 *
 *   clang -std=c99 -O2 bench_primerot.c -o bench -lm
 *   clang -std=c99 -O3 -mcpu=native bench_primerot.c -o bench -lm
 *
 * Per-vector kernels: arrays of NVEC = 1M vectors, AoS layout (x,y,z contiguous),
 * input and output in separate arrays.  Reported as ns per vector.
 * Also run on a small L1-resident array (NSMALL vectors, repeated to 1M) to
 * separate compute cost from memory bandwidth.
 * Composition kernels: out[i] = A[i] * B[i] on 4096-element arrays repeated
 * 256 times (1M compositions per run), ns per composition.
 *
 * Every kernel is noinline and its rotation parameter is read from a volatile,
 * so nothing is constant-folded.  Outputs are written to memory and folded into
 * a checksum stored to a volatile sink after every run.  3 warm-up runs, then the
 * median of 15 timed runs.
 */
#define _POSIX_C_SOURCE 199309L
#include "primerot.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NOINLINE __attribute__((noinline))
#define NVEC   (1u << 20)
#define NSMALL 2048u
#define NCOMP  4096u
#define REPS   15
#define WARM   3

static volatile double sink_d;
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

/* ------------------------------------------------------------ per-vector kernels */
NOINLINE static void k_mat_f(const float M[9], const float *in, float *out, size_t n) {
    float m0 = M[0], m1 = M[1], m2 = M[2], m3 = M[3], m4 = M[4], m5 = M[5], m6 = M[6], m7 = M[7], m8 = M[8];
    size_t i;
    for (i = 0; i < n; i++) {
        float x = in[3*i], y = in[3*i+1], z = in[3*i+2];
        out[3*i]   = m0*x + m1*y + m2*z;
        out[3*i+1] = m3*x + m4*y + m5*z;
        out[3*i+2] = m6*x + m7*y + m8*z;
    }
}
NOINLINE static void k_mat_d(const double M[9], const double *in, double *out, size_t n) {
    double m0 = M[0], m1 = M[1], m2 = M[2], m3 = M[3], m4 = M[4], m5 = M[5], m6 = M[6], m7 = M[7], m8 = M[8];
    size_t i;
    for (i = 0; i < n; i++) {
        double x = in[3*i], y = in[3*i+1], z = in[3*i+2];
        out[3*i]   = m0*x + m1*y + m2*z;
        out[3*i+1] = m3*x + m4*y + m5*z;
        out[3*i+2] = m6*x + m7*y + m8*z;
    }
}
/* b1) literal sandwich: (q * (0,v)) * conj(q), two Hamilton products */
NOINLINE static void k_qsandwich_d(const double q[4], const double *in, double *out, size_t n) {
    double w = q[0], a = q[1], b = q[2], c = q[3];
    size_t i;
    for (i = 0; i < n; i++) {
        double x = in[3*i], y = in[3*i+1], z = in[3*i+2];
        /* t = q * (0, x, y, z) */
        double tw = -a*x - b*y - c*z;
        double tx =  w*x + b*z - c*y;
        double ty =  w*y - a*z + c*x;
        double tz =  w*z + a*y - b*x;
        /* t * (w, -a, -b, -c), vector part */
        out[3*i]   = -tw*a + tx*w - ty*c + tz*b;
        out[3*i+1] = -tw*b + tx*c + ty*w - tz*a;
        out[3*i+2] = -tw*c - tx*b + ty*a + tz*w;
    }
}
/* b2) optimized sandwich: t = 2 (u x v); v' = v + w t + u x t */
NOINLINE static void k_qrot_fast_d(const double q[4], const double *in, double *out, size_t n) {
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
/* c) quaternion -> matrix once, then matrix apply (conversion is inside the timing) */
NOINLINE static void k_q2mat_d(const double q[4], const double *in, double *out, size_t n) {
    double w = q[0], a = q[1], b = q[2], c = q[3], M[9];
    M[0] = 1 - 2*(b*b + c*c); M[1] = 2*(a*b - w*c);     M[2] = 2*(a*c + w*b);
    M[3] = 2*(a*b + w*c);     M[4] = 1 - 2*(a*a + c*c); M[5] = 2*(b*c - w*a);
    M[6] = 2*(a*c - w*b);     M[7] = 2*(b*c + w*a);     M[8] = 1 - 2*(a*a + b*b);
    k_mat_d(M, in, out, n);
}
/* d) cube layer on float / double;  e) on int32 */
NOINLINE static void k_cube_f(pr_cube r, const float *in, float *out, size_t n) {
    size_t i; for (i = 0; i < n; i++) pr_cube_apply_f(r, in + 3*i, out + 3*i);
}
NOINLINE static void k_cube_d(pr_cube r, const double *in, double *out, size_t n) {
    size_t i; for (i = 0; i < n; i++) pr_cube_apply_d(r, in + 3*i, out + 3*i);
}
NOINLINE static void k_cube_i32(pr_cube r, const int32_t *in, int32_t *out, size_t n) {
    size_t i; for (i = 0; i < n; i++) pr_cube_apply_i32(r, in + 3*i, out + 3*i);
}
/* d', e') cube layer, array apply (dispatch once to a specialized loop) */
NOINLINE static void k_cubeA_f(pr_cube r, const float *in, float *out, size_t n)     { pr_cube_apply_array_f(r, in, out, n); }
NOINLINE static void k_cubeA_d(pr_cube r, const double *in, double *out, size_t n)   { pr_cube_apply_array_d(r, in, out, n); }
NOINLINE static void k_cubeA_i32(pr_cube r, const int32_t *in, int32_t *out, size_t n) { pr_cube_apply_array_i32(r, in, out, n); }
/* f) integer-quaternion matrix on int64 (exact numerators) */
NOINLINE static void k_imat_i64(const pr_imat *R, const int64_t *in, int64_t *out, size_t n) {
    pr_imat L = *R; size_t i;
    for (i = 0; i < n; i++) pr_imat_apply(&L, in + 3*i, out + 3*i);
}
/* f2) same, then divide by N to get a double output */
NOINLINE static void k_imat_to_d(const pr_imat *R, const int64_t *in, double *out, size_t n) {
    pr_imat L = *R; size_t i;
    for (i = 0; i < n; i++) pr_imat_apply_to_double(&L, in + 3*i, out + 3*i);
}
/* f3) checked variant (overflow detection on every multiply/add) */
NOINLINE static int k_imat_checked(const pr_imat *R, const int64_t *in, int64_t *out, size_t n) {
    pr_imat L = *R; size_t i; int ok = 1;
    for (i = 0; i < n; i++) ok &= pr_imat_apply_checked(&L, in + 3*i, out + 3*i);
    return ok;
}

/* ------------------------------------------------------------ composition kernels */
NOINLINE static void c_mat_d(const double *A, const double *B, double *C, size_t n) {
    size_t t;   /* fully unrolled: 27 mul + 18 add */
    for (t = 0; t < n; t++) {
        const double *a = A + 9*t, *b = B + 9*t; double *c = C + 9*t;
        double b0 = b[0], b1 = b[1], b2 = b[2], b3 = b[3], b4 = b[4], b5 = b[5], b6 = b[6], b7 = b[7], b8 = b[8];
        c[0] = a[0]*b0 + a[1]*b3 + a[2]*b6; c[1] = a[0]*b1 + a[1]*b4 + a[2]*b7; c[2] = a[0]*b2 + a[1]*b5 + a[2]*b8;
        c[3] = a[3]*b0 + a[4]*b3 + a[5]*b6; c[4] = a[3]*b1 + a[4]*b4 + a[5]*b7; c[5] = a[3]*b2 + a[4]*b5 + a[5]*b8;
        c[6] = a[6]*b0 + a[7]*b3 + a[8]*b6; c[7] = a[6]*b1 + a[7]*b4 + a[8]*b7; c[8] = a[6]*b2 + a[7]*b5 + a[8]*b8;
    }
}
NOINLINE static void c_quat_d(const double *A, const double *B, double *C, size_t n) {
    size_t t;
    for (t = 0; t < n; t++) {
        const double *p = A + 4*t, *q = B + 4*t; double *r = C + 4*t;
        r[0] = p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3];
        r[1] = p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2];
        r[2] = p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1];
        r[3] = p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0];
    }
}
NOINLINE static void c_cube(const pr_cube *A, const pr_cube *B, pr_cube *C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = pr_cube_compose(A[t], B[t]);
}
NOINLINE static void c_cube_idx(const uint8_t *A, const uint8_t *B, uint8_t *C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = (uint8_t)pr_cube_index_compose(A[t], B[t]);
}
NOINLINE static void c_qmul_i64(const pr_quat *A, const pr_quat *B, pr_quat *C, size_t n) {
    size_t t; for (t = 0; t < n; t++) C[t] = pr_quat_mul(A[t], B[t]);
}
NOINLINE static int c_qmul_i64_checked(const pr_quat *A, const pr_quat *B, pr_quat *C, size_t n) {
    size_t t; int ok = 1; for (t = 0; t < n; t++) ok &= pr_quat_mul_checked(A[t], B[t], &C[t]);
    return ok;
}

/* ------------------------------------------------------------ harness */
static double sum_f(const float *x, size_t n)   { double s = 0; size_t i; for (i = 0; i < n; i += 97) s += x[i]; return s; }
static double sum_d(const double *x, size_t n)  { double s = 0; size_t i; for (i = 0; i < n; i += 97) s += x[i]; return s; }
static int64_t sum_i32(const int32_t *x, size_t n) { int64_t s = 0; size_t i; for (i = 0; i < n; i += 97) s += x[i]; return s; }
static int64_t sum_i64(const int64_t *x, size_t n) { int64_t s = 0; size_t i; for (i = 0; i < n; i += 97) s += x[i]; return s; }

/* Globals so kernels see runtime values. */
static float  *Fi, *Fo; static double *Di, *Do; static int32_t *Ii, *Io; static int64_t *Li, *Lo;
static volatile float  vM_f[9];
static volatile double vM_d[9], vQ_d[4];
static volatile int    vCubeIdx;
static pr_imat gR;
static size_t g_len, g_reps;        /* vectors per call, calls per run */

enum { K_MAT_F, K_MAT_D, K_QSAND, K_QFAST, K_Q2MAT, K_CUBE_F, K_CUBE_D, K_CUBE_I, K_CUBEA_F, K_CUBEA_D, K_CUBEA_I, K_IMAT, K_IMAT_D, K_IMAT_CK, NK };
static const char *knames[NK] = {
    "a) float  3x3 matrix * vec",
    "a) double 3x3 matrix * vec",
    "b) double quat sandwich q v q* (literal)",
    "b) double quat rotate (optimized 2-cross form)",
    "c) double quat -> matrix once, then apply",
    "d) cube layer, float vectors",
    "d) cube layer, double vectors",
    "e) cube layer, int32 vectors",
    "d) cube array-apply (specialized), float",
    "d) cube array-apply (specialized), double",
    "e) cube array-apply (specialized), int32",
    "f) int-quat matrix, int64 vectors (exact)",
    "f) int-quat matrix + divide by N -> double",
    "f) int-quat matrix, int64, checked",
};

static void run_kernel(int k) {
    float Mf[9]; double Md[9], Qd[4]; pr_cube cube = pr_cube_from_index(vCubeIdx);
    size_t r, i;
    for (i = 0; i < 9; i++) { Mf[i] = vM_f[i]; Md[i] = vM_d[i]; }
    for (i = 0; i < 4; i++) Qd[i] = vQ_d[i];
    for (r = 0; r < g_reps; r++) {
        switch (k) {
        case K_MAT_F:  k_mat_f(Mf, Fi, Fo, g_len); break;
        case K_MAT_D:  k_mat_d(Md, Di, Do, g_len); break;
        case K_QSAND:  k_qsandwich_d(Qd, Di, Do, g_len); break;
        case K_QFAST:  k_qrot_fast_d(Qd, Di, Do, g_len); break;
        case K_Q2MAT:  k_q2mat_d(Qd, Di, Do, g_len); break;
        case K_CUBE_F: k_cube_f(cube, Fi, Fo, g_len); break;
        case K_CUBE_D: k_cube_d(cube, Di, Do, g_len); break;
        case K_CUBE_I: k_cube_i32(cube, Ii, Io, g_len); break;
        case K_CUBEA_F: k_cubeA_f(cube, Fi, Fo, g_len); break;
        case K_CUBEA_D: k_cubeA_d(cube, Di, Do, g_len); break;
        case K_CUBEA_I: k_cubeA_i32(cube, Ii, Io, g_len); break;
        case K_IMAT:   k_imat_i64(&gR, Li, Lo, g_len); break;
        case K_IMAT_D: k_imat_to_d(&gR, Li, Do, g_len); break;
        case K_IMAT_CK: sink_i = k_imat_checked(&gR, Li, Lo, g_len); break;
        }
    }
    switch (k) {   /* fold output into a volatile sink */
    case K_MAT_F: case K_CUBE_F: case K_CUBEA_F: sink_d = sum_f(Fo, 3 * g_len); break;
    case K_CUBE_I: case K_CUBEA_I: sink_i = sum_i32(Io, 3 * g_len); break;
    case K_IMAT: case K_IMAT_CK: sink_i = sum_i64(Lo, 3 * g_len); break;
    default: sink_d = sum_d(Do, 3 * g_len); break;
    }
}

static double median_ns_per_op(void (*fn)(int), int k, double ops) {
    double t[REPS]; int r;
    for (r = 0; r < WARM; r++) fn(k);
    for (r = 0; r < REPS; r++) { double t0 = now_ns(); fn(k); t[r] = now_ns() - t0; }
    qsort(t, REPS, sizeof t[0], cmpd);
    return t[REPS / 2] / ops;
}

/* composition data */
static double *cMA, *cMB, *cMC, *cQA, *cQB, *cQC;
static pr_cube *cCA, *cCB, *cCC;
static pr_quat *cIA, *cIB, *cIC;
static uint8_t *cXA, *cXB, *cXC;
enum { C_MAT, C_QUAT, C_CUBE, C_CUBE_IDX, C_QMUL, C_QMUL_CK, NC };
static const char *cnames[NC] = {
    "double 3x3 matrix * matrix",
    "double quaternion * quaternion",
    "cube compose (perm/sign struct)",
    "cube compose (packed index, 24x24 table)",
    "int64 qmul",
    "int64 qmul, checked",
};
static void run_comp(int k) {
    size_t r, i; int64_t s = 0; double sd = 0;
    for (r = 0; r < 256; r++) {
        switch (k) {
        case C_MAT:  c_mat_d(cMA, cMB, cMC, NCOMP); break;
        case C_QUAT: c_quat_d(cQA, cQB, cQC, NCOMP); break;
        case C_CUBE: c_cube(cCA, cCB, cCC, NCOMP); break;
        case C_CUBE_IDX: c_cube_idx(cXA, cXB, cXC, NCOMP); break;
        case C_QMUL: c_qmul_i64(cIA, cIB, cIC, NCOMP); break;
        case C_QMUL_CK: sink_i = c_qmul_i64_checked(cIA, cIB, cIC, NCOMP); break;
        }
    }
    for (i = 0; i < NCOMP; i += 31) {
        switch (k) {
        case C_MAT: sd += cMC[9*i]; break;
        case C_QUAT: sd += cQC[4*i]; break;
        case C_CUBE: s += cCC[i].perm[0] + cCC[i].sign[1]; break;
        case C_CUBE_IDX: s += cXC[i]; break;
        default: s += cIC[i].a + cIC[i].d; break;
        }
    }
    sink_d = sd; sink_i = s;
}

static void *xmalloc(size_t n) { void *p = malloc(n); if (!p) { fprintf(stderr, "oom\n"); exit(1); } return p; }

int main(void) {
    size_t i; int k;
    double res_big[NK], res_small[NK], res_c[NC];

    Fi = xmalloc(3 * NVEC * sizeof *Fi); Fo = xmalloc(3 * NVEC * sizeof *Fo);
    Di = xmalloc(3 * NVEC * sizeof *Di); Do = xmalloc(3 * NVEC * sizeof *Do);
    Ii = xmalloc(3 * NVEC * sizeof *Ii); Io = xmalloc(3 * NVEC * sizeof *Io);
    Li = xmalloc(3 * NVEC * sizeof *Li); Lo = xmalloc(3 * NVEC * sizeof *Lo);
    for (i = 0; i < 3 * NVEC; i++) {
        int32_t v = (int32_t)(rnd() % 2000001) - 1000000;      /* |v| <= 1e6 */
        Ii[i] = v; Li[i] = v; Fi[i] = (float)v; Di[i] = (double)v;
    }

    /* A generic rotation: axis (1,2,3), 0.7 rad.  Unit quaternion, matrix, and K=1000 integer quaternion. */
    {
        double ax = 1, ay = 2, az = 3, th = 0.7, n = sqrt(ax*ax + ay*ay + az*az);
        double s = sin(th / 2) / n, w = cos(th / 2), a = s*ax, b = s*ay, c = s*az;
        double M[9] = {1 - 2*(b*b + c*c), 2*(a*b - w*c), 2*(a*c + w*b),
                       2*(a*b + w*c), 1 - 2*(a*a + c*c), 2*(b*c - w*a),
                       2*(a*c - w*b), 2*(b*c + w*a), 1 - 2*(a*a + b*b)};
        pr_quat q;
        for (i = 0; i < 9; i++) { vM_d[i] = M[i]; vM_f[i] = (float)M[i]; }
        vQ_d[0] = w; vQ_d[1] = a; vQ_d[2] = b; vQ_d[3] = c;
        if (!pr_quat_from_axis_angle(ax, ay, az, th, 1000.0, &q) || !pr_quat_matrix_checked(q, &gR)) return 1;
        printf("integer quaternion (K=1000): (%lld,%lld,%lld,%lld), N=%lld; |v|<=1e6 so |Mv| <= %.2e (int64 safe)\n",
               (long long)q.a, (long long)q.b, (long long)q.c, (long long)q.d, (long long)gR.N,
               sqrt(3.0) * (double)gR.N * 1e6);
    }
    vCubeIdx = 13;   /* some non-identity cube rotation */

    /* ---- sanity: all methods compute the same thing ---- */
    {
        double maxdiff = 0, maxdiff_int = 0; int32_t cubeM[3][3]; int bad = 0;
        g_len = NVEC; g_reps = 1;
        run_kernel(K_MAT_D); { double *ref = xmalloc(3 * NVEC * sizeof *ref); memcpy(ref, Do, 3 * NVEC * sizeof *ref);
            int ks[3] = {K_QSAND, K_QFAST, K_Q2MAT}; int j;
            for (j = 0; j < 3; j++) { run_kernel(ks[j]); for (i = 0; i < 3 * NVEC; i++) { double d = fabs(Do[i] - ref[i]); if (d > maxdiff) maxdiff = d; } }
            run_kernel(K_MAT_F); for (i = 0; i < 3 * NVEC; i++) { double d = fabs(Fo[i] - ref[i]) / 1e6; if (d > 1e-5) bad++; }
            run_kernel(K_IMAT_D); for (i = 0; i < 3 * NVEC; i++) { double d = fabs(Do[i] - ref[i]) / 1e6; if (d > maxdiff_int) maxdiff_int = d; }
            free(ref); }
        run_kernel(K_IMAT); run_kernel(K_IMAT_D);
        for (i = 0; i < 3 * NVEC; i++) if (Do[i] != (double)Lo[i] / (double)gR.N) bad++;
        if (!k_imat_checked(&gR, Li, Lo, NVEC)) bad++;
        { int Mi[3][3]; pr_cube_to_matrix(pr_cube_from_index(vCubeIdx), Mi);
          int r_, c_; for (r_ = 0; r_ < 3; r_++) for (c_ = 0; c_ < 3; c_++) cubeM[r_][c_] = Mi[r_][c_]; }
        { int pass;
          for (pass = 0; pass < 2; pass++) {
            run_kernel(pass ? K_CUBEA_I : K_CUBE_I); run_kernel(pass ? K_CUBEA_F : K_CUBE_F);
            for (i = 0; i < NVEC; i++) { int r_;
                for (r_ = 0; r_ < 3; r_++) {
                    int64_t e = (int64_t)cubeM[r_][0]*Ii[3*i] + (int64_t)cubeM[r_][1]*Ii[3*i+1] + (int64_t)cubeM[r_][2]*Ii[3*i+2];
                    if (Io[3*i+r_] != e || Fo[3*i+r_] != (float)e) bad++;
                } } } }
        printf("sanity: double methods agree to %.2e abs (|v|<=1e6); int-quat (K=1000) vs exact: max rel err %.2e; mismatches: %d\n",
               maxdiff, maxdiff_int, bad);
        if (bad || maxdiff > 1e-6) { printf("SANITY FAILED\n"); return 1; }
    }

    /* ---- per-vector benchmarks ---- */
    g_len = NVEC; g_reps = 1;
    for (k = 0; k < NK; k++) res_big[k] = median_ns_per_op(run_kernel, k, (double)NVEC);
    g_len = NSMALL; g_reps = NVEC / NSMALL;
    for (k = 0; k < NK; k++) res_small[k] = median_ns_per_op(run_kernel, k, (double)NVEC);

    /* ---- composition benchmarks ---- */
    cMA = xmalloc(9 * NCOMP * sizeof *cMA); cMB = xmalloc(9 * NCOMP * sizeof *cMB); cMC = xmalloc(9 * NCOMP * sizeof *cMC);
    cQA = xmalloc(4 * NCOMP * sizeof *cQA); cQB = xmalloc(4 * NCOMP * sizeof *cQB); cQC = xmalloc(4 * NCOMP * sizeof *cQC);
    cCA = xmalloc(NCOMP * sizeof *cCA); cCB = xmalloc(NCOMP * sizeof *cCB); cCC = xmalloc(NCOMP * sizeof *cCC);
    cXA = xmalloc(NCOMP); cXB = xmalloc(NCOMP); cXC = xmalloc(NCOMP);
    cIA = xmalloc(NCOMP * sizeof *cIA); cIB = xmalloc(NCOMP * sizeof *cIB); cIC = xmalloc(NCOMP * sizeof *cIC);
    for (i = 0; i < NCOMP; i++) {
        int j;
        for (j = 0; j < 9; j++) { cMA[9*i+j] = rndu() - 0.5; cMB[9*i+j] = rndu() - 0.5; }
        for (j = 0; j < 4; j++) { cQA[4*i+j] = rndu() - 0.5; cQB[4*i+j] = rndu() - 0.5; }
        cXA[i] = (uint8_t)(rnd() % 24); cXB[i] = (uint8_t)(rnd() % 24);
        cCA[i] = pr_cube_from_index(cXA[i]); cCB[i] = pr_cube_from_index(cXB[i]);
        cIA[i] = pr_quat_make((int64_t)(rnd() % 2001) - 1000, (int64_t)(rnd() % 2001) - 1000,
                              (int64_t)(rnd() % 2001) - 1000, (int64_t)(rnd() % 2001) - 1000);
        cIB[i] = pr_quat_make((int64_t)(rnd() % 2001) - 1000, (int64_t)(rnd() % 2001) - 1000,
                              (int64_t)(rnd() % 2001) - 1000, (int64_t)(rnd() % 2001) - 1000);
    }
    for (k = 0; k < NC; k++) res_c[k] = median_ns_per_op(run_comp, k, 256.0 * NCOMP);

    printf("\nPer-vector apply, median of %d runs, ns per vector\n", REPS);
    printf("%-48s %12s %14s\n", "method", "1M vectors", "2K (L1, x512)");
    for (k = 0; k < NK; k++) printf("%-48s %12.3f %14.3f\n", knames[k], res_big[k], res_small[k]);
    printf("\nComposition, median of %d runs, ns per composition (4096-element arrays x256)\n", REPS);
    for (k = 0; k < NC; k++) printf("%-48s %12.3f\n", cnames[k], res_c[k]);
    return 0;
}
