/* Tests and experiments for the comparison representations in alt_reps.h.
 *
 *   cc -std=c99 -O2 altreps_primerot.c -o altreps -lm
 *   ./altreps test       correctness tests (exit 1 on failure)
 *   ./altreps drift      Q1.30 fixed-point drift vs reference; writes drift_results.csv
 *                        and build/drift_n1000.txt (for drift_exact_check.py)
 *   ./altreps overflow   how many factors each exact representation can compose before
 *                        its checked product overflows; writes overflow_results.csv
 */
#include "alt_reps.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t next_u64(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static double rndu(void) { return (double)(next_u64() >> 11) / 9007199254740992.0; }
static int64_t rand_range(int64_t lo, int64_t hi) { return lo + (int64_t)(next_u64() % (uint64_t)(hi - lo + 1)); }
static void rand_unit_quat(double q[4]) {
    double n; int j;
    do { n = 0; for (j = 0; j < 4; j++) { q[j] = 2 * rndu() - 1; n += q[j] * q[j]; } } while (n > 1 || n < 1e-6);
    n = sqrt(n); for (j = 0; j < 4; j++) q[j] /= n;
}
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static int cmpi(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }

static int fails = 0, checks = 0;
#define CHECK(c, ...) do { checks++; if (!(c)) { fails++; if (fails < 20) { printf("FAIL %d: ", __LINE__); printf(__VA_ARGS__); printf("\n"); } } } while (0)

/* rotation (normalized) of a double quaternion */
static void rot_of(const double q[4], double M[9]) {
    double w = q[0], a = q[1], b = q[2], c = q[3], n = w*w + a*a + b*b + c*c;
    M[0] = (w*w + a*a - b*b - c*c) / n; M[1] = 2*(a*b - w*c) / n;           M[2] = 2*(a*c + w*b) / n;
    M[3] = 2*(a*b + w*c) / n;           M[4] = (w*w - a*a + b*b - c*c) / n; M[5] = 2*(b*c - w*a) / n;
    M[6] = 2*(a*c - w*b) / n;           M[7] = 2*(b*c + w*a) / n;           M[8] = (w*w - a*a - b*b + c*c) / n;
}
/* the same formula WITHOUT dividing by |q|^2 (what a unit-quaternion code would use) */
static void rot_unit_formula(const double q[4], double M[9]) {
    double w = q[0], a = q[1], b = q[2], c = q[3];
    M[0] = w*w + a*a - b*b - c*c; M[1] = 2*(a*b - w*c);     M[2] = 2*(a*c + w*b);
    M[3] = 2*(a*b + w*c);         M[4] = w*w - a*a + b*b - c*c; M[5] = 2*(b*c - w*a);
    M[6] = 2*(a*c - w*b);         M[7] = 2*(b*c + w*a);     M[8] = w*w - a*a - b*b + c*c;
}
static double frob(const double A[9], const double B[9]) { double s = 0; int i; for (i = 0; i < 9; i++) s += (A[i]-B[i])*(A[i]-B[i]); return sqrt(s); }
static void dqmul(const double p[4], const double q[4], double r[4]) {
    double t[4];
    t[0] = p[0]*q[0] - p[1]*q[1] - p[2]*q[2] - p[3]*q[3];
    t[1] = p[0]*q[1] + p[1]*q[0] + p[2]*q[3] - p[3]*q[2];
    t[2] = p[0]*q[2] - p[1]*q[3] + p[2]*q[0] + p[3]*q[1];
    t[3] = p[0]*q[3] + p[1]*q[2] - p[2]*q[1] + p[3]*q[0];
    memcpy(r, t, sizeof t);
}

/* ===================================================================== tests */
static void run_tests(void) {
    int t, i;
    /* (a) ratmat: homomorphism, checked == quaternion checked, reduce */
    for (t = 0; t < 20000; t++) {
        int64_t lim = t < 10000 ? 1000 : INT64_C(2000000000);
        pr_quat p = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
        pr_quat q = pr_quat_make(rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim), rand_range(-lim, lim));
        int64_t np, nq; pr_quat pq; ar_ratmat A, B, C, D; int okq, okm;
        if (!pr_quat_norm_checked(p, &np) || !pr_quat_norm_checked(q, &nq)) continue;
        A = ar_ratmat_from_quat(p); B = ar_ratmat_from_quat(q);
        okq = pr_quat_mul_checked(p, q, &pq); okm = ar_ratmat_mul_checked(&A, &B, &C);
        CHECK(okq == okm, "ratmat checked == quaternion checked (t=%d)", t);
        if (okq) {
            D = ar_ratmat_from_quat(pq);
            CHECK(memcmp(&C, &D, sizeof C) == 0, "ratmat(p) ratmat(q) == ratmat(pq)");
            { ar_ratmat U = ar_ratmat_mul(&A, &B); CHECK(memcmp(&U, &C, sizeof U) == 0, "unchecked == checked"); }
#if defined(__SIZEOF_INT128__)
            {   /* reduction keeps the value: m'/den' == m/den, and gcd is 1 */
                ar_ratmat Rr = C; int64_t g;
                ar_ratmat_reduce(&Rr);
                for (i = 0; i < 9; i++) CHECK((__int128)Rr.m[i] * C.den == (__int128)C.m[i] * Rr.den, "reduce keeps value");
                g = Rr.den; for (i = 0; i < 9; i++) g = pr__gcd(g, Rr.m[i]);
                CHECK(g == 1 && Rr.den > 0, "reduced gcd 1");
            }
#endif
        }
    }
    {   /* (1+i)(1+j) = (1,1,1,1): N = 4, a cube rotation; the matrix reduces to den 1,
           the quaternion is primitive and cannot be reduced */
        ar_ratmat A = ar_ratmat_from_quat(pr_quat_make(1, 1, 0, 0)), B = ar_ratmat_from_quat(pr_quat_make(1, 0, 1, 0)), C;
        pr_quat r = pr_quat_reduce(pr_quat_mul(pr_quat_make(1, 1, 0, 0), pr_quat_make(1, 0, 1, 0)));
        CHECK(ar_ratmat_mul_checked(&A, &B, &C), "mul");
        ar_ratmat_reduce(&C);
        CHECK(C.den == 1 && pr_quat_norm(r) == 4, "matrix reduces to den 1, quaternion stays at N = 4");
    }
    /* (b) fixed point: rounding helper == floor((s + 2^29) / 2^30) */
    for (t = 0; t < 200000; t++) {
        int64_t s = (int64_t)(next_u64() >> 2) - (INT64_C(1) << 61);
        int64_t r = ar__round_shift(s, 30);
        /* exact check: r*2^30 <= s + 2^29 < (r+1)*2^30 */
        int64_t lo = r * (INT64_C(1) << 30), x = s + (INT64_C(1) << 29);
        CHECK(lo <= x && x < lo + (INT64_C(1) << 30), "round_shift exact floor semantics");
    }
    CHECK(ar__round_shift(-(INT64_C(1) << 29), 30) == 0 && ar__round_shift((INT64_C(1) << 29), 30) == 1 &&
          ar__round_shift(-(INT64_C(1) << 29) - 1, 30) == -1, "round half up at ties");
    for (t = 0; t < 20000; t++) {
        double p[4], q[4], pq[4], fp[4], fq[4], f[4], ex[4]; ar_fxq P, Q, R;
        rand_unit_quat(p); rand_unit_quat(q);
        P = ar_fxq_from_double(p); Q = ar_fxq_from_double(q); R = ar_fxq_mul(P, Q);
        ar_fxq_to_double(P, fp); ar_fxq_to_double(Q, fq); dqmul(fp, fq, ex); ar_fxq_to_double(R, f);
        for (i = 0; i < 4; i++) CHECK(fabs(f[i] - ex[i]) <= 0.5 / 1073741824.0 + 1e-15, "fx mul within half an ulp of Q1.30");
        dqmul(p, q, pq); (void)pq;
    }
    for (t = 0; t < 2000; t++) {
        double q[4], M[9]; int32_t FM[9], v[3], o[3]; ar_fxq Q;
        rand_unit_quat(q); Q = ar_fxq_from_double(q); ar_fxq_to_mat(Q, FM);
        { double fq[4]; ar_fxq_to_double(Q, fq); rot_unit_formula(fq, M); }
        for (i = 0; i < 9; i++) CHECK(fabs(FM[i] / 1073741824.0 - M[i]) <= 0.5 / 1073741824.0 + 1e-12, "fx matrix entry rounding");
        for (i = 0; i < 3; i++) v[i] = (int32_t)rand_range(-1000000, 1000000);
        ar_fxmat_apply(FM, v, o);
        for (i = 0; i < 3; i++) {
            double e = (FM[3*i] * (double)v[0] + FM[3*i+1] * (double)v[1] + FM[3*i+2] * (double)v[2]) / 1073741824.0;
            CHECK(fabs(o[i] - e) <= 0.5 + 1e-6, "fx apply rounding");
        }
    }
    printf("alt_reps tests: %d checks, %d failures\n", checks, fails);
}

/* ===================================================================== drift */
static void run_drift(void) {
    enum { NSEED = 10 };
    static const long CK[4] = {1000, 10000, 100000, 1000000};
    double comp[4][NSEED], normd[4][NSEED], rot[4][NSEED], unitf[4][NSEED];
    int s, c, i; FILE *csv = fopen("drift_results.csv", "w"), *dump = NULL;
    if (!csv) { perror("drift_results.csv"); exit(1); }
    fprintf(csv, "seed,n,max_component_err,norm_drift,rot_frobenius_err_normalized,rot_frobenius_err_unit_formula\n");
    for (s = 0; s < NSEED; s++) {
        double xr[4] = {1, 0, 0, 0}; ar_fxq xf; long n;
        xf.w = 1 << 30; xf.x = xf.y = xf.z = 0;
        rng = 0x1234567ull + 7919ull * (uint64_t)s;
        if (s == 0) dump = fopen("build/drift_n1000.txt", "w");
        for (n = 1, c = 0; n <= CK[3]; n++) {
            double u[4], f[4]; ar_fxq F;
            rand_unit_quat(u); F = ar_fxq_from_double(u); ar_fxq_to_double(F, f);   /* f is exact in double */
            if (dump && n <= 1000) fprintf(dump, "F %d %d %d %d\n", F.w, F.x, F.y, F.z);
            xf = ar_fxq_mul(xf, F);
            dqmul(xr, f, xr);                     /* reference: same (exact) factors, double arithmetic */
            if (n == CK[c]) {
                double xd[4], A[9], B[9], e = 0, nf = 0, nr = 0;
                ar_fxq_to_double(xf, xd);
                for (i = 0; i < 4; i++) { double d = fabs(xd[i] - xr[i]); if (d > e) e = d; nf += xd[i]*xd[i]; nr += xr[i]*xr[i]; }
                comp[c][s] = e; normd[c][s] = fabs(sqrt(nf) - sqrt(nr));
                rot_of(xd, A); rot_of(xr, B); rot[c][s] = frob(A, B);
                rot_unit_formula(xd, A); unitf[c][s] = frob(A, B);
                fprintf(csv, "%d,%ld,%.6e,%.6e,%.6e,%.6e\n", s, n, comp[c][s], normd[c][s], rot[c][s], unitf[c][s]);
                if (dump && n == 1000) {
                    fprintf(dump, "XF %d %d %d %d\nXR %.17g %.17g %.17g %.17g\n", xf.w, xf.x, xf.y, xf.z, xr[0], xr[1], xr[2], xr[3]);
                    fclose(dump); dump = NULL;
                }
                c++;
            }
        }
    }
    fclose(csv);
    printf("Q1.30 fixed-point chain drift vs reference (median / max over %d chains)\n", NSEED);
    printf("| n | max component err | norm drift | rotation err (normalized), Frobenius | rotation err (unit formula), Frobenius |\n|---|---|---|---|---|\n");
    for (c = 0; c < 4; c++) {
        double *arrs[4] = {comp[c], normd[c], rot[c], unitf[c]}; int k;
        printf("| %ld |", CK[c]);
        for (k = 0; k < 4; k++) { double tmp[NSEED]; memcpy(tmp, arrs[k], sizeof tmp); qsort(tmp, NSEED, sizeof tmp[0], cmpd);
            printf(" %.2e / %.2e |", 0.5 * (tmp[NSEED/2 - 1] + tmp[NSEED/2]), tmp[NSEED - 1]); }
        printf("\n");
    }
}

/* ===================================================================== overflow */
static pr_quat PQ[9000]; static int nPQ = 0, nPQodd = 0;
static void build_prime_quats(void) {
    int a, b, c, d, p;
    for (p = 2; p <= 97; p++) {
        int isprime = 1, k; for (k = 2; k * k <= p; k++) if (p % k == 0) isprime = 0;
        if (!isprime) continue;
        for (a = -10; a <= 10; a++) for (b = -10; b <= 10; b++) for (c = -10; c <= 10; c++) for (d = -10; d <= 10; d++)
            if (a*a + b*b + c*c + d*d == p) PQ[nPQ++] = pr_quat_make(a, b, c, d);
    }
    /* move odd-prime ones to the front */
    { int i, j = 0; for (i = 0; i < nPQ; i++) if (pr_quat_norm(PQ[i]) != 2) { pr_quat t = PQ[i]; PQ[i] = PQ[j]; PQ[j] = t; j++; } nPQodd = j; }
}
static pr_quat factor_for(int fam) {
    if (fam == 0) return PQ[next_u64() % (uint64_t)nPQodd];
    if (fam == 1) return PQ[next_u64() % (uint64_t)nPQ];
    if (fam == 3) return PQ[nPQodd + (int)(next_u64() % (uint64_t)(nPQ - nPQodd))];
    {   double u[4]; pr_quat q; rand_unit_quat(u);
        q = pr_quat_make(llround(1000 * u[0]), llround(1000 * u[1]), llround(1000 * u[2]), llround(1000 * u[3]));
        return q; }
}
static void run_overflow(void) {
    static const char *fam_name[4] = {"odd prime norm p<=97", "prime norm p<=97 incl. 2", "K=1000 approximations", "norm-2 factors only (the 24 of norm 2)"};
    static const char *meth[4] = {"quaternion, checked", "quaternion, checked + content gcd", "ratmat, checked", "ratmat, checked + gcd reduce"};
    enum { NCHAIN = 2000, MAXLEN = 200 };
    int fam, m, ch; FILE *csv = fopen("overflow_results.csv", "w");
    if (!csv) { perror("overflow_results.csv"); exit(1); }
    build_prime_quats();
    fprintf(csv, "family,method,chains,median_factors,min_factors,max_factors,mean_factors\n");
    printf("Product length (number of factors) representable before the checked product overflows int64\n");
    printf("(%d random chains per family; median [min, max], mean)\n\n| factor family | ", NCHAIN);
    for (m = 0; m < 4; m++) printf("%s | ", meth[m]);
    printf("\n|---|---|---|---|---|\n");
    for (fam = 0; fam < 4; fam++) {
        static int len[4][NCHAIN];
        rng = 0xC0FFEEull + (uint64_t)fam;
        for (ch = 0; ch < NCHAIN; ch++) {
            pr_quat F[MAXLEN]; int k;
            for (k = 0; k < MAXLEN; k++) F[k] = factor_for(fam);
            for (m = 0; m < 4; m++) {
                pr_quat q = F[0]; ar_ratmat A = ar_ratmat_from_quat(F[0]), B, C; int n = 1;
                if (m == 1) q = pr_quat_reduce(q);
                if (m == 3) ar_ratmat_reduce(&A);
                for (k = 1; k < MAXLEN; k++) {
                    if (m < 2) {
                        pr_quat r;
                        if (!pr_quat_mul_checked(q, F[k], &r)) break;
                        q = (m == 1) ? pr_quat_reduce(r) : r;
                    } else {
                        B = ar_ratmat_from_quat(F[k]);
                        if (!ar_ratmat_mul_checked(&A, &B, &C)) break;
                        if (m == 3) ar_ratmat_reduce(&C);
                        A = C;
                    }
                    n++;
                }
                len[m][ch] = n;
            }
        }
        printf("| %s |", fam_name[fam]);
        for (m = 0; m < 4; m++) {
            double mean = 0; int tmp[NCHAIN];
            memcpy(tmp, len[m], sizeof tmp); qsort(tmp, NCHAIN, sizeof tmp[0], cmpi);
            for (ch = 0; ch < NCHAIN; ch++) mean += tmp[ch];
            mean /= NCHAIN;
            printf(" %d [%d, %d], %.2f |", tmp[NCHAIN/2], tmp[0], tmp[NCHAIN-1], mean);
            fprintf(csv, "%s,%s,%d,%d,%d,%d,%.3f\n", fam_name[fam], meth[m], NCHAIN, tmp[NCHAIN/2], tmp[0], tmp[NCHAIN-1], mean);
        }
        printf("\n");
    }
    fclose(csv);
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "test";
    if (!strcmp(mode, "test")) { run_tests(); return fails != 0; }
    if (!strcmp(mode, "drift")) { run_drift(); return 0; }
    if (!strcmp(mode, "overflow")) { run_overflow(); return 0; }
    fprintf(stderr, "usage: %s test|drift|overflow\n", argv[0]);
    return 2;
}
