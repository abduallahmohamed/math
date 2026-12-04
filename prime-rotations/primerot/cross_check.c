/* C-to-Lean differential test.
 *
 *   python3 gen_corpus.py                                   # crosscheck_corpus.txt (inputs)
 *   (cd ../lean/PrimeRotations && lake env lean CrossCheck.lean) > lean_crosscheck.txt
 *   cc -std=c99 -O2 cross_check.c -o cross_check -lm
 *   ./cross_check lean_crosscheck.txt crosscheck_corpus.txt
 *
 * lean_crosscheck.txt has one line per corpus case, printed by #eval of the Lean
 * definitions rotInt, qnorm, qmul (and the Mathlib product on H[Z]), with exact
 * integers:
 *     Q a b c d | N n | M m00 m01 m02 m10 m11 m12 m20 m21 m22
 *     P a b c d * e f g h | R r0 r1 r2 r3 | N n | H ok
 * For every line this program checks that the inputs equal the corpus line, then
 * recomputes every value with primerot.h, prints the same format and compares the
 * text byte for byte:
 *   - with the __int128 functions, for every case (corpus inputs are int64 and
 *     every value fits in int128 / unsigned int128);
 *   - with the int64 checked functions: they must succeed exactly when every value
 *     fits in int64 and then reproduce the same text; otherwise they must report
 *     overflow.  A checked function returning 1 with a value that differs from
 *     Lean, or returning 0 although everything fits, is a failure.
 */
#include "primerot.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(__SIZEOF_INT128__)
#error "cross_check.c needs __int128"
#endif
typedef unsigned __int128 pr_u128;

static void u128s(pr_u128 u, char *buf) {
    char t[48]; int n = 0;
    do { t[n++] = (char)('0' + (int)(u % 10)); u /= 10; } while (u);
    while (n) *buf++ = t[--n];
    *buf = 0;
}
static void i128s(pr_i128 x, char *buf) {
    if (x < 0) { *buf++ = '-'; u128s((pr_u128)0 - (pr_u128)x, buf); } else u128s((pr_u128)x, buf);
}
static void appi(char *line, pr_i128 x) { char b[48]; i128s(x, b); strcat(line, b); }
static void appu(char *line, pr_u128 x) { char b[48]; u128s(x, b); strcat(line, b); }
static int fits64(pr_i128 x) { return x >= (pr_i128)INT64_MIN && x <= (pr_i128)INT64_MAX; }

int main(int argc, char **argv) {
    FILE *f = fopen(argc > 1 ? argv[1] : "lean_crosscheck.txt", "r");
    FILE *c = fopen(argc > 2 ? argv[2] : "crosscheck_corpus.txt", "r");
    static char lean[2048], corp[512], mine[2048], mine64[2048], pre[512];
    long nQ = 0, nP = 0, match = 0, match64 = 0, ovf_expected = 0, ovf_detected = 0, fail = 0, lineno = 0;
    if (!f || !c) { perror("open"); return 2; }
    while (fgets(lean, sizeof lean, f)) {
        long long v[8]; int i, j, ok;
        lean[strcspn(lean, "\n")] = 0; lineno++;
        if (!fgets(corp, sizeof corp, c)) { fail++; printf("line %ld: corpus shorter than Lean output\n", lineno); break; }
        corp[strcspn(corp, "\n")] = 0;
        if (lean[0] == 'Q' && sscanf(lean, "Q %lld %lld %lld %lld", &v[0], &v[1], &v[2], &v[3]) == 4) {
            pr_quat q = pr_quat_make(v[0], v[1], v[2], v[3]);
            pr_imat128 R = pr_quat_matrix_i128(q); pr_imat R64; int64_t N64; int all64 = fits64(R.N);
            nQ++;
            sprintf(pre, "Q %lld %lld %lld %lld", v[0], v[1], v[2], v[3]);
            if (strcmp(pre, corp) != 0) { fail++; printf("line %ld: input differs from corpus\n", lineno); }
            sprintf(mine, "%s | N ", pre); appi(mine, R.N); strcat(mine, " | M");
            for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) { strcat(mine, " "); appi(mine, R.m[i][j]); all64 &= fits64(R.m[i][j]); }
            if (pr_quat_norm_i128(q) != R.N) fail++;
            if (strcmp(mine, lean) == 0) match++; else { fail++; if (fail < 20) printf("MISMATCH line %ld\n  lean: %s\n  C128: %s\n", lineno, lean, mine); }
            ok = pr_quat_matrix_checked(q, &R64);
            if (ok != pr_quat_norm_checked(q, &N64)) { fail++; printf("line %ld: norm_checked/matrix_checked disagree\n", lineno); }
            if (!all64) {
                ovf_expected++;
                if (!ok) ovf_detected++; else { fail++; printf("line %ld: overflow NOT reported\n", lineno); }
            } else if (!ok) { fail++; printf("line %ld: false overflow report\n", lineno); }
            else {
                sprintf(mine64, "%s | N %lld | M", pre, (long long)R64.N);
                for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) sprintf(mine64 + strlen(mine64), " %lld", (long long)R64.m[i][j]);
                if (strcmp(mine64, lean) == 0) match64++; else { fail++; if (fail < 20) printf("MISMATCH64 line %ld\n  lean: %s\n  C64:  %s\n", lineno, lean, mine64); }
            }
        } else if (lean[0] == 'P' && sscanf(lean, "P %lld %lld %lld %lld * %lld %lld %lld %lld",
                                            &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6], &v[7]) == 8) {
            pr_quat p = pr_quat_make(v[0], v[1], v[2], v[3]), q = pr_quat_make(v[4], v[5], v[6], v[7]), r64, r64b;
            pr_quat128 r = pr_quat_mul_i128(p, q);
            /* |r_i| <= sqrt(N) < 2^64, so each square fits in u128, and every partial
               sum is <= N < 2^128 (corpus guarantee), so the sum cannot wrap */
            pr_u128 sq[4], Nu = 0; pr_i128 rr[4]; int all64;
            rr[0] = r.a; rr[1] = r.b; rr[2] = r.c; rr[3] = r.d;
            for (i = 0; i < 4; i++) { pr_u128 m = rr[i] < 0 ? (pr_u128)0 - (pr_u128)rr[i] : (pr_u128)rr[i]; sq[i] = m * m; Nu += sq[i]; }
            all64 = Nu <= (pr_u128)INT64_MAX;
            nP++;
            sprintf(pre, "P %lld %lld %lld %lld %lld %lld %lld %lld", v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]);
            if (strcmp(pre, corp) != 0) { fail++; printf("line %ld: input differs from corpus\n", lineno); }
            sprintf(mine, "P %lld %lld %lld %lld * %lld %lld %lld %lld | R ", v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]);
            appi(mine, r.a); strcat(mine, " "); appi(mine, r.b); strcat(mine, " "); appi(mine, r.c); strcat(mine, " "); appi(mine, r.d);
            strcat(mine, " | N "); appu(mine, Nu); strcat(mine, " | H ok");   /* Lean's own H[Z] check must say ok */
            if (strcmp(mine, lean) == 0) match++; else { fail++; if (fail < 20) printf("MISMATCH line %ld\n  lean: %s\n  C128: %s\n", lineno, lean, mine); }
            ok = pr_quat_mul_checked(p, q, &r64);
            if (ok != pr__quat_mul_checked_portable(p, q, &r64b) || (ok && memcmp(&r64, &r64b, sizeof r64))) { fail++; printf("line %ld: fast/portable checked mul disagree\n", lineno); }
            if (!all64) {
                ovf_expected++;
                if (!ok) ovf_detected++; else { fail++; printf("line %ld: overflow NOT reported\n", lineno); }
            } else if (!ok) { fail++; printf("line %ld: false overflow report\n", lineno); }
            else {
                int64_t n64;
                if (!pr_quat_norm_checked(r64, &n64)) { fail++; printf("line %ld: product norm check failed\n", lineno); continue; }
                sprintf(mine64, "P %lld %lld %lld %lld * %lld %lld %lld %lld | R %lld %lld %lld %lld | N %lld | H ok",
                        v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
                        (long long)r64.a, (long long)r64.b, (long long)r64.c, (long long)r64.d, (long long)n64);
                if (strcmp(mine64, lean) == 0) match64++; else { fail++; if (fail < 20) printf("MISMATCH64 line %ld\n  lean: %s\n  C64:  %s\n", lineno, lean, mine64); }
            }
        } else { fail++; printf("unparsed line %ld: %s\n", lineno, lean); }
    }
    if (fgets(corp, sizeof corp, c)) { fail++; printf("corpus longer than Lean output\n"); }
    fclose(f); fclose(c);
    printf("cross-check: %ld cases (%ld Q: qnorm+rotInt, %ld P: qmul+qnorm)\n", nQ + nP, nQ, nP);
    printf("  int128 text identical to Lean:        %ld / %ld\n", match, nQ + nP);
    printf("  int64 checked text identical to Lean: %ld / %ld (cases fitting int64)\n", match64, nQ + nP - ovf_expected);
    printf("  overflow correctly reported:          %ld / %ld (cases beyond int64)\n", ovf_detected, ovf_expected);
    printf("  failures: %ld\n", fail);
    printf(fail ? "CROSS-CHECK FAILED\n" : "CROSS-CHECK PASSED\n");
    return fail != 0;
}
