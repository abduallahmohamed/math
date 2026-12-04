/* C-to-Lean cross-check.
 *
 *   (cd ../lean/PrimeRotations && lake env lean CrossCheck.lean) > lean_crosscheck.txt
 *   clang -std=c99 -O2 cross_check.c -o cross_check -lm && ./cross_check lean_crosscheck.txt
 *
 * lean_crosscheck.txt holds one line per case, printed by #eval of the Lean
 * definitions rotInt, qnorm, qmul (and the Mathlib product on H[Z]), with exact
 * (arbitrary-precision) integers:
 *     Q a b c d | N n | M m00 m01 m02 m10 m11 m12 m20 m21 m22
 *     P a b c d * e f g h | R r0 r1 r2 r3 | N n | H ok
 * For every line this program parses the inputs, recomputes every value with
 * primerot.h, prints the same line format, and compares the text byte for byte:
 *   - with the __int128 functions, for every case (all test values fit in int128);
 *   - with the int64 checked functions: they must succeed exactly when every value
 *     fits in int64 and then reproduce the same text; otherwise they must report
 *     overflow (return 0).  A checked function that returns 1 with a value that
 *     differs from Lean, or returns 0 when everything fits, is a failure.
 */
#include "primerot.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(__SIZEOF_INT128__)
#error "cross_check.c needs __int128"
#endif

static void i128s(pr_i128 x, char *buf) {               /* exact decimal */
    char t[48]; int n = 0, neg = x < 0; unsigned __int128 u = neg ? (unsigned __int128)0 - (unsigned __int128)x : (unsigned __int128)x;
    do { t[n++] = (char)('0' + (int)(u % 10)); u /= 10; } while (u);
    if (neg) *buf++ = '-';
    while (n) *buf++ = t[--n];
    *buf = 0;
}
static void app(char *line, pr_i128 x) { char b[48]; i128s(x, b); strcat(line, b); }
static int fits64(pr_i128 x) { return x >= (pr_i128)INT64_MIN && x <= (pr_i128)INT64_MAX; }

int main(int argc, char **argv) {
    FILE *f = fopen(argc > 1 ? argv[1] : "lean_crosscheck.txt", "r");
    char lean[1024], mine[1024], mine64[1024];
    int nQ = 0, nP = 0, match = 0, match64 = 0, ovf_expected = 0, ovf_detected = 0, fail = 0, lineno = 0;
    if (!f) { perror("lean_crosscheck.txt"); return 2; }
    while (fgets(lean, sizeof lean, f)) {
        long long v[8]; int i, j, ok;
        lean[strcspn(lean, "\n")] = 0; lineno++;
        if (lean[0] == 'Q' && sscanf(lean, "Q %lld %lld %lld %lld", &v[0], &v[1], &v[2], &v[3]) == 4) {
            pr_quat q = pr_quat_make(v[0], v[1], v[2], v[3]);
            pr_imat128 R = pr_quat_matrix_i128(q); pr_imat R64; int64_t N64; int all64 = fits64(R.N);
            nQ++;
            sprintf(mine, "Q %lld %lld %lld %lld | N ", v[0], v[1], v[2], v[3]); app(mine, R.N); strcat(mine, " | M");
            for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) { strcat(mine, " "); app(mine, R.m[i][j]); all64 &= fits64(R.m[i][j]); }
            if (pr_quat_norm_i128(q) != R.N) fail++;
            if (strcmp(mine, lean) == 0) match++; else { fail++; printf("MISMATCH line %d\n  lean: %s\n  C128: %s\n", lineno, lean, mine); }
            /* int64 checked path */
            ok = pr_quat_matrix_checked(q, &R64);
            if (ok != pr_quat_norm_checked(q, &N64)) { fail++; printf("line %d: norm_checked/matrix_checked disagree\n", lineno); }
            if (!all64) {           /* some value is beyond int64: must be reported */
                ovf_expected++;
                if (!ok) ovf_detected++; else { fail++; printf("line %d: overflow NOT reported\n", lineno); }
            } else if (!ok) { fail++; printf("line %d: false overflow report\n", lineno); }
            else {
                sprintf(mine64, "Q %lld %lld %lld %lld | N %lld | M", v[0], v[1], v[2], v[3], (long long)R64.N);
                for (i = 0; i < 3; i++) for (j = 0; j < 3; j++) sprintf(mine64 + strlen(mine64), " %lld", (long long)R64.m[i][j]);
                if (strcmp(mine64, lean) == 0) match64++; else { fail++; printf("MISMATCH64 line %d\n  lean: %s\n  C64:  %s\n", lineno, lean, mine64); }
            }
        } else if (lean[0] == 'P' && sscanf(lean, "P %lld %lld %lld %lld * %lld %lld %lld %lld",
                                            &v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6], &v[7]) == 8) {
            pr_quat p = pr_quat_make(v[0], v[1], v[2], v[3]), q = pr_quat_make(v[4], v[5], v[6], v[7]), r64, r64b;
            pr_quat128 r = pr_quat_mul_i128(p, q);
            pr_i128 N = r.a*r.a + r.b*r.b + r.c*r.c + r.d*r.d;   /* < 2^127 for every test case */
            int all64 = fits64(N);   /* N fits => every component fits */
            nP++;
            sprintf(mine, "P %lld %lld %lld %lld * %lld %lld %lld %lld | R ", v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7]);
            app(mine, r.a); strcat(mine, " "); app(mine, r.b); strcat(mine, " "); app(mine, r.c); strcat(mine, " "); app(mine, r.d);
            strcat(mine, " | N "); app(mine, N); strcat(mine, " | H ok");   /* Lean's own H[Z] check must also say ok */
            if (strcmp(mine, lean) == 0) match++; else { fail++; printf("MISMATCH line %d\n  lean: %s\n  C128: %s\n", lineno, lean, mine); }
            ok = pr_quat_mul_checked(p, q, &r64);
            if (ok != pr__quat_mul_checked_portable(p, q, &r64b) || (ok && memcmp(&r64, &r64b, sizeof r64))) { fail++; printf("line %d: fast/portable checked mul disagree\n", lineno); }
            if (!all64) {
                ovf_expected++;
                if (!ok) ovf_detected++; else { fail++; printf("line %d: overflow NOT reported\n", lineno); }
            } else if (!ok) { fail++; printf("line %d: false overflow report\n", lineno); }
            else {
                int64_t n64;
                if (!pr_quat_norm_checked(r64, &n64)) { fail++; printf("line %d: product norm check failed\n", lineno); continue; }
                sprintf(mine64, "P %lld %lld %lld %lld * %lld %lld %lld %lld | R %lld %lld %lld %lld | N %lld | H ok",
                        v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
                        (long long)r64.a, (long long)r64.b, (long long)r64.c, (long long)r64.d, (long long)n64);
                if (strcmp(mine64, lean) == 0) match64++; else { fail++; printf("MISMATCH64 line %d\n  lean: %s\n  C64:  %s\n", lineno, lean, mine64); }
            }
        } else { fail++; printf("unparsed line %d: %s\n", lineno, lean); }
    }
    fclose(f);
    printf("cross-check: %d lines (%d Q: qnorm+rotInt, %d P: qmul+qnorm)\n", nQ + nP, nQ, nP);
    printf("  int128 text identical to Lean:        %d / %d\n", match, nQ + nP);
    printf("  int64 checked text identical to Lean: %d / %d (cases fitting int64)\n", match64, nQ + nP - ovf_expected);
    printf("  overflow correctly reported:          %d / %d (cases beyond int64)\n", ovf_detected, ovf_expected);
    printf("  failures: %d\n", fail);
    if (nQ + nP != 108) { printf("expected 108 cases\n"); fail++; }
    printf(fail ? "CROSS-CHECK FAILED\n" : "CROSS-CHECK PASSED\n");
    return fail != 0;
}
