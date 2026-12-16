/* All hits in the small orientation, and the swapped hits sharing 37.
   Fixed input only. For n<p/2 the square fits in 40 bits. At a hit
   (n*n/h)*q=(4*n*n+n*n/h)/d, so this product also fits in 64 bits. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>

typedef long long integer;
enum { p = 1672609, r = 37, limit = p/2 };
static int least[limit+1];
static integer hits, small, large, first = INT64_MAX;

static void visit(integer d, integer n, integer h) {
    if ((4*h+1) % d) return;
    integer q = (4*h+1)/d;
    integer c = n*n/h;
    assert(h*c == n*n && q%4 == 3);
    integer y = c*q-n;
    integer ds = 4*y-p;
    assert(ds > p);
    ++hits;
    if (h % r == 0) ++small;
    /* H' = Q²c - 2QN + H. Reduce Q before squaring. */
    integer z = q % r;
    if ((z*z*c-2*z*n+h)%r == 0) {
        ++large;
        if (ds < first) first = ds;
        printf("small d=%lld Q=%lld swapped d=%lld\n", d, q, ds);
    }
}

static void divisors(integer d, integer n, int a, integer h) {
    if (a == 1) {
        visit(d, n, h);
        return;
    }
    int prime = least[a], twice = 0;
    do {
        a /= prime;
        twice += 2;
    } while (a % prime == 0);
    for (int i=0; i<=twice; ++i) {
        divisors(d, n, a, h);
        if (i < twice) h *= prime;
    }
}

int main(void) {
    for (int i=2; i<=limit; ++i)
        if (!least[i])
            for (int j=i; j<=limit; j+=i)
                if (!least[j]) least[j] = i;
    for (int d=3; d<p; d+=4) {
        int n = (p+d)/4;
        divisors(d, n, n, 1);
    }
    printf("hits=%lld shared small=%lld shared swapped=%lld first=%lld seed d=%d\n",
           hits, small, large, first, 9*p-2);
    assert(hits == 83 && !small && large == 2 && first > 9*p-2);
    return 0;
}
