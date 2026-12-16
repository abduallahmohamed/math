/* Exact independent check, restricted to the recorded inputs. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    int64_t p=strtoll(argv[1],NULL,10);
    if (p!=1426753 && p!=379777 && p!=2654401) return 1;
    int64_t cap=(2*p+1)/4;
    for (int64_t a=1; a<=cap; ++a)
      for (int64_t d=1; a*d<=cap; ++d)
        for (int64_t c=1; a*d*c<=cap; ++c) {
          int64_t h=4*a*d*c;
          int f=h<p?1:2;
          int64_t num=f==1?p*c+a:p*a+c;
          int64_t den=f==1?h-1:h-p;
          if (num%den) continue;
          int64_t b=num/den;
          if (b<a || (a+b)%c) continue;
          int64_t q=(a+b)/c;
          printf("%d %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n", f,q,a,b,c,d);
        }
    return 0;
}
