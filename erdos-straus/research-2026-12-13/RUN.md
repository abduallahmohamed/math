# Reproducing the 100-billion test

Use Python 3.10 or later with SymPy and a C11 compiler (Clang or GCC). Run from this directory in a POSIX shell. This directory includes the identity definitions used by the exact checker. No network or paid service is used during the runs. Keep assertions enabled.

## Quick controls

    nice -n 10 python3 moments.py
    nice -n 10 python3 residues.py
    nice -n 10 python3 validate_grow.py

These test the variance bound on seven finite groups, verify the nonresidue implications on 13,346 family hits, and recheck all 333 exceptional records using exact divisor enumeration and rational arithmetic. The third script uses the bundled big.check and small.check. These tests cannot establish the asymptotic theorem.

## Full recomputation

    nice -n 10 cc -O3 -std=c11 grow.c -o grow
    nice -n 10 cc -O3 -std=c11 scan.c -o scan
    nice -n 10 cc -O3 -std=c11 audit.c -o audit
    nice -n 10 ./grow 5001 3000000000 | nice -n 10 ./scan > replicated-small.txt
    cmp small.check replicated-small.txt
    nice -n 10 ./grow 5001 100000000000 | nice -n 10 ./scan > replicated.txt
    nice -n 10 ./audit > independent.txt.new
    cmp big.check replicated.txt
    cmp replicated.txt independent.txt.new

Expected counts for 100 billion are 310,554 candidates before exact factor checks, then 333 rows in each tabulation. Each row gives the prime and the first successful parameter among primes that escaped the preliminary tests and all parameters through 31. Each cmp should exit successfully. A first parameter of zero or one above 55 would invalidate the result. The earlier three-billion subset has 33 rows. The checker covers primes through 5,000 separately. The full scan counts survivors only. The eligible-prime total comes from the earlier segmented prime sweep, outside this snapshot.

## What is checked

All inputs are primes p congruent to 1 modulo 24. A prime divisor r ≡ 3 mod 4 of (p+1)/2 or p+4 yields family 3 with parameters (1,1,(r+1)/4) or (1,(r+1)/4,1). Otherwise search q = 3,7,11,…, including composites. For N=(p+q)/4 and M=(qp+1)/4, look for AB dividing N or M with q dividing A+B. For N also accept q dividing A+pB. The prime factors used for ratios are units modulo q, since p is prime greater than the q in question for these survivors.

The sieve removes composites with small prime factors and certified successes for q ≤ 31. For a prime r from 5 through 5,000 and d=gcd(6,(q+1)/4), d divides both N and M since p ≡ 1 mod 24. If r divides the relevant shift and ab divides d, then (ar)b divides that shift as r is coprime to d. Whenever ar+b vanishes modulo q this is a solution. The first sieve computes residue classes using inverses. The second tests a whole period directly. The first checker tracks attainable ratios one prime occurrence at a time. The second enumerates the residues of divisors of the square of the shift, using that a divisor of N² divided by N is precisely a product of the prime powers with signed exponents between minus and plus their multiplicities. Neither approach needs to store N² itself.

The Python check uses a third route on the records, looping over A dividing N and B dividing N/A (and analogously for M). Records below 5,001 are handled directly. The C programs are sized for the bounds shown above. Increasing the range requires fresh checks of integer sizes and trial division limits.
