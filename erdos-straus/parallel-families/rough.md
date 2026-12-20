# A necessary split in all six families

This argument concerns the first label of an ordinary solution. A hit has $f,Q>0$ both 3 modulo 4 and
$H=(fQ-1)/4\mid ((p+f)/4)^2$. Put $u=\gcd(f,p^2-1)$ and $v=f/u$.

**Claim.** Fix a family $a\in\{1,121,169,289,361,529\}$ and any fixed integer $B\ge1$. Fix the finite list of primes for the optional square conditions before choosing the constants. There exist constants $\delta>0$, $k$ and a finite set of linear forms specified below. For all sufficiently large $X$, at least $cX/(\log X)^{k+1}$ primes $X/2<p\le X$, $p\equiv a\pmod{840}$, have the following property, for a constant $c>0$ independent of $X$.

For **each** hit with $v\le B$, one of these holds.

1. $f\mid p+1$, and the normalized form for $p+1$ has at least **two** prime factors 3 modulo 4, counted with multiplicity.
2. $f$ belongs to a fixed finite list. The normalized form for $p+f$ has at least **two** prime factors of Jacobi symbol $-1$ modulo $f$, counted with multiplicity.

All these prime factors are at least $X^\delta$. The primes $p$ here can simultaneously be required to be squares modulo every prime in any prescribed finite list. Thus this obstruction occurs even on the branch of simultaneous squares in the six-family table. This does not exclude hits from split forms or from $v>B$.

## Proof

Choose a sufficiently large prime $m$ in a square-root class of $a$ modulo 840 by Dirichlet's theorem. The six roots $1,11,13,17,19,23$ suffice respectively. Set
$$
F=\{f\equiv3\pmod4:f>0,\ f\mid b(m^4-1)\text{ for some }1\le b\le B\},
\quad I=F\cup\{-1,1\},\quad k=|I|.
$$
We can take $m$ larger than $B$, all the prescribed primes and $k+1$ because $|F|\le\sum_{b\le B}\tau(b)\tau(m^4-1)=m^{o(1)}$ for fixed $B$.

Use $p=m^2+Dt$. Choose $D$ divisible by 840, all prescribed primes and every
$(m^2+h)\cdot4\prod_{\ell\le k+1,\ \ell\ {\rm prime}}\ell$ for $h\in I$, as well as by $(m^2+f)f$ for $f\in F$, taking their least common multiple. None is divisible by $m$. Write $V_h=(p+h)/(m^2+h)$. Each $V_h$ is 1 modulo 4, and $V_f\equiv1\pmod f$. The $k+1$ forms $p,V_h$ are primitive with different roots over the rationals. At every prime dividing $D$, $t=0$ avoids all roots. At every other prime there are more than $k+1$ residues. This proves local admissibility.

Apply the prime-progression sieve argument in [§5 of the neighbor-label note](../neighbor-labels/README.md#5-application-to-the-two-class-289-progressions), replacing 55 by $k+1$. The proof there uses only fixed primitive linear forms, nonzero pairwise determinants and local admissibility. For a sufficiently small fixed $\delta>0$ it gives the stated order of lower bound with every $V_h$ free of prime factors below $X^\delta$. By [the counting bound in §6](../neighbor-labels/README.md#how-large-can-the-shared-part-be) the number with any hit satisfying $v\le B$, $u\ge X^\delta$ and $f\nmid p+1$ is
$$
\ll_{B,\epsilon} (X^{2/3}+X^{1-\delta})X^\epsilon.
$$
Take $0<\epsilon<\min(1/3,\delta)$. Discarding those primes leaves the claimed lower bound.

If $f\mid p+1$, some prime 3 modulo 4 divides $f$. It cannot divide $m^2+1$. Hence it divides $V_1$, and $V_1\equiv1\pmod4$ forces an even number of such occurrences.

Otherwise $u<X^\delta$ divides $(m^4-1)V_{-1}V_1$, so $u\mid m^4-1$ by roughness. Then $f\in F$. Put $C=(m^2+f)/4$. Every prime $r\mid C$ has Jacobi symbol $(r/f)=1$. Indeed $\gcd(m,f)=1$, so for odd $r$ quadratic reciprocity gives $(r/f)=(-f/r)=(m^2/r)=1$. For $r=2$, even $C$ forces $f\equiv7\pmod8$. Since $H\mid C^2 V_f^2$ and $4H\equiv-1\pmod f$, we have $(H/f)=-1$. At least one negative prime must come from $V_f$. Its Jacobi symbol as a whole is positive because $V_f\equiv1\pmod f$, forcing at least two negative occurrences. This proves the claim.

**Scope.** The lower bound uses the [fundamental lemma and Bombieri–Vinogradov](https://ford126.web.illinois.edu/sieve2023.pdf), as detailed in the linked proof. It is unconditional. Demanding simultaneous primality of the residual forms would remove both possibilities, but the sieve gives no such assertion. The [separate conditional argument](r289.md) handles the large shared factors directly when the forms are prime. No claim of novelty or Lean verification is made.
