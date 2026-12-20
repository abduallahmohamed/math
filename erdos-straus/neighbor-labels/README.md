# When divisors of R − 1 or R + 1 can supply a label

20 December 2026 · Working proof, independently checked in parts · No novelty claim

**Result.** Consider $p=170R-1$ with $R\equiv1\pmod4$ and $1<p\le X$. Neither $p$ nor $R$ has to be prime. Call a pair of positive integers $f,Q\equiv3\pmod4$ a hit when

$$
N=(p+f)/4,\quad M=(pQ+1)/4,\quad H=(fQ-1)/4,\quad H\mid N^2.
$$

A hit gives denominators $N,NM/H,pM$ because $M=QN-H$. Fix $0<\delta<1$. Among these inputs with **no hit at first label 171**, at most

$$
O_\epsilon\left((X^{0.9997}+X^{1-\delta})X^\epsilon\right)
$$

admit a hit with **either** label at least $X^\delta$ dividing $R-1$ or $R+1$. The exclusion of 171 is needed only for the first-label argument. The count is unconditional, has a power saving for $\epsilon<\min(0.0003,\delta)$, and is deliberately conservative. It gives no useful numerical cutoff here. The proof treats $R=1$ separately as a single input.

This bounds the reach of a proposed method. Small labels can still succeed. It gives no upper bound on exceptions to Erdős–Straus, and the exceptional set above might contain every member of a sufficiently sparse subfamily.

## 1. Counting first labels

If a label divides $R-1$ or $R+1$, it divides $p-A$ for $A=169$ or $-171$, respectively. Keep the stronger divisibility when treating exceptional cases. Write

$$
H=g a^2,\qquad N=gac,\qquad Y=N^2/H=g c^2
$$

by taking $g$ to be the squarefree part of $H$. The letters $a,c$ in this note need not be coprime. The identities are

$$
fQ=4ga^2+1,\qquad p+f=4gac,\qquad pQ+1=4ga(cQ-a).
$$

In dyadic ranges write $B\le f<2B$. We have $f\ll X$, hence $gac\ll X$. Since $4ga^2\equiv-1\pmod f$ and $4gac\equiv A\pmod f$, we have $f\mid c+Aa$. In the estimates below we suppress factors $X^{o(1)}$ due to logarithms and the elementary divisor bound for integers of size $X^{O(1)}$.

- For $g\le G$, choose $g$ and $u=\min(a,c)\ll\sqrt{X/g}$. If $u=a$, enumerate $f\mid4ga^2+1$, then $c\equiv-Aa\pmod f$. If $u=c$, enumerate $f\mid4gc^2+A^2$ by squaring the same congruence and using $4ga^2\equiv-1$. There are at most $|A|$ residue classes for $a$, even if $A$ is not invertible. For each divisor the larger variable therefore has $O(1+X/(guB))$ choices. Thus the count is $\ll\sqrt{GX}+X/B$ up to the suppressed factors.
- For $g>G$, choose $a,c$ with $ac\ll X/G$. If $c+Aa\ne0$, enumerate its divisors $f$. Since $a$ is a unit modulo $f$, the first identity fixes $g$ modulo $f$. Summing $O(1+X/(acB))$ costs $\ll X/G+X/B$.
- If $c+Aa=0$, then $A=-171$ and $p+171=f(171Q-1)$. This gives a hit at $(171,Q)$ because $(171Q-1)/4$ divides $(p+171)/4$.

Take $G=X^{1/3}$. The resulting first-label estimate is $\ll X^{2/3}+X/B$ outside the stated transfer.

**Why the transfer matters.** Take $f=23+84k$, $Q=511$, $R=514f-1$ and $p=87380f-171$ for $k\ge0$. Then $p\equiv289\pmod{840}$, $f\mid R+1$, $N=171H$, and $f$ grows linearly with $p$. Thus without the exception the proposed power saving fails even in this residue class. This example uses integer inputs and does not impose primality of $R$.

## 2. Three bounds for second labels

For a fixed $Q$, replace $H$ by the smaller of $H$ and $M^2/H$. The second is integral since $M=QN-H$, and it is $-1/4$ modulo $Q$ since $4M\equiv1$ and $4H\equiv-1$. The corresponding $f=(4H+1)/Q$ is again 3 modulo 4 and gives a hit by $H\mid M^2$ and $\gcd(H,Q)=1$. Now $H\le M$ gives $f\le p+2/Q$, hence $f\le p$. This swap is used only for a restriction on $Q$.

Write $B\le Q<2B$, $p=LQ+A$ with $0<L\ll X/B$. As above $gac\ll X$. Here are three bounds with the same convention on suppressed factors.

1. For $g\le G$ and $f\le F$, choose $g,a$ with $ga^2\ll FB$. Then $Q\mid4ga^2+1$ fixes $f$ and $4gac\equiv f+A\pmod Q$ fixes $c$ modulo $Q$. Summing $1+O(X/(gaB))$ gives **$\sqrt{GFB}+X/B$**.
2. For $g>G$, choose $a,c$ with $ac\ll X/G$ and then $Q$. The equation $4ga(cQ-a)\equiv1+AQ\pmod{Q^2}$ determines $g$ modulo $Q^2$. The coefficient is a unit since $Q$ is odd and coprime to $a$. Summing $1+O(X/(acB^2))$ gives **$XB/G+X/B$**.
3. Alternatively choose $a,c$ and $L$. Then

$$
(cf-aL)(cQ-a)=a^2L+acA+c^2.
$$

If the right side is nonzero its divisors determine the two labels and hence $p$, costing **$X^2/(GB)$** in all. If it vanishes, $cQ-a>0$, so $cf=aL$ and $f^2+Af+L=0$. This forces $A=-171$ and $L=f(171-f)$. Since $Q\mid R+1$, $L=170k$ with $k=(R+1)/Q$. For $0<f<171$, $f\equiv3\pmod4$, the only $(f,k)$ are $(35,28)$ and $(51,36)$. Both contradict $R+1\equiv2\pmod4$. The verifier exhibits hits for both templates when this last hypothesis is dropped.

## 3. A short interval estimate for a square modulus

For large $Q$, a unit $D$ modulo $Q^2$ and any interval of length $J=Q^{1/40}$, the number of integer pairs satisfying

$$
1\le g\le Q^{1.02},\quad w\text{ in the interval},\quad gw^2\equiv D\pmod{Q^2}
$$

is $Q^{o(1)}$ uniformly in the interval and $D$. Here is a direct determinant proof. This distinction matters because the squarefree-modulus hypothesis in [Pierce, Theorem 4](https://services.math.duke.edu/~pierce/papers/Pierce_class_numbers.pdf#page=2) does not apply to $Q^2$.

Write $w=w_0+z$ with $w_0$ integral and $0\le z\le J$ by rounding the left endpoint up. Each $w$ is a unit and determines at most one $g$. On ten distinct solutions take the ten columns $z^i,gz^i$ for $0\le i\le4$. In descending order $i=2,1,0$, replace $gz^{i+2}$ by $z^i(g(w_0+z)^2-D)$ using the lower columns. Three columns are now divisible by $Q^2$. The original determinant has absolute value at most

$$
10! Q^{5(1.02)}J^{20}=10!Q^{5.6}< Q^6
$$

for large $Q$. Thus every such minor vanishes. If there are at least ten points, the entire matrix has rank at most nine. Taking minors of independent rows gives one relation $gS(z)=P(z)$ on all the points, with integer polynomials of degree at most four and coefficients $Q^{O(1)}$. Neither polynomial is zero, by distinctness of the $z$ and positivity of $g$.

Cancel a common polynomial factor, discarding at most four roots. Coefficients stay polynomially bounded since an integral factor has bounded leading coefficient and its roots satisfy the original Cauchy bound. If the reduced $S$ is nonconstant, $S(z)$ divides the nonzero integer resultant of the reduced pair, by the integral Bézout identity. This gives $Q^{o(1)}$ possible values and at most four arguments for each.

Otherwise $g$ is a rational polynomial of degree $d\le4$. With fewer than $d+3$ remaining points the bound already holds. Interpolate on $d+1$ points, writing $g=U(z)/V$ with integral coefficients and nonzero integer $V$. Cramer's rule bounds the nonzero leading coefficient by $|U_d|\ll Q^{1.02}J^{10}$. On $d+3$ points the polynomial

$$
U(z)(w_0+z)^2-VD
$$

vanishes modulo $Q^2$. Multiplying the evaluation system by the adjugate of its Vandermonde matrix gives $Q^2\mid U_d\prod_{i<j}(z_j-z_i)$. This integer is nonzero and has size $O(Q^{1.02}J^{10+21})=o(Q^2)$, a contradiction. No division modulo a composite number is used.

## 4. Completing the second-label estimate

Use the three bounds of §2 in the following order.

- $B<X^{0.499}$. Use bounds 1 and 2 with $F=X$ and $G=X^{0.5}$. The exponents apart from $X/B$ are at most $0.9995$ and $0.999$.
- In all remaining ranges, handle $f\le X^{0.999}$ by bounds 1 and 3 with $G=X^{1.0003}/B$. This gives $X^{0.99965}+X^{0.9997}+X/B$.
- For $X^{0.499}\le B\le X^{0.501}$ and $f>X^{0.999}$ discard $g\le X^{0.496}$ by bound 1 with $F=X$, at cost $X^{0.9985}+X/B$. Now
  $Y=gc^2=(p+f)^2/(4(fQ-1))\ll X^{0.502}$.
  Thus $g\le Q^{1.02}$ for large $X$, and $c\ll X^{0.003}$. The last identity in §1 gives
  $g(2a-cQ)^2\equiv-1-AQ\pmod{Q^2}$ and $|2a-cQ|\le cQ$.
  For fixed $Q,c$, partition this last interval into $O(cQ^{1-1/40})$ short intervals. Each pair $g,w$ determines $a$ and then $p$. Summing §3 costs at most $X^{2(0.501)+0.006-0.499/40+o(1)}=X^{0.995525+o(1)}$.
- For $B>X^{0.501}$ and $f>X^{0.999}$, we have $Y\ll X^{1.001}/B$, $L\ll X/B$. Write $b=Y-L$ and $U=(p+f)/2-YQ$. Then
  $U^2=Y(bQ^2-AQ-1)$.
  Negative $b$ is impossible for large $Q$. If $b=0$, the integer $-AQ-1$ has the same squarefree part as $Y=L$ and is positive. This gives $O(\sqrt B)$ possibilities for $Q$ per $L$, hence $O(X/\sqrt B)$ in all. For $b>0$, put $Yb=ds^2$ with $d$ squarefree. Then

$$
[Y(2bQ-A)]^2-d(2sU)^2=Y^2(A^2+4b)>0.
$$

For fixed $Y,L$, this gives $X^{o(1)}$ choices as shown below, so the total is $\ll X^{2.001}/B^2\le X^{0.999}$ with the suppressed factors.

**Uniform conic count.** In $x^2-dy^2=C>0$ here all quantities have polynomial size in $X$. For $d=1$ factor the left side. Otherwise divide out $r=\gcd(x,y)$ with $r^2\mid C$ and put $m=C/r^2$. For primitive coordinates $(u,v)$ we have $\gcd(v,m)=1$. The residue $u/v\bmod m$ is a square root of $d$. There are at most $4\cdot 2^{\omega(m)}$ such roots by prime-power lifting and squarefreeness of $d$ (take a single class for $m=1$). Within a class the quotient of two positive $u+v\sqrt d$ is an integral-coefficient norm-one unit by rationalization. Distinct such values are separated by a factor at least $2+\sqrt3$ since the half-trace is an integer. Both embeddings have polynomial size and their product is at least one. Hence there are $O(\log X)$ choices per class after choosing the sign. Each $x$ fixes $Q$ here.

Summing over dyadic intervals for labels at least $X^\delta$ proves the stated result.

## 5. Application to the two class-289 progressions

The [15 December checkpoint](../research-2026-12-15/README.md) asked whether divisors of $R\pm1$ that fail as first labels could always succeed as second labels. On each of its two progressions let $p=P+Tj$ with the same $P,T$ as in [the original test](../research-2026-12-15/partial_split.py), function `neighbors`. The [new checker](verify.py) computes the CRT constants from the original bases, verifies $p\equiv289\pmod{840}$, and recovers the 47 primitive-pair checks, eight small-label checks and 55 distinct linear forms. In particular it includes $p,R,(R-1)/132,(R+1)/2$.

**Unconditional consequence for primes.** For sufficiently large $X$, on *each* progression there are $\gg X/(\log X)^3$ primes $X/2<p\le X$ for which every successful use of a divisor of $R\pm1$ either

- uses 3 or 11 as that label, or
- has first label $f$ with $p+171=f(171Q-1)$, hence also has a hit at $(171,Q)$.

In particular, on those inputs the proposed moving rule adds no coverage beyond testing 3 and 11 in both positions and 171 in the first. This conclusion does not require $R$ prime.

**Proof.** Sieve the two forms $(R-1)/132,(R+1)/2$ along the prime values of $p$. For a sufficiently small fixed $\delta>0$ there are $\gg X/(\log X)^3$ such primes with both forms free of prime factors below $X^\delta$. Here are details of the sieve justification. The same argument works for any fixed subset of $k$ of the other 54 linear forms, giving a lower bound $\gg X/(\log X)^{k+1}$.

Absorb the finitely many primes dividing the slopes or pairwise determinants, and primes $\le 55$, into the progression by fixing a common avoiding residue for $j$ at each. Existence follows from the checks below and the degree bound. Write the refined prime progression as $p\equiv b\pmod W$, with $W$ fixed and $(b,W)=1$. For any other prime $\ell$, the $k$ forms exclude $k$ distinct reduced residues for $p$ modulo $\ell$. On squarefree $d$ supported there the sieve density is $k^{\omega(d)}/\varphi(d)$. The main term before sieving is $(\operatorname{li}(X)-\operatorname{li}(X/2))/\varphi(W)$. The sieve product is comparable to $(\log z)^{-k}$ at $z=X^\delta$ by Mertens' theorem, with the corresponding dimension-$k$ bound on subinterval products.

Take level $D=X^{1/3}$. The sum of absolute errors is bounded by $\sum_{d\le D} k^{\omega(d)}E(Wd)$, with $E$ the maximal prime-count error in reduced classes on this interval. Bombieri–Vinogradov gives $\sum E(Wd)\ll_A X/(\log X)^A$ for any fixed $A$. Cauchy–Schwarz absorbs the weights since $E(Wd)\ll X/d$ here and $\sum_{d\le D} k^{2\omega(d)}/d\ll (\log X)^{k^2}$ on squarefree $d$. The fundamental lemma gives the stated lower bound when $\log D/\log z$ is sufficiently large in terms of the fixed forms. See [Kevin Ford, *Sieve Methods*, Theorems 3.4 and 3.6](https://ford126.web.illinois.edu/sieve2023.pdf).

Any divisor congruent to 3 modulo 4 of $R-1$ or $R+1$ below $X^\delta$ now divides 132 or 2, leaving only 3 and 11. Apply §§1–4 to remove inputs with a large second label or a large first label **outside the exact transfer**. The power-saving error is smaller than the sieve lower bound. This argument discards only nontransfer witnesses in §1, even on inputs with other hits at 171.

**A stronger restriction on a smaller set.** Sieve the two neighbor forms together with the residual forms for the five small positions. There are only six distinct forms because $(p+171)/340=(R+1)/2$. Thus on $\gg X/(\log X)^7$ primes the same conclusion holds with an extra restriction. A hit in any of these five small positions requires a genuine split of the corresponding residual linear form into at least two prime factors counted with multiplicity, each at least $X^\delta$. Indeed if $W_q=(p+q)/4$ or $(qp+1)/4$ is $hV$ with $V$ prime, the only possible $H$ are $dV^i$ with $d\mid h^2$, $0\le i\le2$. The small-position checks exclude all of them by $q\nmid4H+1$. The sieved residual $V$ grows with $X$. A split is necessary here, and may still fail to give a solution.

Even with just the original two forms sieved, an exact transfer from $f\mid R+1$ forces a split. The identity gives $(R+1)/2=f\cdot((171Q-1)/340)$. The second factor is integral since $f$ is odd and divides $R+1$. Both factors exceed one since $f,Q\ge3$.

### Conditional conclusions and the six second-label checks

Assume the 55 linear forms are simultaneously prime. For either position the small labels already miss. Every other candidate is $e(R-\varepsilon)/h$ where $(\varepsilon,h)=(1,132)$ or $(-1,2)$ and $e$ is an odd divisor of $h$. These labels are proportional to $p$.

1. **A quantitative linear hypothesis suffices.** If on either progression the number of such simultaneous values in $(X/2,X]$ is $\gg X/(\log X)^{55}$ for arbitrarily large $X$, §§1–4 show infinitely many simultaneous misses in both positions. This uses no quadratic prime-values conjecture. The qualitative assertion of infinitely many prime tuples alone supplies no such lower bound.
2. **Separate direct test under Schinzel's hypothesis H.** For each eligible $Q$, set $L=170h/e$, $A=170\varepsilon-1$. The quadratic $4M=LQ^2+AQ+1$ has discriminant $\Delta=A^2-4L$. Let $m$ be the gcd of the coefficients of $M$ in $j$.

| $p\bmod71$ | $\varepsilon$ | $e$ | $L$ | $\Delta$ | $m$ |
|---|---:|---:|---:|---:|---:|
|46|1|3|7480|−1359|1|
|46|1|11|2040|20401|15|
|46|−1|1|340|27881|49|
|17|1|1|22440|−61199|1421|
|17|1|33|680|25841|1|
|17|−1|1|340|27881|98|

None of these discriminants is a square. The 55 linears plus three primitive quadratics per progression have positive leading coefficients and total degree 61. The [exact output](verify.log) gives a common avoiding residue for each prime through 61. Above 61 a nonzero polynomial of degree at most 61 cannot vanish everywhere, and primitivity keeps the product nonzero modulo every prime. Thus the joint system is locally admissible.

Under hypothesis H take arbitrarily large simultaneous prime values including $V=M/m$. Then $H=dV^i$, $d\mid m^2$, $0\le i\le2$. As $4mV\equiv1\pmod Q$, the condition $Q\mid4H+1$ forces $Q\mid4d+(4m)^i$, a positive integer at most $20m^2$. This excludes all sufficiently large candidate second labels. The large first labels are excluded by the [checkpoint's elementary bound](../research-2026-12-15/initial-condition.md) with $n=L+1$. Its exceptional case $AQ=-n$ is impossible by sign for $A=169$ and by $171\nmid341$ for $A=-171$. These statements concern the restricted rule alone.

## 6. Can a common divisor force a hit?

Switch to **coprime** positive $a,c$. For prime $p\equiv1\pmod4$ and $p\nmid c$, the primitive criterion asks for $f>0$ with

$$
f\mid ap+c,\qquad f\equiv-p\pmod{4ac}.
$$

To see sufficiency, put $S=(p+f)/(4ac)$ and $H=Sa^2$. Then $N=Sac$, so $H\mid N^2$. Also $c(4H+1)=a(p+f)+c$ is divisible by $f$, and $\gcd(c,f)=1$ since any common prime would divide $ap$ and hence equal $p$. Thus $Q=(4H+1)/f$ is a valid second label.

Suppose we insist that $f$ also divide $cp+a$. Then $a$ is a unit modulo $f$ since $f\mid ap+c$ and $\gcd(a,c)=1$. Consequently

$$
cp+a\equiv a(1-p^2)\pmod f,\qquad
f\mid cp+a\iff f\mid p^2-1.
$$

In particular the common-divisor condition itself implies $\gcd(p,f)=\gcd(c,f)=1$. It can work, for instance $(p,a,c,f)=(337,1,5,3)$ gives $Q=23$.

**Counterexample to the common-divisor requirement.** Take the prime $p=1{,}466{,}929=170\cdot8629-1$, with $R=8629$ prime. It is 289 modulo 840 and 69 modulo 71, outside the two narrower progressions. There are 48 divisors $f\equiv3\pmod4$ of $p^2-1$. Over all of them the checker enumerates all 2,586 pairs $(f,H)$ with $H\mid((p+f)/4)^2$. None has $f\mid4H+1$. This includes $f>p$, so no orientation cutoff is needed. Yet $a=3,c=115$ give $(f,Q)=(11,3479)$ and the three fractions check exactly. Thus a common divisor cannot suffice across the full 289 family.

### How large can the shared part be?

There is a counting obstruction even if we allow a small unshared factor. For any hit at $1<p\le X$, $p\equiv1\pmod4$, put

$$
u=\gcd(f,p^2-1),\qquad v=f/u.
$$

For $1\le V\le X$ and $B\ge1$, the number of such inputs with **some** hit having $u\ge B$, $v\le V$ and $f\nmid p+1$ is

$$
\ll_\epsilon \big((XV)^{2/3}+XV/B\big)X^\epsilon .
$$

There is no restriction on the orientation. In particular for $V=X^\eta$ and $B=X^\delta$ this saves a power when $0\le\eta<\min(\delta,1/2)$. The excluded case is impossible for $p=170R-1$ when $R$ is prime and $R\equiv1\pmod4$, since all odd prime factors of $170R$ are then 1 modulo 4.

**Proof.** Return to the squarefree decomposition in §1. From $16HY=(p+f)^2$, $4H\equiv-1\pmod u$ and $p^2\equiv1\pmod u$, we obtain $4Y+1=uQ'$ with $Q'$ a positive integer. In the fully shared case $u=f$, both $Q,Q'$ are 3 modulo 4, so $p+f\ge3f-1$ and $f\le(p+1)/2$.

More generally $f\ll XV$. It suffices to check $f>p$. Then $4H\ge fQ/2$ and $4Y\ge uQ'/2$ since $4Y+1\ge5$. Their product is $(p+f)^2<4f^2$, so $QQ'<16v$. On expanding the product we get

$$
u(QQ'-v)=2p+Q+Q'/v+(p^2-1)/f.
$$

The right side is positive and $O(X)$ since $v\le X$. The parenthesized integer is at least one, giving the claimed bound.

Put $Z=XV$, so $gac\ll Z$. Modulo $u$, the identities of §1 give $c\equiv-pa$, $c^2\equiv a^2$ and $4gc^2\equiv-1$. For $g\le G$, choose $g$ and $t=\min(a,c)\ll\sqrt{Z/g}$. Enumerate $u\mid4gt^2+1$. The other variable is congruent to $t$ times a square root of 1 modulo $u$ since $t$ is a unit. There are at most $2^{\omega(u)}$ such roots because $u$ is odd. This costs $\ll(\sqrt{GZ}+Z/B)X^{o(1)}$ by summing $1+Z/(gtB)$.

For $g>G$, choose $a,c$ with $ac\ll Z/G$. If $a=c$, then $N=H$ and $p+1=f(Q-1)$, excluded. Otherwise enumerate $u\mid |c^2-a^2|$, then $g$ in the single class $4ga^2\equiv-1\pmod u$. This costs $\ll(Z/G+Z/B)X^{o(1)}$. In both counts, after fixing $g,a,c$, enumerate $f\mid4ga^2+1$ to recover $p$. Taking $G=Z^{1/3}$ proves the estimate.

## Reproduction and next question

From the repository root in Bash or Zsh with Python 3.10+ and SymPy, run

```sh
set -eu -o pipefail
python3 -B erdos-straus/neighbor-labels/verify.py | cmp - erdos-straus/neighbor-labels/verify.log
```

The replay checks the finite arithmetic, inconsistent local systems as negative controls, the exceptional templates, conic identities and exponent comparisons. It does not prove the asymptotic estimates or any prime-values conjecture. This note has not been formalized in Lean.

**Decision.** Stop treating $R\pm1$ or the shared part alone as a guaranteed source of labels. The pointwise gap is forcing an admissible divisor from the input alone. Next, allow the quotient $f/\gcd(f,p^2-1)$ to be 1 or a prime power. Test whether any prime in the 289 family defeats this relaxation. For a definitive negative example enumerate all first labels via the two orientations of the denominators, or prove a cutoff that preserves this restriction. The swap in §2 can change $f$, so searching only $f\le p$ cannot certify failure.
