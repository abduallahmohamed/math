# Many small prime shifts for almost all inputs

Research draft · 13 December 2026 · Natural logarithms throughout

**Status.** This is a proposed unconditional argument, pending expert review. It does not rely on the finite sweep, Dickson’s conjecture or an assumption that the shifts are independent for actual integers. No claim of priority or formal verification is made.

## Statement

Write T = log X, L = log T and Q = T<sup>0.63</sup>. For all sufficiently large X, apart from at most

**X exp(−T<sup>0.58</sup>)**

integers n ≤ X with n ≥ 2 and n ≡ 1 mod 4, each such n has at least ⌊T<sup>0.58</sup>⌋ distinct primes q satisfying

- Q/2 &lt; q ≤ Q and q ≡ 3 mod 4,
- (n+q)/4 is a denominator of an explicit representation of 4/n by three positive unit fractions.

In particular this bounds exceptions among primes congruent to 1 modulo 24. For n &gt; Q these witnesses give different unordered triples, since the other two denominators are multiples of n. The upper bound on the number of exceptions tends to infinity. Its proportion tends to zero even among the eligible primes. The shifts and exceptional set may depend on X. It supplies neither a threshold for computation nor a solution for every n.

## 1. From a signed product to an identity

Let q be as above. Suppose distinct odd primes r dividing n+q, all greater than Q, can be assigned exponents −1, 0 or 1 with product r<sup>ε</sup> over these factors equal to −1 modulo q. Call the products on the positive and negative sides A and B, using 1 for an empty product. Then AB divides (n+q)/4, and q divides A+B. Define C=(A+B)/q and D=(n+q)/(4AB). Direct addition gives

**4/n = 1/(ABD) + 1/(nBCD) + 1/(nACD).**

Indeed 4ABCD = nC+A+B. Here ABD = (n+q)/4. This is the first identity family (F1) in the local notes. The signed factors must come from available prime occurrences. Membership in the subgroup they generate alone would be insufficient.

## 2. Uniform group calculation

Let G be the units modulo an odd q ≥ 3, g its order, and b the number of elements squaring to 1. For h ≥ 1 independent uniform draws in G let Z count nonzero signed exponent vectors in {−1,0,1}<sup>h</sup> giving product −1. Put D₀ = 3<sup>h</sup>−1. Then

- E Z = D₀/g,
- Var Z ≤ 2D₀/g + 5<sup>h</sup>b/g²,
- P(Z=0) ≤ 2g/D₀ + 5<sup>h</sup>b/D₀².

Every nonzero vector has a coordinate ±1, so its product is uniform. A pair with different supports has a two-column minor of determinant ±1. Use a coordinate from the support difference and any coordinate of the other vector. Conditioning on the rest gives two independent uniform products. Equal or opposite vectors contribute at most 2D₀/g in total. For equal supports with vectors neither equal nor opposite, two columns have determinant ±2. After sign changes the two-coordinate map is (u,v) ↦ (uv,u/v), with kernel of order b. Hence each joint probability is at most b/g². There are at most 5<sup>h</sup> ordered pairs of equal support, with one zero-zero option or four sign choices at each coordinate. Dropping the negative terms in these covariances proves the variance bound. The last inequality follows from Chebyshev.

For prime q, b=2. For odd composite q, b=2<sup>ω(q)</sup>, where ω counts distinct prime divisors, by the Chinese remainder theorem. The determinant-two term matters even for small groups.

## 3. Transferring the divisibility events

Let S be the set of primes q in the statement and k=|S|. The prime number theorem in the two odd progressions modulo 4 gives k ∼ Q/(4 log Q). Put

- y = exp(T<sup>0.0005</sup>),
- z = X<sup>1/(1000 k L)</sup>,
- m = ⌈40 k L⌉.

Eventually Q &lt; y &lt; z. For a uniform integer n from 1 to ⌊X⌋, let U consist of the labels (r,q) with prime y &lt; r ≤ z, q in S and r dividing n+q. At most one q is possible per r. We count over all n here. Only the final implication in section 1 needs n ≡ 1 mod 4.

Make a comparison set V by choosing independently for each r one label (r,q) with probability 1/r for each q, and none with probability 1−k/r. A prescribed subset J with no repeated r occurs in U with probability ∏(1/r) + O(1/X), by a single residue class modulo the product of the distinct r. In V its probability is exactly the product. Incompatible subsets have probability zero in both.

**Uniform transfer estimate.** For any event on label sets, its two probabilities differ by O(exp(−2kL)). To see this let f denote its indicator. Write the inclusion-exclusion coefficients

c(J) = ∑<sub>B⊆J</sub> (−1)<sup>|J|−|B|</sup> f(B).

The sum of c(J) for J⊆U equals f(U), and |c(J)| ≤ 2<sup>|J|</sup>. Keep terms of size below m. On a set of size t≥m the absolute error is at most

1 + ∑<sub>j&lt;m</sub> 2<sup>j</sup> binom(t,j) ≤ 3<sup>m</sup> binom(t,m),

since binom(t,j) ≤ binom(t,m) binom(m,j). For t&lt;m there is no error. In either model, writing λ = k∑<sub>y&lt;r≤z</sub> 1/r ≤ kL for sufficiently large X, the expected value of binom(t,m) is at most

λ<sup>m</sup>/m! + O((kz)<sup>m</sup>/X).

This follows by summing inclusion probabilities, and the bound on λ follows from the harmonic sum over primes in section 4. The expectations of the two truncated sums differ by O(m(2kz)<sup>m</sup>/X). Now m log z = (0.04+o(1))T and m log(3k) = o(T). Thus the errors with denominator X are at most X<sup>−0.9</sup> eventually. The other term is bounded by (3e/40)<sup>m</sup>. These estimates prove the transfer, and also give P(|V|≥m) ≪ exp(−2kL).

**Why independence across shifts can now be used.** Replace the labels by independent Poisson counts W<sub>r,q</sub> with means 1/r. Interpret repeated occurrences as separate factors for this artificial model only. Define a successful shift by the signed product condition, counting each occurrence at most once. On an exact configuration permitted by V with fewer than m labels, the categorical probability divided by its Poisson probability is at most exp(km/y). For an unoccupied r use 1−k/r ≤ exp(−k/r). For one occupied label the ratio is exp(k/r). Since km/y tends to zero, for the event F of too few successful shifts,

**P(U in F) ≤ (1+o(1)) P(W in F) + O(exp(−2kL)).**

The comparison is one-sided. In the actual set U every r occurs at most once. No independence assumption was imposed on the shifts of n.

## 4. Uniform residues from prime factors

For fixed q in S and a unit a modulo q, the Poisson count of draws in residue a has mean

∑<sub>y&lt;r≤z, r prime, r≡a mod q</sub> 1/r = (log log z − log log y)/φ(q) + o(1/Q),

uniformly in q and a. Use the [Siegel–Walfisz theorem, p. 19](https://www.rnta.eu/Nesin2017/PV-lecture1.pdf#page=19) and partial summation. In detail, q≤(log u)<sup>1261</sup> throughout y≤u≤z, with 1261 fixed. Removing prime powers from the weighted prime sum costs O(√u log²u). Partial summation against 1/(u log u) gives the main integral and an error O(exp(−c√(log y))) for some c&gt;0, after decreasing c to absorb polynomial factors. This is o(1/Q). The same argument with modulus 1 gives the total prime harmonic sum above. The constant and onset of the estimate need not be effective.

Here log log z − log log y = (1−0.63−0.0005)L + O(log L) = 0.3695L + O(log L). Each residue mean therefore exceeds 0.369L/φ(q) eventually. By independently retaining a suitable fraction of the draws of each residue we obtain independent Poisson counts with this latter common mean. Equivalently, each shift receives Poisson(0.369L) draws, independently across shifts, uniform in the units given their number. A success persists on restoring discarded draws.

## 5. Counting successful prime shifts

Use h=⌈0.574L⌉. In the thinned model the probability of exactly h draws at a shift is, by Stirling’s formula,

exp(−(I+o(1))L), where I = 0.574 log(0.574/0.369) − 0.574 + 0.369 = 0.0486119998… .

Conditional on h draws, the failure bound in section 2 tends uniformly to zero, since 0.574 log 3 = 0.63060345… &gt; 0.63, g ≤ T<sup>0.63</sup> and b=2. Consequently each shift succeeds with probability at least T<sup>−0.049</sup> for all sufficiently large X. These events are independent in the thinned model. Their expected count is at least

k T<sup>−0.049</sup> ≫ T<sup>0.581</sup>/L.

This dominates T<sup>0.58</sup> by a factor tending to infinity. The Chernoff lower-tail bound gives probability at most exp(−k T<sup>−0.049</sup>/8) of fewer than ⌊T<sup>0.58</sup>⌋ successes. The bound also holds before thinning. The two error terms from section 3 and the last probability sum to at most exp(−T<sup>0.58</sup>) for sufficiently large X. Multiply by ⌊X⌋ and apply section 1. This proves the proposed statement.

## 6. Another choice of parameters

If a smaller maximum shift matters, set Q=T<sup>1/2</sup>, y=exp(T<sup>0.01</sup>) and now include **all** q ≡ 3 mod 4 in (Q/2,Q]. Retain z,m as in section 3 with this new k. The proof still applies. Thin to mean 0.48L and order the retained occurrences uniformly at random conditional on their number, then use the first ⌈0.47L⌉ draws if available. The chance of too few draws is exp(−Ω(L)) by the Poisson lower tail. Here 0.47 log 3 &gt; 1/2, and b ≤ C<sub>ε</sub> q<sup>ε</sup> for every ε&gt;0 by splitting prime divisors at 2<sup>1/ε</sup>. Hence the per-shift failure probability is exp(−Ω(L)). Multiplying over k ∼ Q/8 shifts and using section 3 yields at most X exp(−c√T L) exceptions to the existence of at least one such shift, for some c&gt;0.

## 7. A parameter check for the prime-shift version

The same draft argument gives a slightly larger exponent for a slightly larger shift interval. This remains an almost-all estimate. Put

    α=0.634815, β=0.000001, a=0.365183, b=0.577834.

Replace Q by T to the power α and y by exp(T to the power β), keeping the prime shifts and the definitions of z and m from section 3. The transfer estimates are unchanged. Indeed kL has order T to the power α, m log z is still (0.04+o(1))T, m log(3k)=o(T), and km/y tends to zero. In section 4 use the fixed exponent 634816 in the Siegel–Walfisz range, since 634816β exceeds α. The error after partial summation still decays faster than every fixed inverse power of T. The main term has coefficient 1−α−β=0.365184 above a, so the thinned Poisson mean aL is available eventually.

Take h=⌈bL⌉. Here b log 3 exceeds 0.63481553, so the conditional group failure probability tends to zero. The cost I=b log(b/a)−b+a is strictly below 0.052511. Each shift therefore has success probability at least T to the power −0.052511 eventually. The mean is bounded below by a positive constant times T to the power 0.582304 divided by L. This exceeds T to the power **0.5823** by a factor tending to infinity. The Chernoff and transfer estimates give the prime-shift statement with 0.5823 in both places in the conclusion and α in the interval definition. The original 0.63 interval is a separate statement.

The function margins in first_pair.py verifies the two logarithm inequalities with rational bounds from the positive series for log x in powers of (x−1)/(x+1). This checks the margins, leaving the same analytic assumptions and review status as the draft. The exception bound still tends to infinity. In particular multiplying observed survival rates from a selected finite tail cannot prove a statement about the final individual prime.

## Scope and related work

The argument exploits a growing interval of prescribed denominators and uses only the first identity family. The general exceptional-set problem allows all denominators. An improvement to that unrestricted problem is not claimed. See [Elsholtz and Tao on Type I and Type II solutions](https://arxiv.org/abs/1107.1010), [Dahan on search depth](https://arxiv.org/abs/2608.24035), [Hughes on fixed shifts](https://mathdiscoveries.org/results/erdos-straus-type-ii), and [work on fixed-shift failures](https://hexagonmath.org/pdf/2612.00589v2). The unrestricted hypotheses and the types of allowed witnesses differ. [Trybushnyi v2](https://arxiv.org/abs/2611.14167) reports a Lean-verified 3/4 exponent for the unrestricted exceptional set. That estimate counts inputs without any decomposition. This draft counts inputs lacking a specified multiplicity of small prime shifts. A full priority check remains open.

The square-root and 0.63 conclusions are asymptotic. Neither substitutes numerical values at X=10¹¹. The finite search allows two other families, composite shifts and preliminary checks. Its measured maximum is a separate result.
