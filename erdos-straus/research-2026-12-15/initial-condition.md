# Initial conditions and finite descent

**Current question.** Can a deterministic start and rule force a zero before the legal moves run out? Preserve this question across check-ins. The section “Strict descent from a fixed start” in duality.md proves conditional coverage using slopes 1 and 2 before the final step. The later divisor-density calculation is parked. The equations here concern family 2 only. No universal existence proof is established.

For a prime p≡1 modulo 24 and positive d,Q≡3 modulo 4 put N=(p+d)/4, M=(pQ+1)/4, H=(dQ−1)/4 and e=N² mod H. Subtract 4r(1,t) with r a prime dividing both N and M, keeping both labels positive. The target is e=0, giving denominators (N,NM/H,pM). At p=73 the one-step example (27,23) to (7,3) uses r=5,t=1 and has errors 5,0. At p=97 the state (23,567) admits two decreasing moves using r=5. Slope 28 wins at (3,7), while slope 27 reaches (3,27) with error 5 and no legal move.

## One fixed sequence before choosing an exit

Allow any positive integer slope on the intermediate moves too. This changes the earlier restriction. Here is a single sequence specified by p alone, independent of any target or guessed prime.

Write x for the first label, V=Q−x and F(x)=((p+x)²+4)/(4x)−x. Then H>N² exactly for V>F(x). Compute the following table in increasing order x=7,15,…,3p−4. Set n=(p+x)/4 and let u be its odd part. For x=7 choose the least integer V strictly above F(3) in the class

    V ≡ p−p⁻¹ modulo 8u.

At later x choose the least representative at least as large as the preceding V. The inverse exists because n≤p−1. Since p²≡1 modulo 8, V is divisible by 8. The two labels are 7 modulo 8, so 2 divides both shifted numbers. Also u divides M since p(x+V)+1≡0 modulo u. Starting at the last row, run down the table. A step to the previous row uses r=2 and t=1+(V_x−V_{x−8})/8. Each increase in the construction is less than 8u≤4n, giving t≤(p−1)/2. Summing over even n≤p−1 gives V at the start less than F(3)+p². Every state has H>N² since F decreases. Thus the error is exactly n² and falls on every step.

Suppose a hit exists. Swap the first two denominators if needed to get d<p. As proved in duality.md an odd prime r divides H and N at that hit. Set b=1 if d≡3 modulo 8 and b=2 otherwise. Then x=d+4rb≡7 modulo 8. For b=1 use r≤N, and for b=2 use r≤N/2 since N is even. In both cases x≤p+2d≤3p−4, so this row occurs on the fixed sequence. Here r divides n=N+rb and therefore M. Take b−1 slope-one moves using r. The last slope to the hit is

    t=1+(V_x−(Q−d))/(4r).

It is integral since Q−d≡p−p⁻¹ modulo r and both offsets vanish modulo 4. It is positive since Q−d≤F(d)≤F(3)<V_x. All states before the last move have H>N², so the route has strictly decreasing error through the hit. The sequence alone never reaches zero.

At each row the algorithm can test the one- and two-step exits before committing, then follow the next table step if none succeeds. This eliminates advance selection of a particular row. It still amounts to a finite search. At p=73 the start is (215,2303). After 14 grid moves, (103,1103) goes to (59,1059) and then (15,3), with errors 1936,1089,0. The exact denominators are 22,110,4015. The local replay checked all smaller orientations at p=73,97,241,3049.

## Why restrict the claim about slopes

For this particular table requiring full odd-part sharing, slopes 1 and 2 impose a large size cost. Put j=n/2, w_j=V_x/8. The increments of w are then 0 or 1. For each odd m≤R=floor(p/16), w_j is constant modulo m at multiples of m. Between consecutive such multiples all m increments are identical. On the central interval ceil(p/4)≤j≤floor(3p/8), each interior cut j has some odd m≤R not dividing j for sufficiently large p. Indeed the least common multiple L of these m exceeds p. Each binomial coefficient in row R divides lcm(1,…,R) by prime valuations, so removing powers of two gives L≥2^R/(R(R+1)). The nearest multiples of m on either side of the cut lie within the table. Hence both adjacent increments coincide. Thus w_j=c+aj on this central interval, a=0 or 1. Each such m has a multiple there, so L divides 8pc−p²+1, a nonzero integer since it is 1 modulo p. Consequently the starting offset must grow at least exponentially for this table with restricted slopes. This bound does not apply to paths chosen for an individual row.

**Review decision.** Both independent reviews support the shared sequence and the slope tradeoff. Use the flexible table for testing the exit condition. Retain the earlier restricted construction separately.

**Earlier test, resolved below.** On the fixed path, rule out the possibility that every row lacks a winning exit. At x, put d=x−4rb, u=(p+d)/(4r). A successful last move exists for this r,b exactly when a divisor k of r u² has d dividing 4rk+1, with 0<d<p. This follows by setting H=rk. Seek an implication of failure at x that forces a successful exit farther down the same table. First test a claimed propagation on the complete failed prefixes at 73, 97, 241 and 3049. Stop a proposed rule at the first contradiction. Merely testing the same divisors in another order leaves the gap intact.

Run locally from this directory with nice -n 10 python3 initial_sweep.py and compare with initial_sweep.log.

## An exit test on the actual path

The proposed propagation keeping r fixed fails. At p=241 and r=13, the possible u from 9 down to 5 give d=227,175,123,71,19. All 54 divisors k of the respective 13u² fail. The first two labels share grid row x=279. A later row x=255 succeeds with r=31,d=7,k=4,Q=71. For fixed Q, put d(u)=4ru−p and k(u)=(Qd(u)−1)/(4r) when integral. Then d(u−1)k(u)−d(u)k(u−1)=1. Thus successive candidate factors are coprime. A proof that depends on reusing a common factor between these two numbers cannot work.

### Force a win using several allowed multipliers

Fix a row d<p and an odd prime r dividing N=(p+d)/4 with (r/p)=−1. Write u=N/r, G for the units modulo d, and R(v) for the residues of the divisors of v. Put

    D=R(u),     S={−p,−pr,(−p)⁻¹,(−pr)⁻¹} modulo d.

There is a successful exit using r exactly when D intersects SD. In fact H=rk, k divides r u², and d divides 4rk+1. Such k are either k₀ or rk₀ with k₀ dividing u². The ratios k₀/u run through D/D by prime valuations. Since 4ru≡p modulo d, these are exactly the two targets and their inverses. This tests whether r is shared. It does not require r in the canonical parameter D of the earlier parametrization.

Under failure D is an independent set in the graph with multiplication steps from S. Two ways to bound its size give a joint certificate.

1. Suppose an odd number L of elements of S have product 1. For each starting unit follow that closed walk. At most (L−1)/2 of its L positions can belong to D, counting repetitions. Summing over all starts gives 2L|D|≤φ(d)(L−1) since every position permutes the starts. This argument needs no graph expansion.
2. Suppose d=2ℓ+1 with both d and ℓ odd primes. Let u=wv, X=R(w), Y=R(v), so D=XY even if w and v share factors. Define

       B(X,Y)=min(|X|+|Y|−1, |X∪(−X)|+|Y∪(−Y)|−2).

   Under failure, |D|≥B(X,Y) and |SD|≥B(SX,Y). Indeed neither product stabilizer can contain an element of S. For SD this follows from sD⊆SD by multiplying by the inverse of a putative stabilizer s. By reciprocity (r/d)=(−d/r)=(p/r)=−1, so S contains a square. A stabilizer of order ℓ or 2ℓ would contain it. Only the trivial group and {1,−1} remain. Apply [Kneser's addition theorem](https://arxiv.org/abs/1303.3539) separately to the two products with their own stabilizers. These are precisely the two alternatives in B.

Either B(X,Y)+B(SX,Y)>d−1 or 2L B(X,Y)>(d−1)(L−1) therefore proves an exit at this particular row.

**Actual path.** At p=8377, d=23, r=5 take w=3 and v=140. Here S={9,11,18,21}, and 18³·21⁴≡1 modulo 23. A miss allows at most nine divisor residues by the seven-step walk. The two product lower bounds are 10 and 16, so both certificates succeed. On the fixed path the last two moves go from (63,5878527) to (43,5878507) to (23,7). The slopes are 1 and 293925. The denominators are 2100,769650,122806820.

**Limit of this test.** At p=2689 the only winning rows with d and (d−1)/2 both prime, d<p, and r a shared prime nonsquare are (d,r)=(23,113),(47,19). The winning Q values are 59 and 131. For these rows the shortest odd lengths are 7 and 9. The resulting upper bounds are 9 and 20, whereas the actual divisor sets have only 4 and 9 elements. Maximizing the two product bounds' sum over every split gives 18 and 36, below 22 and 46. Thus even the best such split and shortest odd walk do not guarantee a certificate. This exhausts the stated branch only.

**Decision.** Independent reviews confirmed the exit equivalence, the two stabilizer cases and the odd walk. The additional overlap calculation in exit-graph-notes.md is a side result. The combined-family statistic can win in family 1 alone and cannot establish this path's exit condition. Keep the next check on the path. Test a route for sparse rows where density fails. For instance a single ratio s in S represented by small ordinary integers a/b with ab dividing u forces an exit. Determine whether the forced switch to another prime can be explained by such a ratio under a failure hypothesis covering earlier grid rows. Require an implication before selecting a successful state. Stop any bounded-menu claim at the first counterexample.

Run nice -n 10 python3 exit_graph.py and compare its output with exit_graph.log.

## Shortening the fixed path and using its failed prefix

**Result.** The initial x=3p−4 can always be reduced to the largest grid point at most (9p+2)/5 without losing any winning one- or two-step placement with d<p. This bound is attained. A separate test with seven parameter patterns and four small cases can reduce the start further to p−2 when all its tests fail, while keeping at least one placement for every successful target. This still uses flexible slopes. It does not prove that any successful target exists.

### A sharp bound on the location of the first exit

For a winning placement let r be any shared odd prime, N=ru, H=rk, d=4ru−p, b=1 for odd u and 2 for even u. Then x=d+4rb and k divides ru². We have

    dQ=4rk+1,    pQ=4r(uQ−k)−1,
    x=d+(p+d)b/u,    d=(kp+u)/(uQ−k).

For u≥3b, x<5p/3 because d<p. Otherwise u is 1, 2 or 4. If k does not divide u² in these cases, H=r² times a power of two, impossible since (H/p)=−1 and (2/p)=1. For x>p the equations give

    (u−b)Q < 2k < uQ.

For the first strict inequality use (p−x)Q=4r((u−b)Q−2k)−2 and Q≥3. The second follows from d<p.

For u=1 the only k is 1, with Q≥7 because Q=3 gives d=(p+1)/2≡1 modulo 4. Thus d≤(p+1)/6. At u=2 the choices k=1,2,4 give d≤(p+2)/5,(p+1)/6,(2p+1)/5 respectively, using the same exclusion for k=2. For u=4, check k=1,2,4,8,16 against the strict interval, Q≡3 modulo 4 and 4r(uQ−k)≡Q+1 modulo 24 for odd r. Only (k,Q)=(8,7),(16,15) survive. They give d=(2p+1)/5,(4p+1)/11. Consequently 5x≤9p+2 throughout. At p=97 the target d=39,Q=7 with r=17,u=2,k=4 occurs at x=175, with equality.

**Further conditional bound.** Suppose p+1 has no divisor 3 modulo 4 and neither p+2 nor 2p+1 has a divisor 7 modulo 8. Then x≤7p/5. Indeed u≥5b suffices immediately. The tests exclude u=1,2 by the divisor formulas and d≡7 modulo 8 for even u. At u=3,4,6,8, k must divide u² by the character argument since the factors 2 and 3 are squares modulo p. Testing the strict interval and 4r(uQ−k)≡Q+1 modulo 24 for the odd classes of r leaves only the two u=4 pairs above. The first is excluded, and the second gives x=(23p+3)/22. The three tests alone cannot remove the entire x>p interval. At p=45481 they all fail but x=49303 wins via d=37455,Q=31,r=1481.

### An exact test for the upper part of the path

Call a placement strong here if r divides both H and N²/H, equivalently k divides u². Every target in the smaller orientation has a strong placement by the negative character of H. The upper test enumerates strong placements regardless of the sign of r. Use the coprime parameters

    g=gcd(N,H), A=H/g, C=N/g, D=g²/H=rt, B=M/g, z=B−A.

Here A+B=CQ, H=A²D, pQ+1=4ABD, u=ACt and k=A²t. We have z>0 by 2k<uQ. The condition x>p becomes

    (u−b)z < 2bA.

When u=b, use the four (u,k) choices (1,1),(2,1),(2,2),(2,4). Test d dividing kp+u and recover r=(p+d)/(4u), Q=(4rk+1)/d, checking integrality, primality and all original constraints.

When u>b put m=Ctz. Since u≥b+2, m<2bu/(u−b)≤8. For odd u the upper bound is 3 and m is odd, so m=1. If C is even, z is even and m is a multiple of 4, leaving only C=2,t=1,z=2. Then A is odd by coprimality and Q=A+1 is even, impossible. Hence C and z are odd. A,B have opposite parity, so Q≡7 modulo 8 by pQ+1=4ABD.

For m≤4 use odd z dividing m, odd C dividing m/z, t=m/(Cz), and 2A+z≡7C modulo 8C. For m≥5 the strict inequality gives u<2m/(m−4). The possible even u are 4,6,8 for m=5 and only 4 for m=6,7. This leaves exactly these seven patterns. The column on A gives necessary restrictions, subject also to the equations and u>b.

| C | t | z | A | example p | example r |
|---:|---:|---:|---|---:|---:|
| 1 | 1 | 1 | 3 mod 4 | 433 | 29 |
| 1 | 2 | 1 | 3 mod 4 | 3793 | 127 |
| 1 | 1 | 3 | 2 mod 4 | 34057 | 1109 |
| 3 | 1 | 1 | 10 mod 12 | 8737 | 139 |
| 1 | 4 | 1 | 3 mod 4 | 56209 | 941 |
| 1 | 2 | 3 | 2 | 2617 | 229 |
| 1 | 1 | 7 | 4 | 8929 | 761 |

For an explicit short search, Q divides rtz²+1 because pQ+1=rt(C²Q²−z²). Set v=(rtz²+1)/Q. Then

    v(C²Q²−z²)=pz²+C²Q,    C²Q(Q−1)≤z²(p+1).

For each pattern try only Q≡3 modulo 4 in this bound. Compute A=(CQ−z)/2 and r=(pQ+1)/(4A(A+z)t). Verify the resulting row. This is O(√p) candidate labels plus the four divisor searches, excluding the costs of arithmetic and primality tests. In particular this test does not require finding a successful row beforehand.

**New initial condition.** Take the maximum of p−2 and all winning x in this upper test. Form the same offset recurrence up to that label only. If the upper list is empty, each hit still has a strong placement at x≤p−2. Some other placements of the same hit might be omitted. If the list is nonempty, a win is already certified at its maximum. At p=73 this changes the start from (215,2303) to (103,1103), skipping 14 table moves. At p=1129 and 34537 the upper lists are empty. The comparison checked all strong upper placements and all smaller-orientation targets on 13 chosen inputs against independent divisor enumeration.

### What a failed prefix forces on a sparse row

For this paragraph start with the full path or the sharp cutoff preserving all placements. Suppose every earlier row has missed for all odd primes. At the current placement (d,r), let L be the product of the full powers in N of primes larger than r. A winning H here is coprime to L. Otherwise the same d,Q would have been reached using that larger prime at a strictly earlier x. Thus k divides r(u/L)². In a reduced ratio k=f u a/c with f in {1,r}, gcd(a,c)=1 and ac dividing u, the entire L must divide c. Equivalently write c=Lc' and ac' dividing u/L. This prunes the possibilities using actual prefix failure, even without knowing the successful exit. If only a restricted list of placements has been ruled out, include in L only primes known to have failed earlier. In particular the shortened strong-only test cannot by itself rule out every earlier loose placement.

A fixed menu of small ratios can lose the first hit. At p=1129 all 220 earlier candidate pairs fail, covering 3242 divisors k. The unique first placement x=847,d=695,r=19 needs 8/3 with cost ac=24. At p=34537 the 2877 earlier pairs fail across 42304 divisors. The unique first placement is x=33543,d=33503,Q=47,r=5. Here N=17010, L=7 and the least cost is 1134 from 162/7. In particular only checking the largest prime of N would lose this exit. These examples do not preclude a cheap exit later.

**Review decision.** Independent reviewers agreed on the sharp ceiling and the failure of the bounded first-hit shortcut. One supplied the seven patterns and another the stronger conditional cutoff. Both are retained with their different hypotheses. Lean verifies four inequalities used here, not the full classification or existence.

### The first strong placement can require a split

Assume the upper test failed. At the first strong placement the largest odd prime dividing D is r, since any larger one gives the same hit earlier. With L as above put w=N/(rL). Every larger prime power in N goes wholly into A or wholly into C by N=ACD and gcd(A,C)=1. Hence the exact test for a strong hit with largest such prime r is

    J | L,    gcd(J,L/J)=1,    k | w²,    d | 4rJ²k+1.

Here H=rJ²k. Indeed the exponent in H at each prime above r is zero or twice its exponent in N. At r it lies between 1 and 2v_r(N)−1. These conditions also prove the converse. This k is the old H/r with J² removed. Swapping J with L/J and k with w²/k replaces H by N²/H. At a hit this preserves the congruence precisely when d divides p²−1, since (4H)(4N²/H)≡p² modulo d.

The first strong placements below are unique and each upper list is empty. At p=12577 even a choice between keeping all and dropping all fails. A later hit is still possible.

| p | x | d | Q | r | A | C | D | J | L/J |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|1129|847|695|7|19|8|3|19|1|1|
|2281|839|735|119|13|29|1|26|29|1|
|34537|33543|33503|47|5|162|7|15|1|7|
|12577|11023|10983|7|5|62|19|5|31|19|

Testing the prime powers of d separately loses the common choice. At p=2281, x=2087 is earlier than the first strong hit. Take d=2059=29·71, N=1085=5·7·31 and r=7. Here J=1 or 31 and k=1,5 or 25. Modulo 29 only (1,1) works. Modulo 71 only (31,1) works. Thus even a common k and exact local solvability fail to guarantee an exit.

### Transferring a partial match to a later label

Fix H dividing N² before testing d | 4H+1. Write a for the least positive integer with H | a², so a divides N. For a proper factor f of d dividing 4H+1, this same H gives a hit at f exactly when d/f≡1 modulo 4a. Indeed H divides ((p+f)/4)² exactly when 4a divides p+f, and gcd(f,4a)=1. The congruence also gives f≡3 modulo 4. At p=1129, d=847, H=19, the original label fails, but f=11 and d/f=77 give Q=7. This is a prediction about a later exit, without changing legal moves.

Requiring this source d<p loses every hit for p=1201. The least proper multiple for a hit at f is f(4a+1). Among all seven hits with f<p the minimum is 1587 from f=23,Q=3,a=17. The stronger requirement of a proper multiple is therefore discarded.

### Additive transfer and a gap between factors

Drop the multiple condition while retaining 4a | d−f. The first possible larger label is d=f+4a, which is 91 in the preceding example. Work from p alone. For each a<p/2 set f₀ and Q₀ to the least positive residues of −p and −1/p modulo 4a. Write H=a²/s with s squarefree dividing a. Since fQ=4a²/s+1, the smaller label is at most 2a and thus equals f₀ or Q₀. Check divisibility of 4a²/s+1 by that label and recover its partner, retaining f<p. A hit with f+4a<p would have a distinct source below p. The source d is an arithmetic candidate label, not necessarily the grid coordinate x.

**Exact gap criterion.** Locally write a=sb, H=sb² with s squarefree. Put B=(pQ+1)/(4sb), integral because a divides N and H. The equations are

    M=s b B,    b+B≡0 mod Q,    f=(4sb²+1)/Q,    (p−f)Q=4sb(B−b)−2.

Conversely for M=(pQ+1)/4 any factorization with b<B and Q dividing b+B yields this hit. Indeed 4sbB≡1 mod Q gives f integral, f≡3 mod 4 and (p+f)/4=sb(B+b)/Q. Thus the extra condition f+4a<p is exactly B−b>Q. Equality B−b=Q is impossible since Q is odd and coprime to b. This criterion uses squarefree s for the minimal a.

**Increasing the gap at fixed Q.** If t>1 divides b and t²≡1 modulo Q, take (b',B')=(b/t,tB). The congruence survives since b+t²B≡0. Now B'−b'>(t²−1)b/t≥Q, so the new f has an additive source below p. At p=1129 the first strong placement f=695, Q=7 gives (s,b,B)=(19,8,13). Choosing t=8 gives (19,1,104), hence f'=11, the later hit above. At p=1201 the pair f=23, Q=479 gives (34,9,470), and neither 3 nor 9 works. The move presupposes a factorization. It is not yet a rule forcing an exit.

**A branch decidable from p alone.** At Q=3 an exit exists exactly when M=(3p+1)/4 has a prime r≡2 modulo 3. Necessity follows since b and B have opposite nonzero residues and one must have such a prime factor. Conversely M≡1 modulo 3 is odd, so B=M/r is odd and 2 modulo 3, hence at least 5. Use s=r,b=1 to get f=(4r+1)/3 and B−1>3. This is a special case of the A=1 construction in duality.md with the added source bound. In particular f+4r<p. On the fixed table choose b_grid=1 or 2 by parity as before. This last placement uses the grid coordinate f+4r b_grid. For r odd, f≡7 modulo 8, so b_grid=2. The source bound alone need not bound this grid coordinate below p.

**Evidence and next stopping test.** Of seven targets at 1201 two have the additive source. At 1129 nine of fourteen do. At 3049 there is no Q=3 exit, and ten of fifteen have the source. The first-Q conjecture fails at p=20521. The upper menu is empty. Enumerating all squarefree s dividing M and all pairs b<B with bB=M/s gives no hit through Q=59 and just (s,b,B)=(5213,1,62) at Q=63. This gives f=331 and f+4a=21183>p. At Q=95, f=11 works with s=29, b=3, a=87 and f+4a=359. Drop the requirement of retaining the earliest Q.

**Next lemma.** In the obstructing case b=1,B=Q−1, write p=4s−f, fQ=4s+1, so p+1=f(Q−1). Every split in this form has f+4s=p+2f, so changing this split alone cannot give the gap. At 20521 the only admissible splits give (31,663) and (331,63). Instead test whether a proper divisor r of s can be retained in a different factorization with a gap. In the example s=13·401 and the Q=95 exit retains neither. Test all later exits at 20521 for either prime before proposing a transfer. Reject any proposed transfer on a single exact failure. Avoid assuming a first successful Q in an existence proof. A useful implication must force a factorization from p alone, or show a failed Q forces a different specified Q. The fixed-Q A=1 case (a divisor B of M with B≡−1 modulo Q) is already in duality.md. Avoid counting it as new. The simultaneous existence step remains open.

    nice -n 10 python3 prefix_exit.py > prefix-replay.log
    cmp prefix_exit.log prefix-replay.log
    sh prefix_exit_lean.sh /path/to/compiled/project > prefix-lean-replay.log
    cmp prefix_exit_lean.log prefix-lean-replay.log

## The failed transfer and a complete decision at Q=11

**Retention fails.** The smaller orientation at p=20521 has 14 targets, six with B−b>Q. Neither 13 nor 401 divides H at any of the six. An independent enumeration with N=ru, H=rk, k dividing ru² gives only the original (f,Q)=(331,63) for 401. For 13 the sole additional target is (18687,791) with (s,b,B)=(26,377,414), gap 37. This refutes even retaining a prime in H, weaker than retaining it in D. Stop that transfer. More basically the original split f(Q−1)=p+1 already supplies a solution for every prime with an odd divisor f≡3 mod 4 of p+1, so this split cannot occur on a counterexample. Use the gap only to evaluate a proposed earlier label. Do not require it for the legal path.

**P-only decisions.** For fixed Q let M=(pQ+1)/4. Any pair u<v with uv dividing M and u+v≡0 modulo Q gives a target. Write M/(uv)=s j² with s squarefree and put (b,B)=(ju,jv). This can only increase the gap. Conversely any target gives such a pair. Equivalently choose signed exponents −1,0,1 at each prime occurrence in M with product −1 modulo Q. These are test calculations, not changes to the move set.

At Q=7 an exit is equivalent to a prime factor of M of residue 3,5 or 6. Necessity follows since −1 is a nonsquare. From such a prime r take T=2r,M/r,r respectively. These divide M and are −1 mod 7 since M is even and M≡2 mod 7. As 3 does not divide M, T≥13. Thus (1,T) even gives a gap. At Q=11 the direct divisor test alone can fail. For p=3361 there is no divisor of M≡−1 mod 11, yet (9,79) works.

### Exact classification at Q=11

Here M is odd, divisible by 3, and M≡3 mod 11. If all its prime factors are squares modulo 11 there is no exit. Otherwise the following statements hold. Multiplicities count.

* No exit occurs precisely for M=3RSZ with R,S primes congruent to 2,6 respectively modulo 11, and all prime factors of Z congruent to 1 modulo 11. At p=12841 this is 3·79·149.
* An exit exists but none with B−b>11 precisely in the following two cases with M=3r²t, r,t primes, t>3. The indicated (s,b,B) is the unique normalized pair.

| r,t mod 11 | relation | (s,b,B) | gap |
|---|---|---|---|
| 2,3 | r=3t+4 | (r,3t,r) | 4 |
| 6,4 | t=3r+8 | (r,3r,t) | 8 |

**Proof.** Use logs to base 2 modulo 11 with values modulo 10. The distinguished 3 has log 8. Assume no large gap. Any divisor of log 5 would be an odd integer ≡10 mod 11 and hence at least 21, giving a gap with 1. Remove the distinguished 3 and ignore log-zero factors. The remaining logs total zero. No subset sums to 5, to 7 (add 8), or to 3 (take the complement of 7).

Odd logs must therefore be 1 or 9 and each occurs at most twice. A 1 forbids even logs 2,4,6 and a 9 forbids 4,6,8. With both odd types present the counts must be equal. One each gives no signed sum 5 even including the distinguished 8, since the absolute weights are 1,1,2. With two each, write R₁,R₂ for primes of log 1 and S₁,S₂ for log 9. If the largest of the four is an R, take R₁R₂ versus 3S₁. Otherwise take 3S₁S₂ versus R₁. Both are legal residue pairs and the indicated choice has gap greater than 11 since every R≥13 and every S≥17.

With only 1 among the odd logs there are two such occurrences and the remaining logs are all 8. Their count is 1 mod 5, and four 8s would give 2, forbidden together with 1. So exactly one remains. With only 9 the same argument by negation leaves one 2. Restoring the distinguished 8 gives lists (1,1,8,8) or (9,9,2,8). The absolute weights are 1,1,2,2. A signed sum 5 modulo 10 requires omitting one unit and aligning all remaining weights. Thus the pairs before log-zero factors are precisely rᵢ versus 3t, or 3rᵢ versus t. Any log-zero prime could multiply the larger side and force a gap. The two rᵢ are equal because both odd primes occupy the same class modulo 22 and the two distances must be strictly less than 11. Equality to 11 is impossible by parity. The signed differences are even, so the first is r−3t=4 and the second is 3r−t=−8. If t=3 the first would give r=13 and composite p=553. Conversely each displayed form has only the given normalized pair. This proves both claims.

**Consequence on the actual path.** Both exceptional forms still admit the strong placement with prime r. Indeed H=rb² with r not dividing b, and r divides N. As b,r are odd, f≡7 mod 8. The grid coordinate x=f+8r is below p because

    11(p−f)=16r(r−4)−2   or   96r²−2,

respectively. Each exceeds 88r for the allowed primes. Thus even when the additive source f+4rb is too large, the two-step exit on the fixed path is available. In the first case p is 2 or 3 modulo 5 by 11p=4r²(r−4)−1, since r and t cannot be 5. Thus a prior d=3 or Q=3 exit using 5 already exists. In the second case no such implication holds. At p=8498755153516906321 both orientations miss at 3 and 7. Here r=1374511, t=4123541. The only Q=11 pair is (4123533,4123541) and the legal placement has x=8498738665261815535. This example also has d=11 exits. It concerns the Q=11 test alone.

**Scope and review.** Three reviewers agreed on the Q=11 classification after accounting for the two-of-each case. No remaining dissent. The earlier duality.md discussion of exceptions at 11 and 23 treats combined tests. The point here is to distinguish a plain Q exit from the extra gap and show why that gap is dispensable. The full universal implication still requires forcing some successful row from p.

Run locally with assertions and the existing SymPy environment.

    nice -n 10 python3 gap_transfer.py > gap-replay.log
    cmp gap_transfer.log gap-replay.log

## A missed Q can exclude a prime from the entire smaller orientation

Take q≡3 modulo 4 with no Q=q exit. Let t be an odd prime dividing M_q, q<4t, and put w=M_q/t. Ask whether **any** target (f,Q) with f<p has t dividing H. The bound below can be computed before finding such a target. Use ν for the least positive nonsquare modulo p.

Write N=tu, H=tk, k dividing tu². Define z=qu−w. Then

    p/(4t)<u<p/(2t),    f=4tu−p,    fq=4tz+1,    0<z<w.
    L=qk−zQ,            Q=q+4tL,    k=z+fL.

Here L≥1 since Q is positive, Q≠q and q<4t. Also z cannot divide tu², since H₀=tz would solve (f,q). In particular z≥2. For B(z)=(w+z)²/(4qz), every surviving z must satisfy one of two bounds.

1. If t divides D, then k divides u². From f+z≤k≤u² we get

       t ≤ B(z) − q/4 − 1/(4z).

2. Otherwise k=tj, j dividing u². Now H=t²j has negative character modulo p, hence both j and u²/j are nonsquares. Thus j≤u²/ν. The identity

       f(qj−4zL)=4z²+j

   has a positive integer multiplier on the left. Consequently

       t ≤ qz + B(z)/ν − 1/(4z).

In particular t<qw+w²/q suffices as a common necessary bound. In both cases B(z)>ν. In the second case qj>4z. In the first, a nonsquare t is at least ν. For a square t, k is a nonsquare and k≤u²/ν, which gives the same conclusion. This B condition alone is also implied by the ordinary height bound H≤N²/ν. The separate bounds use the exact divisibility obstruction.

**Implementation.** The possible z are an arithmetic progression with step q. Evaluate both right sides at the endpoints, dropping a branch if t exceeds both values. In fact the first decreases since w²−q≥(w−1)² when a u exists, as q≤2w−1. The second is a positive linear term plus a constant and a multiple of 1/z, so it is convex if that coefficient is positive and increasing otherwise. An empty progression eliminates t. This exclusion concerns the smaller orientation. Sharing in H alone need not survive swapping the denominators.

**Sharpness.** At p=409, q=27, t=11, w=251 the target (75,71) has u=11,z=46,k=121, giving equality in the first bound. At p=23689, q=3, t=109, w=163 the target (291,44911) has u=55,z=2,j=275 and ν=11. This gives equality in the second bound, including j=u²/ν. The proof does not allow replacing either ≤ with <.

**Stopping test.** At p=555361 both sides miss at 3,7,11 and the upper list is empty. M₁₁=3·541·941. Neither negative prime is excluded by the endpoint bounds, but the remaining 257 and 148 u values respectively give no hit with either prime in H. There is a hit at (15,55). Thus even after those misses the two primes at 11 cannot be required at the exit. All three reviewers endorsed the exclusion, with the endpoint maximum needed in the second branch. Lean checked the period identity and two integer inequalities in RetainExit.lean. The character argument and existence are outside those Lean statements.

## Consequences on a hypothetical counterexample, independent of a prior hit

Assume no smaller-orientation exit, and for this section only suppose 11 and 23 are **both nonsquares modulo p**. This is just one branch. For d=q or Q=q write W=N_q or M_q respectively. Both tests ask for a divisor of W² congruent to −1/4 modulo q. For M this is the signed-ratio test multiplied by M≡1/4. Here and below a hit from either side can be put in the smaller orientation by swapping. These are tests for this path's family alone.

**The forced input class.** For q=11,23 remove m=(q+1)/4 from W. The residues of divisors of m², divided by m, fill the square classes except for two. Multiplying the missing classes by −1 gives {2,6} at 11 and {5,14} at 23. These two elements are mutual inverses. A nonsquare prime occurrence in W/m must therefore be in this pair. No nonidentity square factor can coexist with it, since exponents 0,1,2 of that factor give three distinct nonsquares. A repeated nonsquare class is impossible since exponent 3 is available on two occurrences, and the cube lies outside the pair. The prime factors in W/m aside from residues 1 are therefore a singleton or the inverse pair whenever a nonsquare occurs. This recovers the small-shift restrictions relevant here from duality.md, with the N test restricted to this family.

On N the total N_q/m≡p modulo q is a nonsquare by the hypothesis and reciprocity. Hence only a singleton is possible at each shift. Both N have exactly one factor 3, forcing p≡1 mod 9. N₂₃ has exactly one factor 2, forcing p≡1 mod 16. Misses at 3 exclude p≡2,3 mod 5 and the factor 5 is forbidden in N₁₁, excluding 4. Misses with d=7 require p square mod 7 since the factor 2 in N₇ supplies every square through exponents 0,1,2. Consequently

    p≡1 mod 720,   p mod 7 ∈{1,2,4},   p mod 11 ∈{2,6},   p mod 23 ∈{5,14}.

**Transfer to 27.** If p≡6 mod 11 then 11 divides N₂₇. At p≡19 mod 27, H=11(N₂₇/11)² has 4H≡−1 modulo 27. If also p≡1 mod 7, then 77 divides N₂₇ and p≡10 mod 27 gives H=49(N₂₇/77). Both H divide N₂₇². Thus the first residue is excluded, and when p≡1 mod 7 only p≡1 mod 27 survives. Exact positive controls at p=7580161 and 1204561 give Q=48366372151 and 28391 respectively.

**Transfer to 31.** The two W are divisible by 4, so powers of 2 in W² supply the entire subgroup G={1,2,4,8,16} modulo 31. Index the six cosets by 11ⁱG, i modulo 6. The target has index 3. A forced factor 11 on N when p≡2 mod 11 or on M when p≡6 mod 11 supplies indices 0,1,2. Any additional prime occurrence with index 1,2,3 or 4 would reach 3, as would two of index 5. Thus all remaining factors lie in G with at most one exception in G/11={3,6,12,17,24}. On M there must be exactly one exception t because M has index zero. This forces a second negative prime without starting from a solved row. It also excludes p≡4 mod 7 on the N branch and p≡2 mod 7 on the M branch since 7 has index 2.

**Limit.** A forced negative prime need not be usable. At p=24552721, the 27 and 31 tests miss on both sides, p≡1 mod 720, p≡6 mod 11 and p≡14 mod 23. M₃₁=44·4324627. The missed-Q bound excludes t=4324627 from every smaller target. This example does hit other early shifts. In the other branch, the existing masks.out example p=7651603322501041 misses both sides at every shift through 35, has N₃₁=4·11·43475018877847, and succeeds at d=39. Its p+2 test also succeeds. The independent review confirmed the 720, 27 and 31 implications. These examples support no universal conclusion.

    nice -n 10 python3 retain_exit.py > retain-replay.log
    cmp retain_exit.log retain-replay.log
    nice -n 10 python3 double_negative.py > double-replay.log
    cmp double_negative.log double-replay.log
    sh retain_exit_lean.sh /path/to/compiled/project > retain-lean-replay.log
    cmp retain_exit_lean.log retain-lean-replay.log

## Three formulas and four remaining progressions in the double-negative branch

**Pointwise consequence.** Keep the hypothesis that 11 and 23 are nonsquares modulo the prime p≡1 mod 24. If all the earlier tests failed then p≡1 mod 720. For three of the four possible pairs there is a direct choice of f,Y computed from p.

| p mod 11 | p mod 23 | f | Y |
|---:|---:|---:|---:|
| 2 | 5 | 207 | 11 |
| 6 | 5 | 115 | 11 |
| 6 | 14 | 55 | 46 |

Indeed Y divides N=(p+f)/4, f divides p²+4Y and gcd(f,Y)=1, by substitution. Set H=N²/Y and Q=(4H+1)/f. These are positive integers and 4H+1≡1 mod 4 makes Q≡3 mod 4. Fold the orientation if needed and use the fixed path. This argument needs no earlier successful state.

Thus the only remaining combination is (2,14), or p≡93601 modulo 182160. At p≡4 mod 7, f=31,Q=159 gives H=1232 and 308 divides N. At 1 or 2 mod 7 the representatives modulo 1275120 are 640081 and 457921 respectively.

**Adding moduli 13 and 17.** There are 2·12·16=384 reduced progressions at S=281801520. Exact formulas give a solution on 380. A hypothetical exception in this branch must have one of the following four residues. This is a necessary condition, with no assertion of a prime lacking a solution.

| p mod S | p mod 7 | p mod 13 | p mod 17 |
|---:|---:|---:|---:|
| 143271361 | 2 | 12 | 2 |
| 159847921 | 2 | 12 | 15 |
| 179156881 | 1 | 7 | 1 |
| 200833921 | 1 | 2 | 1 |

The correct modulus is 720·7·11·23·13·17. The four rows are not the remaining cases for the conjecture as a whole.

### Which formulas were tested

Consider one rational-polynomial pair f,Q valid at all sufficiently large integer inputs p=P+Sn of a reduced progression, 4 dividing S. The menu uses only the family of this path. It extends the affine discussion in duality.md and was checked separately against the existing F2 recipes in six_sieve.py. For given P,S the following tests are exact for existence of a single such pair.

* Constant labels. Enumerate H dividing (S/4)² and f dividing 4H+1 with f≡3 mod 4 and H dividing ((P+f)/4)². An equivalent short enumeration writes H=a²/s with s squarefree dividing a, a dividing S/4. Try **both** least positive residues of −P and −1/P mod 4a as possible shorter sides. The shorter side is ≤2a but the other side's reduced residue can be even smaller.
* One varying affine label. For fixed f dividing S/4 let g=gcd((P+f)/4,S/4). Try coprime x,y with xy dividing g, f dividing xP+y. Put H=Nx/y. For fixed Q use xy dividing S/4, Q equal to the least positive residue of −1/P modulo 4xy and Q dividing x+y. Put H=Mx/y. In both tests the fixed label must be 3 mod 4.
* Fixed f and quadratic Q. Try f≡3 mod 4 dividing S/4, use the same g and try Y dividing g² with f dividing P²+4Y. Set H=N²/Y. This includes the three displayed formulas.

For completeness, a rational function that is integral at all large integer arguments is polynomial. Polynomial division leaves a remainder tending to zero while lying in a fixed discrete rational lattice. Thus NM/H and both N²/H and M²/H are polynomials. Swapping the first two denominators replaces f by 4NM/H−p with the same Q and replaces H by M²/H. The smaller orientation eventually stabilizes and has f<p, since if both first denominators were ≥(p+1)/2 then 4/(p+1)+4/(p(3p+1))<4/p. Hence f has degree at most one. Also H divides N² polynomially. Both labels varying would force each to have degree one and H to be a positive constant times N², impossible at the real root of f. For one varying label, H is proportional to N or N² at fixed f, and to M or M² at fixed Q. The fixed-Q quadratic case swaps to a constant pair. In the affine cases integrality of H and the complementary divisor requires xy dividing the corresponding linear form. Taking differences gives the stated step conditions. In the fixed-f quadratic case Y=N²/H is a positive integer and f divides p²+4Y. Second and first differences give f dividing 2S² and 2PS, hence f divides S since f is odd and gcd(P,S)=1. Consequently f is coprime to N and Y divides g². These arguments and direct substitution establish the menu. Absence of one polynomial pair leaves piecewise rules, factor-dependent choices and other families unrestricted.

**Independent checks and limits.** The existing formulas and direct construction agreed on all 384 progressions. The independent 27 and 31 branch gives 18 rows at step 3825360 and 230 allowed refinements at step 118586160, with respectively 12 and 198 covered. Of the latter, choosing the first working type gives 59 constant, 30 fixed-Q affine, 22 fixed-f affine and 87 quadratic. The 32 remaining rows have no single formula of the specified type. Joining those 32 with the four rows above and testing the combined modulus 26207541360 leaves 31 progressions listed in cross_gap.log. None of the single-prime refinements by 2,3,5,7,11,23,31 closed an entire one of the 32 parents. The p≡90 modulo 121 exclusion from repeated 11 in N₃₁ is used only when 121 divides the step. On the four-row branch, separate refinements at 19,29,37 leave 14,44,53 progressions respectively. The three reviewers' algebra and replay checks support the reductions. No assertion about other branches or a general contradiction follows.

**Next lemma and stopping test.** Fix the four rows at S=281801520. Determine whether any of these rows is entirely covered after combining 19 and 37. Intersect the allowed residues from lift_gap.log by CRT before testing the full step, and retain explicit witnesses per covered class. A missing child defeats a uniform covering claim for its parent. On a surviving class use the forced prime profiles, particularly N₁₁/3 and N₂₃/6, to see whether a forced divisor other than 1 modulo the respective label eliminates the class. Do not increase the list of auxiliary primes by default. If these tests leave a class, identify what a factor-dependent exit must use beyond the whole residual product. No subsequent argument should presume the existence of a hit. The standing question is to force an exit on the fixed legal path on every input.

Replay from this directory, comparing the logs byte for byte.

    for t in fixed_gap_classes polynomial_gap recipes_gap_check refine_gap cross_gap lift_gap; do
        nice -n 10 python3 "$t.py" > "$t-replay.log" && cmp "$t.log" "$t-replay.log" || exit 1
    done

### Joint 19 and 37 test completed

The CRT intersection leaves 39,24,39,90 possible children in table order before the joint polynomial test at step 198106468560. The joint test leaves 32,18,33,79 respectively, 162 total. No parent closes. For each q=11,23 the forced part gcd((P+q)/(q+1),step/(q+1)) meets the necessary N profile on all 162. Stop expanding moduli for now. Discarding a class based on a representative's extra factors would be invalid.

**Next lemma.** Set B=(p+23)/24, A=2B−1, U=22B−21, V=23B−22. These give N₁₁=3A, N₂₃=6B, M₁₁=3U, M₂₃=6V and 23U−22V=1. Every surviving input needs the singleton prime profiles on A,B and the square-only or inverse-pair profiles on U,V. Use these simultaneously with M₁₉,N₁₉, especially where p mod 13 is 2 or 7 and 13 is already forced. Compare the shared-prime restrictions near line 1251 of duality.md before testing any proposed strengthening. Test whether a forced factor of one remaining cofactor can certify a specified exit. Stop at the first failure of that implication. Do not presume A or B composite. At p=83838322801+204·198106468560=40497557909041 both are prime and both N tests miss, but 71 divides N₃ and (3,95) wins. This is a control, not a survivor of all tests.

    nice -n 10 python3 join_gap.py > join-replay.log
    cmp join_gap.log join-replay.log

## What the shared factor can force, and a quadratic exit test

The start and moves above are unchanged. The open implication is still that the fixed path **has an exit** for each p. Everything below concerns just the four rows of the (2,14) branch. The relaxed path allows arbitrary positive integer slopes, whereas no conclusion about restricting every slope to 1 or 2 is used here.

**The six tests do not force an exit.** Write C=(p+19)/20, D=(19p+1)/20 and keep A,B,U,V as above. Under the profiles at 11 and 23 the six integers are pairwise coprime with the following complete list of exceptions. At p≡2 mod 13, gcd(A,D)=13. At p≡7 mod 13, gcd(U,C)=13. Neither occurs at 12. In particular even a square common prime cannot supply a second link here. This strengthens the negative-character comparison in duality.md for these four rows.

Indeed all six integers are 1 modulo 6. A common prime divides the determinant of the two unscaled numerators. After removing 2 and 3 the only possibilities are 5 for (A,U), 7 for (A,V) or (B,U), 11 for (B,V), 13 for (A,D) or (U,C), and 109 for (B,D) or (V,C). The first three are excluded by p≡1 mod 720, p≡1 or 2 mod 7, p≡2 mod 11 respectively. The residue of 109 is 17 modulo 23, a nonsquare outside {5,14}. The residue of 13 is 2 modulo 11, forcing multiplicity one in A or U when present. The other pairs have no remaining determinant factor.

The following certified primes lie in the 162 children from join_gap.log. At each one, **both** sides miss for each of 11,19,23 by direct enumeration of the divisors of W² and a separate signed-product check. The right column gives a verified positive control, not a counterexample to the conjecture.

| Parent | Prime p | Working (f,Q) |
|---:|---:|---:|
|143271361|486814496401|(3,3815)|
|159847921|6726198527281|(7,8831)|
|179156881|9779537305441|(3,111)|
|200833921|142872726069361|(27,1736394982970287)|

The last prime also misses both sides at 3,7,15. The three independent checks agreed to stop trying to force one of the six tests from this information, with no dissent.

**Reusing the existing progressions.** Intersecting the 31 and 162 children by CRT gives 1509 classes at step J=18423901576080. First checking forced factors and the whole remainder at labels through 31 detects 58 classes (54 first detected at N₃₁, four at M₂₃). For example p≡3152093272561 mod J forces 6882 | M₂₃. Choose H=2294=2·31·37 and (f,Q)=(399,23). Then H|M², as required. After the full polynomial test 140,60,169,502 classes remain in table order, 871 total. These counts concern formulas, not actual survivors among primes.

**A factor-dependent test.** Write Y=N²/H at an exit. Then f divides p²+4Y. Conversely at Y=11 or 23 a positive f dividing p²+4Y with f≡−p modulo 4Y gives the exit H=N²/Y, Q=(4H+1)/f. The complementary divisor (p²+4Y)/f has the same residue and switches the first two denominators.

For Y=11 there is an exact shortcut. Put R=(p²+44)/45, integral as p≡1 modulo 45. Each prime r of p²+44 is odd and different from 11. Quadratic reciprocity gives (r/11)=(−11/r)=1. These ten unit classes mod 44 are generated by 3. Let L be the **ordinary sum** of the least logs base 3 modulo 44 of all prime occurrences of R, each log in 0,…,9.

    An exit with Y=11 exists exactly when L>4.

Indeed p≡13 mod 44, −p≡31≡3⁷, R≡37≡3⁴. The divisors of 45 supply logs −2 through 2. Thus a subset sum from R must reach 5 through 9 modulo 10. A miss forces every weight ≤4. The first partial sum crossing 4 would be at most 8, so the sum cannot cross 4. Since L≡4 mod 10 this means L=4. The converse follows directly. This proof was independently checked.

For the four controls L=24,4,14,34 respectively. The second has a Y=23 exit at f=96459663. The claim that these two tests together with the six tests always suffice fails at p=9264103016401, a prime in the second parent. There L=4 and neither quadratic has an admissible divisor. The exit (7,111) works. Stop this implication here.

### Why just adding small labels may fail

**Conditional obstruction.** Assume the simultaneous prime-values conjecture for primitive irreducible integral polynomials with positive leading coefficients, distinct up to scalars and with no prime dividing their product at every input (Schinzel's hypothesis H). In each of the four rows there are then infinitely many primes p with **no** exit satisfying any of

    f≤31,    Q≤31,    Y=N²/H≤28.

This does not establish existence of any such prime unconditionally. It concerns only these cutoffs and the displayed family. It does not address the full conjecture.

For the rows in order put p=a+Tn, T=48J=884347275651840 and take the following representatives. The finite local checks and the argument were independently reviewed.

| a | Remaining Y and the content h of p²+4Y |
|---:|---|
|154804990268161|11→45, 22→1, 23→3|
|194333024253601|11→45, 22→1, 23→3|
|321850767576241|11→1665, 13→1, 22→1, 23→93, 26→105|
|7924741377841|11→45, 13→1, 22→1, 23→93, 26→105|

Start with p, both W at each label 3,7,…,31 and p+1,p+2,2p+1. Divide each of these 20 linear polynomials by the gcd of its two coefficients. At each W the new slope is 0 mod q. The signed support using the prime occurrences of the content and one copy of the entire remaining factor misses the target in every case. This is an exact miss if the remaining factor is prime. Likewise the final three expressions have no divisor ≡−1 modulo 4,8,8 respectively in this model. These last three restrictions are auxiliary.

For Y≤28, Y|N² implies f≡−p mod 4 rad(Y), where rad takes distinct primes. Also f|p²+4Y and gcd(f,pY)=1 for large prime p. Hence (−Y/f)=1 in Jacobi symbols. For each odd prime r|Y, reciprocity and f≡−p mod r give (r/f)=(r/p). For even Y use f≡−p mod 8. Therefore (Y/p)=−1 as f≡3 mod 4. This leaves exactly the squarefree values in the table. Both complementary divisors of p²+4Y must then be −p modulo 4Y. Adjoin the quadratic (p²+4Y)/h for each listed Y, with h=gcd(a²+4Y,T). If it is prime, one complementary divisor divides h, impossible by the table and a direct divisor check.

All the stripped polynomials are primitive, pairwise nonproportional and irreducible, the quadratics by negative discriminant. The sum of their degrees is 26 or 30. For every prime up to that degree, n=0 avoids all roots except in the last two rows, where one takes n=4 mod 5 and n=4 or 1 mod 29 respectively. Larger primes cannot be covered by the roots. This proves the local hypotheses. Only simultaneous primality is conjectural. For the linear tests alone Dickson's conjecture suffices.

Replay the four logs locally in order with assertions enabled.

    for t in joined_profiles profile_block shared_profiles complement_block; do
        nice -n 10 python3 "$t.py" > "$t-replay.log" && cmp "$t.log" "$t-replay.log" || exit 1
    done

### Allow the complement to grow with p

**Proved search bound.** For a specified positive s, seek H=s b² and Y=s k² with f<p. Then p+f=4sbk and fQ=4sb²+1. This includes noncoprime b,k. Put B=kQ−b. The identity 4sbB=pQ+1 and f<p imply b<B. Write m=min(b,k). If Q≥q≥3, then

    (Q−1)m² ≤ b(kQ−b) = (pQ+1)/(4s),
    m² ≤ (pq+1)/(4s(q−1)).

When b≤k use kQ−b≥b(Q−1). Otherwise subtract (Q−1)k² and factor the difference as (b−k)((Q−1)k−b)≥0 since b<kQ/2. The ratio (pQ+1)/(Q−1) decreases. For the four rows, Q≡−1/p mod 4s gives q=27 at s=11 or q=87 at s=23. After a miss at Q=27 one may take 71 instead of 27.

For each m up to the bound check both options below, imposing f<p, f≡−p mod 4sm and (p+f)/(4sm)≥m.

* b=m requires f dividing 1+4sm².
* k=m requires f dividing p²+4sm².

These suffice since multiplying 1+4sb² by 4sk² gives p²+4sk² modulo f and f is coprime to 4sk. Recover the other factor from (p+f)/(4sm), then Q. This sharpens the cutoff in the two-pass enumeration used for 13 in duality.md. It proves completeness within a square class, without requiring a solution in that class.

At the preceding obstruction p=9264103016401, s=23 already works at k=2, with b=50348386218, f=47711, Q=4888103781468300719. Thus Y=92. For s=11 the first m is 58, with k=58, b=3630134587, f=449623, Q=1289583925351419. Both triples check exactly. The implementation was compared with full smaller-orientation lists at 73,97,241,1201 at four cutoffs, including empty cases. These computations give no universal bound on the first successful m independent of p.

    nice -n 10 python3 paired_height.py > paired_height-replay.log
    cmp paired_height.log paired_height-replay.log

### Linear combinations of the two factors

**A smaller coordinate bound, with more directions.** For an integer L≥1 take the axes and all coprime positive (u,v) with uv≤L. Write D₀=L+1 and let m be the least |ub−vk| over this list. Then

    bk ≥ D₀ m²,     m² ≤ (pq+1)/(4s D₀ max(q−D₀,q/2)).

Also m²<p/(2sD₀). Start with the axes and insert the sum of adjacent vectors whenever its coordinate product is at most L. This stops since only finitely many interior vectors are allowed. Adjacent vectors have determinant one. In the cone containing (k,b) the two nonnegative coefficients are the absolute determinants with these adjacent vectors. Both are at least m. The coordinate product of their sum exceeds L, giving the first bound. With t=b/k<Q/2, for t≤D₀ use bk(Q−t)≥D₀ m²(Q−D₀). For t>D₀ use k≥m and increasing t(Q−t) up to Q/2. The bound bk(Q−t)≥D₀ m²Q/2 holds throughout. Now use 4sb(kQ−b)=pQ+1 and monotonicity in Q. Independent review verified this bound. It decreases the largest coordinate checked. It need not reduce total work.

To test an interior direction for δ=|ub−vk| one needs

    f | (u+vp)²+4sδ²,      z²=δ²+uv(p+f)/s,      z=ub+vk.

The divisibility follows from the identity
    (u+4svbk)²+4s(ub−vk)² = (1+4sb²)(u²+4sv²k²).
Test both signs in 2ub=z±δ, 2vk=z∓δ. Require positive integral factors and f dividing 1+4sb². The last condition matters even if the product and the square tests pass. At p=457,s=11,u=v=1,δ=1,f=423 the factors 4,5 give gcds 141,3 with f. Neither orientation works. Even the full divisor test at f=423 fails. Conversely at p=313,s=7,q=11 the cutoff for L=1 is 2, so both axes miss b=3,k=4. The difference 1 recovers (f,Q)=(23,11) and denominators (84,1148,269493). The direct two-pass and several-direction enumerations agree on the positive and negative checks in direction_height.log.

**A failure even with s free.** Neither b=k nor |b−k|=1 can be forced in the four rows. Take p=2132458561 in parent 159847921. Equality forces f|p+1, impossible since p+1=2·13²·6309049 has no divisor 3 modulo 4. For consecutive b,k the following are necessary and sufficient:

    f | pb+k,       f≡−p mod 4bk,      f>0.

Indeed s=(p+f)/(4bk) and k(1+4sb²)=k+pb+fb, with gcd(f,k)=1. It suffices here to test f<p even without assuming that orientation first. If b/k≤3/2 then 3f≤fQ=1+(p+f)b/k gives f≤p+2/3, and f=p is impossible modulo 4. The only other consecutive case is (b,k)=(2,1). Here f divides 2p+1 and f≡7 mod 8, excluding 2p+1 itself. All its proper divisors are smaller than p.

For j=min(b,k), 4j(j+1)<2p. The full replay checks both divisibilities up to j≤250 by factoring pb+k and then checks the 2109996 candidate terms f=4sj(j+1)−p in (0,p) for larger j. None works. A separate scan uses the least nonsquare 11 and a different division point. The positive control p=143271361 has (b,k,s,f,Q)=(1,2,17908934,111,645367). At the obstructing prime itself (f,Q)=(3,479) works with s=359,b=1,k=1484999. This prime is not assumed to have survived the tests at 3. Do not extrapolate the failure to a stronger hypothesis requiring those misses.

    for t in gap_height direction_height consecutive_gap; do
        nice -n 10 python3 "$t.py" > "$t-replay.log" && cmp "$t.log" "$t-replay.log" || exit 1
    done

### The consecutive obstruction survives the 3 and 7 tests

At the certified prime p=2394610786801 in parent 143271361, both N and M miss at 3,7,15. Also p+1=2·13·92100414877 has no divisor 3 mod 4, and p+2 and 2p+1 have no divisor 7 mod 8. Still **no** positive s and consecutive b,k work in either orientation. For j≤2500 the check factors both pb+k values completely. The remaining 238897333 terms of the f progressions miss both divisibilities. The 64-bit loop uses p<3·10¹², j<1225000, pb+k<4·10¹⁸. The early screen uses only odd primes because W has already been divided by four. A discarded initial screen wrongly included 2 and rejected its positive control. The final verification is independent of how the prime was found.

For comparison p=56561137921 satisfies the same 3,7 and auxiliary misses and admits (b,k,s,f,Q)=(6,7,336739173,11043143,4391). The obstruction itself has the exact solution (f,Q)=(11,7022319023) with b=1,k=31,s=19311377313. No claim about simultaneous misses at 11 is made. Stop trying to force consecutive factors.

    nice -n 10 python3 consecutive_find.py > consecutive_find-replay.log
    cmp consecutive_find.log consecutive_find-replay.log
    nice -n 10 python3 consecutive_early.py > consecutive_early-replay.log
    cmp consecutive_early.log consecutive_early-replay.log

### Exact next lemma and stopping test

Return to the pointwise contradiction. The search bound above assumes an exit in a specified square class. It does not force one. Allow s to vary. For coprime b,k the criterion f|pb+k and f≡−p mod 4bk is exact even for nonconsecutive factors, by the same calculation. This recovers the earlier A,C divisor criterion in duality.md. The next test should use an arithmetic relation with p, not increase the constant cutoff on |b−k|.

Take g=gcd(|b−k|,p+1)=gcd(pb+k,p+1). First test the sufficient restriction |b−k|=g, allowing **all** divisors g of p+1 up to the smaller-orientation size bound. For k=b±g and h=(p+1)/g we get pb+k=g(bh±1). A sufficient and necessary condition within this restriction is intersection of the residues of divisors of g with −p times inverse divisor residues of bh±1 modulo 4bk, omitting nonunits. A successful product must be <p when claiming the smaller orientation. Check minimum representatives for that comparison. At the two obstructions above the displayed hits have g=2 but differences 1484998 and 30, so these hits alone do not decide the test. Use them as first falsification inputs. Derive a bound for each offset from 4bk<2p (or 44bk<2p on this branch). Stop the restricted claim on one complete failure. Do not assume g has an odd prime divisor. For an obstruction to this restriction retain the general identity pb+k=g(bh+(k−b)/g) and test whether the residual signed offset supplies a factor that the unit offsets cannot. Do not accumulate successes as evidence for universal existence.

The original gap is unchanged. No proof yet forces any exit for every p. A full Lean check is pending a full argument.

## Divisor offsets, a height bound and the remaining gap

**Verdict.** The condition |b−k| dividing p+1 fails even in the four-row branch. The complementary condition b+k dividing p−1 also fails in general. These are separate counterexamples. The start and legal moves are unchanged. None of these tests proves that an exit must occur. No Lean claim for the full theorem follows.

Normalize H=s b², Y=s k², N=s b k by absorbing gcd(b,k)² into s. Thus b,k are coprime. Normalizing preserves either divisibility condition. Set B=kQ−b=(pb+k)/f, so pQ+1=4sbB, fQ=4s b²+1 and 4skB−p is the swapped label. The equations imply (s/p)=−1. Indeed p cannot divide s, f≡−p mod 4s and (−s/f)=1 from the square (2sb)²≡−s mod f. Reciprocity gives (−s/f)=−(s/p), including the even case since then f≡−p mod 8. Thus s≥ν. When f<p we have 2s b k<p. When f≥p we have B<b and 2s kB<p by swapping, since (p−f)Q=4sb(B−b)−2.

### Complete failure of the first restriction

The two starting controls succeed at gap 2. At p=2132458561 use (b,k,f,Q)=(1,3,359,1979999), and at p=2394610786801 use (5,7,5899,289953599). However p=1201 has exactly 14 oriented targets, none with the required gap. In the four-row branch p=5180558176081 is a certified prime in parent 200833921 with (p+1)/2=2590279088041 prime, ν=11 and both tests at 3 missing. It fails the restriction in **both** orientations.

For either obstruction write p+1=2R with R prime. The gaps R,2R exceed p/(2ν), impossible with f<p. For f≥p the general gcd bound below excludes them too. For gaps d=1,2 in the smaller orientation put j=min(b,k). Test precisely the coprime cases with 2ν j(j+d)<p. Put W=4bk and C equal to the odd part of pb+k. Since C is a unit modulo W, when C<W² at least one of f,C/f equals the least positive residue of −p or −C/p respectively. Test both with divisibility and size. Otherwise factor C completely. At p=5180558176081 the counts of oriented inputs are 970524 and 485262. The second check factors the two full expressions for j≤1800, then directly tests all 716856683 and 358228581 remaining terms of f≡−p mod W in (0,p). Both checks give zero. For f≥p the equations imply k<b, b=k+d and kQ<2b, whence k<2d. Enumerating these k and Q and requiring 4bB | pQ+1 gives no further rows. The small prime p=1201 also provides an independent complete enumeration.

**Which offset actually works?** Write g=gcd(|b−k|,p+1), t=(k−b)/g, h=(p+1)/g. Then pb+k=g(bh+t). In both obstructions (b,k)=(5,1), g=2, t=−2 gives an exit. At 1201 use f=39=3·13, Q=159. At 5180558176081 use f=308939 prime, Q=83844359. In each case f divides 5h−2. The unit offsets alone cannot supply it.

In the four rows U=(5p+1)/6 and V=(p+5)/6 are both 1 mod 20. For (5,1) or (1,5) the test is a divisor of 3U or 3V congruent to 19 mod 20. In either case a miss is equivalent to all prime residues of the respective number U or V lying in {1,3,7,9} or all in {1,11}. Indeed forbid divisor residues 19 and 13, hence also 17 by complements. A factor of residue 11 cannot coexist with 3,7,9, and the two allowed sets are multiplicatively closed. Since 11|U here, a miss of (5,1) requires **every prime factor of U to be 1 mod 5**. This criterion was checked on all 80 reachable residue states. The joint construction below shows the limitation of this individual test.

### Height lemma for a difference or a sum

For ε=1 suppose g=|b−k| divides p+1 with g>0. For ε=−1 suppose g=b+k divides p−1. Put h=(p+ε)/g. Every such exit in either orientation satisfies

    p ≤ 152 h⁵.

If k≥b then g=k−εb and p=hk−ε(hb+1). Since Q≥3, 8sbk≤3p+1≤6hk+4, hence sb≤h. The equation f=(4sb−h)k+ε(hb+1) has nonzero coefficient of k. A zero coefficient gives negative f or f≡1 mod 4. Thus k≤f+hb+1≤(4sb²+1)/3+hb+1≤4h² and p≤9h³.

If b>k then g=b−εk, p=hb−ε(hk+1)≤2hb. Set A=4sk−h, C=hk+1. Now f=Ab+εC with A≠0 for the same reason. From f|4sb²+1,

    f | 4sC²+A² = (4s+h²)(4sk²+1).

When B≥b we have sk≤h. Otherwise t=(CB−εk)/b is a positive integer because b|pB+k. Moreover t≡−1 mod k by B=kQ−b and coprimality. Hence t≥k/2 and tb≤(h+2)kB. This implies b≤2(h+2)B and sk≤2h(h+2)≤6h². If 4sk≥2h then 2skb≤f+C. Dividing the product bound plus C by 2sk gives b≤(5/2)(4sk+h²k)+(h+1)/2≤76h⁴. If 4sk<2h then s,k<h/2 and b≤f+C≤(2h+h²)(h²+1)+h²/2+1≤8h⁴. This proves the bound.

The fifth power is natural for the integer equations. Put s=11, h=44k−1, f=(44k²+1)(h²+44)/3, b=f+hk+1 and p=h(b+k)+1. For admissible integral rows p grows like h⁵/132. At k=7 the certified prime p=20814238969 has (f,Q)=(67796667,2983242551). This example does not prove infinitely many prime inputs in the family.

**Unconditional sum obstruction.** At p=1237459129=24·51560797+1 both p and L=51560797 are certified prime and p>152·24⁵. If L|b+k and b+k|p−1 then h≤24, impossible. All 23 ordered coprime pairs with b+k|24 fail the divisor test, without a size cut on f. There is a working exit (b,k,f,Q)=(2,3,8903,92663). Its gap is 1. This distinguishes the two obstructions.

### General gcd restrictions, without the unit-offset assumption

Normalize b,k as above. These inequalities apply pointwise, regardless of the four progressions. Use a fresh G,J on each line.

    G=gcd(b+k,p−1),       J=(p−1)/G    ⇒    2ν ≤ 2s ≤ J(J+3).
    G=gcd(|b−k|,p+1),     J=(p+1)/G    ⇒    2ν ≤ 2s < J(J+1)    if b≠k.

Here 2sk min(b,B)≤p−1. When B>b use b+k≤2bk and |b−k|≤bk directly. Otherwise b>k. In the sum case write b+k=cG. Since b|pB+k, multiplying by c yields b | (Jk+c)B+ck, a positive number. Thus G=(b+k)/c≤(J+3)kB. The sum bound follows by 2skB≤p−1=JG. In the difference case b−k=cG. Now b | (Jk+c)B−ck. This integer cannot vanish, since k is coprime to cB and at k=1 it is positive. Its absolute value is at most (J+c)kB. Thus G≤(J+1)kB and 2skB≤p−1<JG. An independent reviewer verified both and removed a spare unit in the sum bound. The replay exercises 454 oriented hits with both signs of b−k and both orientations. The proof does not rely on the screen.

**A consequence with unbounded parameters.** Under Dickson's conjecture, for any fixed positive T₀ there are infinitely many primes p≡1 mod 24 such that every primitive exit, in either orientation, satisfies

    gcd(b+k,p−1) | 24,    gcd(|b−k|,p+1) | 10,    (b+k)/gcd(b+k,p−1) > T₀.

Use the square-input construction in duality.md near line 5734 with the following additions. Require p=24L+1=10R−1 with L,R both prime, ν>324 and no exit with b+k≤24T₀. If L divides the first gcd then J≤24 gives 2ν≤648, impossible. If R divides the second then J≤10 gives 2ν<110 when b≠k. Equality b=k is impossible since every odd divisor of p+1=10R is 1 mod 4 (R≡1 mod 4) whereas then f|p+1. This proves the three claims. No bound on |b−k| itself is asserted.

Here are the local details. Use all coprime positive b,k with b+k≤24T₀. Take Z larger than 324, the number of these pairs plus three and all 4bk. Choose a positive odd x≡5 mod 72, x≡2 mod 25 and x≡2 at each prime 7 through Z. Then a=x², (a−1)/24 and (a+1)/10 are integers and units at all primes through Z. Put P equal to the product of these primes including 2,3,5. For each y=ab+k let u be its full part on P. Choose D divisible by 120P and every 4bkuP, with no prime factors outside P. Along p=a+Dn all of p,(p−1)/24,(p+1)/10,(pb+k)/u have unit intercept and slope divisible by each pinned prime. Above Z their leading coefficients are units and the root count suffices. Merge duplicate forms. Thus the forms are admissible, and Dickson gives simultaneous primes. The pinned square residues give ν>324. At the square input every prime divisor r of ab+k coprime to 2bk satisfies (−bk/r)=1 by squaring bx. In the progression the remaining cofactor has the same positive character modulo 4bk as at the square input, since it is coprime to 2bk. When prime it cannot contribute negative character either. A divisor congruent to −p modulo 4bk would have character −1, excluding all these pairs. This extends the fixed list argument to all pairs whose sum has bounded quotient by its common divisor with p−1.

### Joint conditional obstruction in the first parent

At p=a+Dn with the explicit integers in sum_verify.log, parent 143271361, the finite admissibility checks establish the following conditional conclusion. If Dickson holds there are infinitely many primes in this parent missing both sides through label 31, the three auxiliary tests on p+1,p+2,2p+1, and **every** pair with b+k dividing p−1. Additionally p−1=720L and p+1=26R with L,R prime. For large p any exit with |b−k| dividing p+1 must therefore have gap 1,2,13 or 26, by the height lemma. These four gaps are not excluded by this certificate. No quadratic primality assumption is used in this particular construction.

For a sum dividing 720L, the factor L in the sum would give h≤720, impossible once p>152·720⁵. There remain exactly 719 ordered coprime pairs with b+k|720. For each put y=ab+k and take the full part u of y supported by primes through 743. The step D is divisible by 4bku times their product P. For every divisor d of u, neither d nor y/d equals −a mod 4bk. The checks cover 151288 such comparisons. They suffice when the cofactor (pb+k)/u is prime. The 20 earlier stripped linear forms, (p−1)/720 and the 719 stripped pair expressions have 725 distinct primitive forms after merging duplicates, including (p+1)/26 already in the 20. Their intercepts are units and slopes zero modulo each pinned prime. Every larger prime excludes at most 725 residues. This proves admissibility only.

**Audit record.** The first CRT choice left nine pairs. Changing the outside residues removed them, but the intermediate x in sum_seed.txt had an extra 13 in N₂₇. The verifier changes the lift at 13 and builds the final step D from scratch, including all prime powers needed for the quotient congruences. Only a and D from sum_verify.log are used for the claim. Two independent verifiers confirmed the repaired calculation, including the 725 forms. The initial objection applied to the intermediate lift. No reviewer dissented from the corrected conditional conclusion. The independent reviews support stopping the unit-offset and divisor-sum claims. No conditional argument should be used to assert a pointwise exit.

### Transfer from an affine prime into a denominator

**Pointwise result.** Take coprime positive u,v and a prime r with up+v=hr. Suppose

    r > (u+v)³ h².

If r divides any of the three denominators of a smaller-orientation exit with normalized coprime b,k, then one of the following holds.

1. u=1 and f=v.
2. v=1 and Q=u.
3. (b,k)=(u,v) and f divides h.
4. u=1 and f=v+4sk²/v≤v(1+h²).

In particular some label is at most max(u,h,v(1+h²)). The prime r is computed from p before positing a hit. This is an exclusion, not a guarantee of a denominator using r.

**Proof.** The denominators are sbk, skB and psbB. Since r cannot equal p, it suffices to treat r|N or r|B. First suppose N=r m. Then m<h/(2u), r>m, uf=Ar+v with A=4um−h. A negative value is impossible, zero gives case 1. Otherwise H=rⁱw with i=0,1,2 and w|m². It follows from f|4H+1 that f divides

    Aⁱ+4w(−v)ⁱ.

Its absolute value is at most h²(1+v²/u²)<r/u<f. Thus i=1 and A=4wv. Consequently uf=v(4rw+1)=vfQ, giving case 2.

For r|B we have r|pb+k. If uk=vb the pairs agree and fB=hr, giving case 3. Otherwise set

    t=|uk−vb|/r,   x=min(uk,vb),   V=4sx²+v²,   E=h²+4st².

The following identities also work with any divisor d of gcd(up+v,pb+k) replacing r, defining h,t accordingly. Subtraction makes t integral and uvbk=x(x+tr). Since 2sbk<p,

    2sxt<vh,      uvf=(4sxt−vh)r+V,      f | rE.

For the last relation u(pb+k)=r(hb±t) implies f|r(hb±t). Multiply by 4s(hb∓t) and use 4sb²≡−1 modulo f. No cancellation of a nonunit is needed. More generally for c=gcd(f,d), one gets c|V and f/c|E. When 4sxt≠vh, d/c≤max(uvE,V/c).

In the prime case V<v²(1+h²)≤(u+v)³h²<r, excluding r|f. Hence f|E. Also E<h²(1+v²/x²), and since x is either uk or vb, uvE≤(u+v)³h². The two positive integers uvf and V below r are congruent, so they coincide. If x=vb then uvf=v²(4sb²+1)=v²fQ, giving case 2. If x=uk then u|v², giving u=1 and case 4. This completes the proof. The two zero-coefficient cases were independently checked and both occur in the underlying identity. An initial test of case 4 alone succeeds at 73 and 97 but fails on the entire list of oriented targets at 193.

**Additional restriction in case 4.** Write w=4sk²/v. The summands v,w are coprime since any common prime would divide f and 4sk, impossible from f=4sbk−p and N<p. Thus f divides p²−v², as p²≡−4sk²≡v² mod f. When v is an odd prime, v divides s and cannot divide k. Put s=vS. The exceptional branch has h=4Skt, b=(k+tr)/v, f=v+4Sk². The divisibility f|hb−t becomes f|t(p−v) using v(hb−t)=t(f+p−v). Conversely these identities, positivity, integrality and f<p reconstruct an exit, since f|pb+k and gcd(f,k)=1. In particular F1 at N_v must be possible. Indeed w/4=Sk² divides N_v² since N_v=N−Sk², and Sk²≡−p/4 mod v. Dividing by N_v gives signed ratio −1. Here F1 is only a necessary check for this exception, not an added legal target.

**Application to the earlier obstructions.** With u=5,v=1 and 5p+1=66r, r prime, case 2 would require Q=5. Case 3 requires a divisor of 66 congruent to 19 mod 20. All cases fail at the four controls in affine_denominator.log. For example at p=143271361 the prime r=10853891 cannot divide any denominator in this family. The smaller factor 11 may still occur in pb+k. The two exits (7,179) and (7,150419) have gcd(pb+k,(5p+1)/6) equal to 1 and 11 respectively. At p=9264103016401 the two primes 772008584701 and 386004292351 from p+11 and p+23 are independently excluded. For u=1, v=11 or 23 the direct test at f=v misses, the signed −1 test misses, and case 3 would force f|p+v with f≡−p mod 4v. Then N_v/f is an integer congruent to −1/4 modulo v, contradicting the direct miss. Swapping the first two denominators preserves the excluded primes. These exclusions apply to this family, not all possible three-fraction representations.

**Conditional limit of a finite collection.** For any fixed finite list of coprime positive u,v, Dickson's conjecture implies there are infinitely many primes p≡1 mod 24 for which up+v=hᵤᵥ rᵤᵥ with hᵤᵥ fixed and rᵤᵥ prime for every pair, yet no rᵤᵥ can divide a denominator of any exit. To see this, prescribe x≡5 at 2,3 and x≡2 elsewhere through a cutoff Z, to sufficiently high prime powers. The full small-prime part of u x²+v is then the 2,3-part of 25u+v times the part of 4u+v away from 2,3. This defines hᵤᵥ before choosing Z. Include both shifted forms for every label q≡3 mod 4 through max over pairs of u,hᵤᵥ,v(1+hᵤᵥ²). Choose Z above all these cutoffs, the relevant fixed integers and the number of forms. Pin p to x² as in the preceding construction with exact small-prime parts and preserve the residues of each stripped shifted form modulo q. Every odd prime ℓ of either shifted form at the square input has (ℓ/q)=(−q/ℓ)=1, since −q is a square or inverse square modulo ℓ. A factor 2 requires q≡7 mod 8. The entire cofactor thus has positive character, and so does each individual prime factor when the cofactor is prime. A divisor of W² with residue −1/4 cannot occur. The local admissibility check is the same unit and root count argument as above, merging duplicate forms. Simultaneous primality is conjectural. The transfer theorem now excludes every rᵤᵥ for sufficiently large p. This is consistent with exits using other primes.

**Replays.** Run locally from this directory with assertions enabled. The three search programs offset_seek.py, offset_sum_seek.py and sum_choose.py locate the inputs. The proof checks use those inputs directly. The intermediate CRT seed is preserved so the corrected a and D can be reconstructed exactly.

    for t in offset_cert offset_cross offset_five offset_gcd sum_verify offset_transfer affine_denominator; do
        nice -n 10 python3 "$t.py" > "$t-replay.log" && cmp "$t.log" "$t-replay.log" || exit 1
    done

### Allow the least nonsquare to occur anywhere in the first denominator

**Decision.** The reviewed exclusions above constrain particular prime factors. They give no reason that an exit must exist. Return to a positive, pointwise question that allows both factors and the label to grow. Keep the seed and legal moves unchanged. A hit here is sufficient for the relaxed positive-slope construction at the top, with no new conclusion for slopes restricted to 1 and 2.

**Four exact tests for a restricted exit.** Let f<p, N=(p+f)/4. Call H|N or N|H an endpoint. Since H|N², these are precisely b=1 or k=1 in N=sbk, H=sb² with coprime b,k. Write a for the other factor. At least one of s,a is at most floor(sqrt((p−1)/2)). For each positive t through that bound seek a positive divisor f<p congruent to −p modulo 4t of one of

    p+t,   pt+1,   4t+1,   p²+4t.

In order these encode (a=t,b=1), (a=t,k=1), (s=t,b=1), (s=t,k=1). Put z=(p+f)/(4t), the other one of s,a. Require z≥t to count by the smaller index. Indeed p≡4sa mod f and f is coprime to 4sa. For the first two tests substitute this relation to obtain f|4sb²+1 after cancelling a unit. The last two follow from the earlier fixed-s identity with m=1. Conversely each yields integral Q=(4sb²+1)/f. This combines two earlier searches and proves no existence assertion.

endpoint_four.py matched the complete endpoint lists for seven controls. At 3049 only 10 of 15 smaller exits are endpoints. At 241 the least nonsquare ν=7 fails as t in all four tests even without z≥t. In the second remaining progression p=11995511761=159847921+42·281801520 the indices 11 and 23 both fail without that ordering. But a=22 works with b=1, f=31, Q=17588727. Doubling 11 changes the factored number to p+22 and the modulus to 88. The smaller index 2 also works with a different pair (47,510447311).

**Falsification and next lemma.** Try to retain only ν|N. Requiring an endpoint as well fails at p=2521, ν=11. Exhausting all orientations with f<p leaves precisely (f,Q,N,H)=(31,15,638,116) and (471,27,748,3179) with ν|N. Neither is an endpoint. The broader condition survived a bounded falsification check on 1181 primes p≡1 mod 24 below 100000. This says nothing about its universal validity.

For every such prime p, can one force some p/(4ν)<m<p/(2ν), i in {0,1,2}, h|m² with

    f=4νm−p,    f | (4m)^i + 4p^i h ?

Indeed N=νm and every H|N² has the form ν^i h even if ν divides m. Multiplication of 4H+1 by the unit (4m)^i proves equivalence. This is a stronger sufficient condition for the desired exit. The label f need not be prime. Next compare the three conditions at the SAME m. With D the divisor residues of m modulo f, a miss requires D/D to avoid all three residues −ν/p, −1/p, −1/(νp) since h/m ranges over D/D. Check the identities on both 2521 hits before using them. Seek a contradiction by bounding the union of translates of D, allowing for overlaps and stabilizers. Stop the proposed estimate on the first exact failure, and abandon ν|N as a requirement on the first exhaustive miss. Do not expand the finite scan as evidence for a proof.

    for t in endpoint_four retained_prime; do
        nice -n 10 python3 "$t.py" > "$t-replay.log" && cmp "$t.log" "$t-replay.log" || exit 1
    done

**First check completed.** At 2521 all 57 choices m=58,…,114 and all three i matched exact divisibility. The two hits have (m,i,h,target)=(58,0,116,2) and (68,1,289,122). In particular a proof using only the middle ratio would miss the first exit. Set A=D∪νD. The three tests together say precisely A intersects (−1/p)A. A is the divisor set of N modulo f, so this rearrangement alone adds no expansion. At a miss 2(2|D|−|D∩νD|)≤φ(f) and the same inequality holds on passage to the quotient by the stabilizer of A, counting images there. Next seek an independent lower bound that exceeds this limit for at least one m in the prescribed interval. Multiplication by ν alone permits cycles. A contradiction must use the actual m and f together.

### The retained prime and the size argument both fail in the smaller orientation

**Status.** No change to the starting state or legal moves. The seed in duality.md under “Original slopes and a seed independent of the target” covers existing exits by decreasing H using slopes 1 and 2. The table at the top of this file decreases e with unrestricted positive slopes. Neither forces an exit. The following conclusions concern the missing arithmetic step.

At p=1201, ν=11 every m from 28 through 54 has 2|A| strictly below the order even of the subgroup generated by A. The stabilizer quotient scales both sides equally. At m=28 an exit exists with f=31,H=1232,Q=159. More decisively, revisit p=1672609 from the final-prime obstruction in duality.md. The least nonsquare is 37. Enumerating every H|N² for all 418152 smaller orientations gives 32846648 divisors tested and 83 hits. **None has 37|N**, including H coprime to 37. The two hits retaining 37 in any denominator have (f,Q)=(7,131),(14351,2351). In each, 37 divides the second and third denominators. Independent enumeration agreed. This discards the compulsory ν|N restriction. A finite check for the relaxed any-denominator condition found no failure below 10⁶ or among primes through 10⁷ with ν≥19. These ranges overlap and are not an existence argument.

**Exact alternate formulation.** Fix Q≡3 mod 4, M=(pQ+1)/4. To retain ν anywhere, ask for two opposite divisor residues of M modulo L, where L=Q if ν|M and L=νQ otherwise. The ordinary exit test uses L=Q throughout. Indeed, cancel the gcd of opposite divisors, a unit modulo L, to get coprime b,B with bB|M. Put s=M/(bB), k=(b+B)/Q. Then Q divides 4sb²+1 as 4sbB≡1 mod Q. The denominators are sbk, skB, psbB. Conversely normalize an exit as above. When ν∤M the extra condition is exactly ν|k. If b<B this corresponds to f<p. The earlier swap just interchanges b and B.

**Parking the density approach.** At 1672609 the two eligible Q are prime. In every coset of every even order subgroup larger than order two the distinct divisor residues of M occupy at most half the coset. The order two test itself asks for the desired pair. A more precise algebraic check works. In a coset X of divisor residues defined by x^(2h)=u, 2h|Q−1, let k=|X|, 2≤k≤h. Write c_j for the coefficients of 1/∏(1−x²z), with distinct x in X. There is an opposite pair iff one of the floor(k/2) coefficients starting at h−k+1 is nonzero. To prove this let ℓ count opposite pairs. In (1−u z^h)/∏(1−x²z) cancel one copy of each distinct factor. The numerator and denominator are coprime, of degrees h−k+ℓ and ℓ. Coefficients below h are still c_j. If ℓ>0 and the first ℓ tested coefficients vanished, truncation at h−k would give a polynomial quotient by degree comparison, impossible. If ℓ=0 it already is a polynomial. A single coefficient can cancel. At p=49993,Q=43 the normalized set 2X in the full group has k=17, ℓ=2, c₅=0 and c₆=30. This is a detection criterion. It gives no reason the needed coset must occur. Independent reviewers agreed on this limitation and the restriction k≥2.

### Sharp obstruction to carrying a divisor pair from one failed label

Write M_q=(pq+1)/4. An ordinary M miss at q means there is no H|M_q² with q|4H+1. This is equivalent to no exit at Q=q since N=(H+M_q)/q and gcd(q,H)=1. Fix an exit at Q>q with fQ=4sb²+1, M_Q=sbB, b+B=kQ. Here s is a nonsquare modulo p by the H character argument in duality.md, so s≥ν. For any d dividing gcd(sb,M_q), put

    t=sb/d,   j=(Q−q)/(4d),   z=(fq−1)/(4d)=tb−fj.
    C=t²q−4sjz,   c=3 for odd t, 4 for even t.

These are positive integers. Indeed d divides (Q−q)/4 by subtraction and coprimality with p. As fq=4dz+1, z cannot be a divisor residue of M_q modulo q. Otherwise d times the representing divisor gives an exit. In particular z≥2. Substitution gives

    f C=t²+4sz²,     d C=s(qz+j).

Thus C≥c by reduction modulo four, giving

    t²q ≥ 8νj+c,     d ≤ (t²q−c)(2q+1)/(8c).

The second bound follows from d=(t²q−C)(q/j+1/z)/(4C). Both improve if 2 is replaced by the first missing positive unit divisor residue at q. At d=gcd(sb,M_q) one has gcd(t,j)=1 since M_q/d=tB−pj. The same analysis applies to sB by swapping orientations.

In particular if xy=H with both x,y dividing M_q and M_Q, take d=lcm(x,y), b=gcd(x,y), s=d/b, so t=1. This factorization still gives s nonsquare as H=sb². Thus q≥8ν+3 and d≤(q−3)(2q+1)/24. The bounds are simultaneously sharp at p=10993, ν=5, q=43, (f,Q)=(27,623), x=145, y=29, d=145. Directly M_q=5²·29·163 misses, s=5, b=29, j=1, z=2, C=3. Three independent reviews concurred. In particular, if q is the least positive representative of −1/p modulo 4ν and misses, this full reuse cannot produce a larger exit.

### Two different missed labels can supply a later exit

**Pair test.** Suppose q≤r are ordinary M misses. Let x|M_q and y|M_r. Require both x,y to divide M_Q individually at Q>r, with H=xy and fQ=4xy+1. This individual condition matters. Define

    j=(Q−q)/(4x),   i=(Q−r)/(4y),   z=y−fj,   w=x−fi.
    L=q−4iz=r−4jw.

Then fq=4xz+1 and fr=4yw+1. Thus z,w are positive and neither can be one, by the two misses. Substitution gives

    fL=4zw+1,     QL=qr+4ij.

In particular L≡3 mod 4 and L≥3. Since z,w≥2 and 17 and 25 do not split into two factors congruent to 3 modulo 4, zw≥8. At least one of x,y has a nonsquare prime factor. Consequently

    q+4ν ≤ Q ≤ (qr+(q−3)(r−3)/32)/3 < 11qr/32.

The upper bound follows from 16ijzw=(q−L)(r−L). Equality in the middle bound occurs at p=769, (q,r)=(11,19), (x,y)=(15,13), (f,Q)=(11,71). This argument works with N in place of M by exchanging f and Q. Independent reviewers checked the reconstruction and the finite bound. One supplied the sharper constant and sharp example.

**Converse computed from p.** For each positive L≡3 mod 4 below q choose i|(q−L)/4 and j|(r−L)/4. Set z=(q−L)/(4i) and w=(r−L)/(4j), both at least two. If f=(4zw+1)/L is integral, take x=w+fi, y=z+fj. Test x|M_q and y|M_r. The formulas reconstruct Q=q+4xj=r+4yi, giving the required divisibilities and exit without assuming one exists. At p=54121 the two labels 35 and 47 miss on both sides. Using L=3,i=2,j=1 gives x=129,y=63 and (f,Q)=(59,551). This crosses both labels, but the prefix already succeeds at 7. The example does not satisfy a full-prefix miss hypothesis.

**What a whole failed prefix permits.** Assume all N and M tests through K miss. Then f,Q>K. For x,y dividing both N_f and M_Q, x from an earlier N label and y from an earlier M label would imply f>4x,Q>4y, impossible. The two same-side cases above therefore exhaust this particular pair test. The individual conditions x,y|N_f and x,y|M_Q are equivalent given x,y|H, by M_Q=QN_f−H and gcd(H,Q)=1. On the M side the congruence is p≡−f mod 4 lcm(x,y). On the N side interchange f,Q.

At K=51, prefix_inherited.py enumerates all L,i,j. Compatibility with p≡1 mod 24 gives six rows. Two force an exit at label 3 via H=5. The remaining rows below are necessary for this pair construction and each residue gives the indicated exit. There is no claim that any of these classes actually has a prime missing the whole prefix.

| p modulo step | step | source | q,r | f,Q |
|---:|---:|:---:|:---:|:---:|
|10777|21672|M|35,47|59,551|
|21121|21672|N|35,47|551,59|
|43153|64824|M|47,51|63,343|
|21265|64824|N|47,51|343,63|

The prime 6541736041 misses all 13 labels on both sides, and has residues 21169 and 22081 in the two moduli. It defeats the proposed implication. It succeeds at (111,55).

**Scope correction and stronger obstruction.** If only xy|N_f² is required, the preceding theorem does not apply. Indeed 37|M₅₁ and 160|M₃₉ yield H=5920 and (f,Q)=(119,199) at the same prime, even though 160 divides neither N_f nor M_Q. With individual divisibility one may instead use three factors 4,37,40 from N₇,M₅₁,M₃₉. For fixed H let A be the least integer with H|A². If individual divisibility is desired replace A by its lcm with the factors. Then f≡−p and Q≡−1/p mod 4A. Since min(f,Q)≤√(4H+1)<4A, try just the two least representatives as the smaller label and test divisibility of 4H+1. This uses the earlier inverse test. At p=27420121, K=35 even the relaxed two-factor test and all 939929 triples with individual divisibility miss. The exit (1559,95) uses H=2·3²·11²·17 with all primes present earlier.

**Allowing unlimited products still fails.** At p=555361, K=11 the only nonsquare primes in any of the six earlier shifted numbers are 541 and 941. Each comes from M₁₁. At an exit, some nonsquare prime occurs to odd order in H, so must divide both H and N²/H. This condition is invariant under swapping the first two denominators, as shown in duality.md under “What the last prime has to do”. The direct smaller-orientation tests with H=rh, h|u², N=ru exhaust 5743 and 2876 choices respectively and give no hits. Thus even unlimited products of earlier prime factors cannot furnish H in either orientation. This strengthens the scope of the earlier 555361 control. The exit (15,55) uses H=206=2·103.

**Decision.** The reviewed bounds and the counterexamples rule out a proof that relies on carrying a fixed divisor set from a bounded failed prefix. They do not rule out the any-denominator ν condition or a proof using new factors. Keep the ordinary exit as the goal. No review dissent on the underlying bounds. The stronger interpretation without individual divisibility was rejected by the 37·160 example.

### Forcing a new factor and testing a decrease

**Parity lemma.** Let F be the first positive label 3 mod 4 with (F/p)=−1. Then ν≤F≤3ν<p, since 3 is a square and ν<√p (otherwise divide p by ν and take characters of the positive remainder). Consider N_d and M_q for all labels through F. Each nonsquare prime r can occur in at most one number on each side because differences of the indices are smaller than 4r. Put a link for r between its two vertices when its valuations are both odd. If it has just one odd valuation, attach a loose end to that vertex, even if the opposite valuation is positive and even. The degree counting loose ends is odd only at N_F by (N_d/p)=(d/p) and (M_q/p)=1. Thus the component containing N_F has an odd number of loose ends. This is an unconditional way to locate an unpaired odd occurrence from p.

If a prime occurs on both sides it divides (dq−1)/4 and has (−d/r)=−1. Under misses on both sides, exclude a proposed edge if the forced divisor gcd((t+1)/4,6)·r of the shifted number at either endpoint t already yields a hit from its square. At F=47 this excludes every shared nonsquare at N₄₇ for all possible ν=17,29,37,41,47, by finite enumeration in parity_frontier.py. At p=118801 the sole negative factor of N₁₉ is 13, previously seen at M₁₁. Its component leads to the loose end 8377. Simply requiring a loose end in the canonical s fails. At 118801, 2521, 6541736041 the only loose ends of the respective components are 8377,211,3839047. Each fails the full test for r|s in duality.md.

**Two inverse labels.** When N_F=ru with r a nonsquare prime above √p, take b the least positive inverse of F modulo 4r, c=(Fb−1)/(4r). Then M_b=r m with m=(pc+u)/F<p, and M_{b+4r}=r(m+p). Both m and m+p are nonsquares. At 60601 the first choice has r=5051, b=7347, m=22037 prime and no exit there. The second cofactor has the smaller nonsquare 4591. The two-choice rule in parity_frontier.py survived 14 eligible inputs under 500000. This is only a falsification check on the exact stated branch.

**A proved decrease at F=11.** Set R=(p+11)/12, allowing composite R. It is a nonsquare. Under a miss at N₁₁ the only possible residues R mod 11 are 2 and 6. Among nonsquares 7,8,10 the choices 9R,R,3R respectively give H≡8 mod 11. Set c=4 or 5 respectively for the two surviving residues, b=(4Rc+1)/11. Direct substitution gives

    R≡2: Q=b+4R=6U+5, M_Q=18RU, U=(5p+1)/66.
    R≡6: Q=b=(8U+5)/3, M_Q=8RU, U=(5p+3)/88.

Both U are positive integers smaller than R. Their characters are negative since 18 and 8 are squares modulo p. This also follows by reduction modulo p alone. In particular if R itself is prime, one of the two M labels contains a strictly smaller nonsquare prime. At 2521 and 60601 this gives 211→191 and 5051→4591, and 3361 gives 281→191. Two independent reviews confirmed the arithmetic. Neither regarded the decrease alone as a proof. In the second branch Q<4U is also the least inverse label for U. Stripping the same factor 8 returns R. Also 5 cannot divide R under the miss, since H=15R or 5R respectively then works. The direct split using a factor 5 is blocked.

**Next lemma and stopping test.** Determine whether every prime R>√p from the first negative label with both sides missed through F and b>F either has an exit at b or b+4R, or has a smaller nonsquare prime in m or m+p. Use r=R in the two-label formulas. F=11,u=3 is proved. First attack F=19 with u=5 or another admissible fixed u by the congruences p=4ru−F, Fb=4rc+1. If both labels fail and supply no smaller nonsquare then each cofactor has exactly one nonsquare prime counted with multiplicity, at least r, because it is below 2p<r³. All remaining factors have positive character and product below 2p/r<8u. Enumerate those bounded cofactors before considering primality. Stop on a certified double failure. Even a proof here needs an invariant allowing the smaller prime to be used again without assuming a solution. Reject an iteration returning to its input, as in the R≡6 case. No proof of the final theorem for Lean is available.

**Local replay of this round** from this directory, with assertions enabled.

    nice -n 10 cc -O3 -std=c11 -Wno-nullability-completeness either_factor.c -o /tmp/esc-either-factor-934fd
    (nice -n 10 /tmp/esc-either-factor-934fd 1672609 && nice -n 10 /tmp/esc-either-factor-934fd 1000000 5 && nice -n 10 /tmp/esc-either-factor-934fd 10000000 19) > either_factor-replay.log
    cmp either_factor.log either_factor-replay.log
    for t in either_moments inherited_pair prefix_inherited triple_inherit parity_frontier; do
        nice -n 10 python3 "$t.py" > "$t-replay.log" && cmp "$t.log" "$t-replay.log" || exit 1
    done

First control for the next lemma, obtained by calling first_two(1726201). F=19, r=86311, u=5, c=4. The labels 72683 and 417927 both miss, with smaller nonsquare primes 271 and 2017 respectively. This confirms the branch is nonempty. It does not settle other c or establish iteration.

## Dec 15, 02:07 Pacific round — fixed lifts fail, variable lifts connect the planning graph

**Conclusion on initialization.** The fixed start in duality.md already reaches any existing smaller exit by legal moves. The test left above for choosing what to try next is false. There is a bounded way to change the nonsquare being considered, proved below. It is auxiliary computation before the original moves. It supplies no proof that an exit exists.

**Fixed lifts.** At p=5929517521, ν=13, both ordinary tests miss at 3,7,11,15,19. The first nonsquare label is F=19 and N₁₉=5r with r=296475877 prime. Here c=9, b=561743767. Both inverse labels b and b+4r=1747647275 miss. The two M cofactors are 2·1404359413 and 3·2912745449. In each, only the large prime is negative and it exceeds r. The next cofactor is 4·1483·2472649, with 2472649 negative and 1483 positive. This label still misses. The control 1726201 with c=4 does give smaller primes on both lifts. A second counterexample is p=3661462081, F=11, u=69, r=13266167. The cofactors 1331440763 and 12·416075237 fail in the same way. This preserves the previous u=3 result.

Allow both N and M at their first two labels for each negative prime r. Move to any other negative prime dividing the tested number after removing r once. With no increases, 2521 starting at 211 exhausts {211,131,191} without an exit. One increase works via 211→131→1999→11 and (f,Q)=(31,15). Even allowing one increase fails for p=67424628049. Starting at 2408022431, the four distinct primes reachable are that prime, 14194658537, 13603214431 and 1097. All 16 tests miss. Two increases suffice via 2408022431→13603214431→16374552527→41 and (35,567). These are obstructions to those policies only.

**Bounded reachability in the relaxed planning graph.** Write χ for the character modulo p and K=floor √p. Vertices are every x in [1,p) with χ(x)=−1, including composites. Put I(x)=(4x)⁻¹ mod p in [1,p). An arc goes to any vertex y dividing I(x)+jp for 0≤j<K. These are precisely cofactor choices on the corresponding M label

    Q = ((−p)⁻¹ mod 4x) + 4xj,     M_Q=x(I(x)+jp).

Indeed the least label lies in (0,4x) and gives cofactor in (0,p) congruent to I(x). No assumption of an earlier miss is needed. The graph has directed diameter at most eight.

* Any small negative h≤K can be reached in one arc by choosing j≡−I(x)/p mod h, 0≤j<h. For positive-character h≤K, the very same choice gives an arc to the quotient (I(x)+jp)/h in (0,p). Call it T_h. Modulo p, T_h(x)=1/(4hx) and T_v(T_u(x))=ux/v. This realizes multiplication by any ratio of small positive-character numbers in two arcs.
* For any nonzero t, the shortest cyclic gap among 0,t,…,Kt modulo p is at most floor(p/(K+1))≤K. Thus t≡a/b with 1≤a≤K and 1≤|b|≤K. Apply this to a square root of −1 (raise any nonsquare to (p−1)/4). The sum of the squared numerator and denominator is a positive multiple of p below 2p. Thus p=A²+B² with A,B≤K, B even. Both have positive character. For any odd prime dividing one, p is a nonzero square modulo it, so reciprocity applies. Also χ(2)=1. Hence −1=(A/B)² and −4=(A/(B/2))² modulo p each cost four arcs.
* Apply the signed fraction construction to the desired negative vertex t. Exactly one of a and |b| is negative in character. If it is a, extract a and multiply by 1/|b|, then correct a negative sign by −1. Cost ≤7. Otherwise extract |b|, apply T₁, multiply by a and then by 4 or −4 according to the sign. Cost ≤8. The target t need not solve any equation. Every step uses j<K.

**Connection to actual exits.** At x test N labels f=(−p mod 4x)+4xj and M labels as above. In either case test whether some H dividing the shifted number squared satisfies label | 4H+1. Every existing smaller orientation is detected with **32j⁴<p** on at least one side, even though navigating to x can use larger lifts.

Indeed normalize H=sb², N=sbk, M=sb(kQ−b) with gcd(b,k)=1, using b=H/gcd(N,H). Then χ(s)=−1 by the character argument in duality.md. If χ(N)=−1 use x=N and j=0. If χ(N)=+1 and χ(k)=−1, x=sb is negative and divides both N and M. Since fQ=4sb²+1<16(sb)², one label has j=0. Otherwise χ(b)=χ(sk)=−1. Test N at x=max(b,sk)≥√N and M at y=b. Both vertices are below p. For the smaller lift index j,

    16xy j² ≤ fQ = 4sb²+1,    4x j² ≤ sb = N/k,    16k² j⁴ ≤ N < p/2.

The middle inequality uses integrality. A uniform zero lift for every orientation is false. At p=1033, (111,67) has largest negative divisors below p of N and M equal to 26 and 13 respectively. Both labels exceed four times these bounds, and the swapped first label 9615 exceeds 4p. Other exits at this p exist at lift zero.

**Evidence and review.** Three independent reviewers supported the graph argument or the bridge, with the eight-arc and fourth-root improvements incorporated above. No dissent. The replay checked every negative target from ν and all smaller exits for 73,97,241,1033,1201,2521,3049, plus the original legal route to the first hit in each case. At 5929517521 the first successful N label is 31 with Q=765099039. Its negative vertex N=1482379388 can be reached from 13 by 13→31→1673654139→1482379388. This example uses the known hit to demonstrate coverage. It cannot justify existence.

**Open implication.** Connectivity alone permits a search of all vertices. A pointwise proof still needs an arithmetic reason why at least one tested label succeeds. No change to the legal moves or seed, no final theorem ready for Lean.

**Replay** from this directory with assertions enabled. The C generator is a filtered witness search only. Use the Python replay for the certificates.

    nice -n 10 cc -O3 -std=c11 -Wno-nullability-completeness two19_seek.c -o /tmp/esc19-934fd
    nice -n 10 /tmp/esc19-934fd | cmp - two19_seek.log
    nice -n 10 python3 two19_check.py | cmp - two19_check.log
    nice -n 10 python3 cofactor_route.py | cmp - cofactor_route.log

### Direct arithmetic target for the next round

At a trial common divisor 1≤u<p/2 put a=−p mod 4u, z=a⁻¹ mod 4u and c=(az−1)/(4u). Both labels are 3 mod 4. Then 0<c<min(a,z). **If c divides u, the pair itself wins**, since u divides N_a and H=uc divides u². If a>p, swap as usual. This uses modulus 4sb at a normalized exit, distinct from the square-defect test at 4s in duality.md. It also gives a witness at x=u/c, with M_z=x·c·I(u), c+I(u) divisible by z. Here χ(x)=−1 since H=xc². If c≤K this gives the desired cofactor arc, extracting c when negative or the quotient otherwise.

The following version loses no exits. Relax the size condition on c by allowing one lifted label. At every smaller exit take u=gcd(N,H)=sb. Then b divides u, fQ=4ub+1≤4u²+1, so the smaller label m is strictly below 2u (it is odd). It equals a or z. The other equals its least representative plus 4uj, hence b=c+mj. Conversely any divisor b of u congruent to c modulo either a or z is at least c. Add 4u(b−c)/m to the other label, taking m to be that chosen modulus. H=ub divides u² and u divides the new N. This proves the precise pointwise target, including all positive lifts.

**Failure of an attractive shortcut.** At 16921 the first successful f is 11. Both hits have u=4233, (a,z,c)=(11,10775,7). The actual b are 51 and 249, both 7 mod 11. Neither gives lift zero, and 7 does not divide 4233. Switching to u=58 gives c=2 and (15,31). The replay checks the exact equivalence for zero-lift captures among smaller orientations, including the first-label failure.

**Next lemma and stopping test.** Attack the pointwise divisor condition at u before choosing any winning state. Test the proposed strengthening that a pair minimizing H over smaller exits has b<min(f,Q), hence c|u. First try reducing b≥m to a smaller divisor of u in the same class, then allow changes of u using a common factor with the previous u. For falsification, enumerate H in ascending order only until the first valid H and check every tie. Stop at one certified minimum with no zero-lift representative. This would rule out only that minimization principle. Even if true, it would be a reduction conditional on existence. For an unconditional proof the minimum must instead be taken over all trial u, e.g. prove that the minimum of c/gcd(c,u) is 1, or force a divisor in one of the two residue classes above. Do not treat graph coverage or a minimum over an assumed nonempty solution set as proving existence.

    nice -n 10 python3 inverse_defect.py | cmp - inverse_defect.log

### Minimum H test closed in the same round

The proposed minimization fails. The initial control through 500000 found no failure. To force a positive lift take H=13³, f=11, Q=799 and impose p≡−11 mod 676, p≡1 mod 24. This is p≡2017 mod 4056. For each h<2197 and d≡3 mod 4 dividing 4h+1 eliminate p≡−d modulo four times the product of primes of h raised to half their exponents rounded up. The survivor p=6305041 is prime. Independent direct replay of N² mod h for every label and h≤2197 gives just (11,799), with u=169, b=13, (a,z,c)=(11,123,2). The necessary lift is 1. Yet u=403 gives (1103,19,13) with 13 dividing 403. Stop the minimum-H argument here.

    nice -n 10 python3 minimum_exit_seek.py | cmp - minimum_exit_seek.log

**Exact next lemma.** Remove the requirement that the opposite residue divide the particular factor u. For Q≡3 mod 4 and M=(pQ+1)/4, any v|M with c=(−v mod Q) dividing M suffices. Cancel gcd(v,c) to get coprime opposite divisors with product dividing M. Conversely this criterion detects exactly those hits admitting a pair with at least one divisor below Q. For Q=z and M=u·I(u) the earlier c equals −I(u) mod Q. Thus this is an enlargement of the p-only defect test. A no-exit assumption excludes every one of these divisibilities at every Q.

First determine whether the *least successful Q* must admit such a small divisor. Compare D={v mod Q : v|M} with D₀={v : v|M, v<Q}. Try to reduce a pair with both entries ≥Q by cancelling common factors or changing the split of M before changing Q. Stop on one certified first Q with D∩(−D) nonempty and D₀∩(−D) empty. A positive statement here would be conditional. The pointwise goal is to derive D₀∩(−D) nonempty at some Q from p alone, or retain full D if the restriction fails. The eight-arc graph is available for choosing factors. Reordering the same exhaustive search is insufficient.

## Dec 15, 02:46 Pacific round — first Q obstruction and an exact decision at 35

**Answer to the pending test.** The least successful Q need not admit a divisor below Q. At p=157321 both Q=3,7 miss. At Q=11, M=3·17²·499. Only 1 and 3 are small, with neither 10 nor 8 among divisor residues. After cancellation the sole pair is 51+499=50·11. This is the earliest possible Q by the earlier 3 and 7 arguments. At p=54365809, Q=43 is first and 3769+5347=212·43 is the only reduced pair. Even 3769²>M/43.

The objection persists after simultaneous failures. At p=2415658249 every N and M label through 31 misses, as does N₃₅. At Q=35 the prime factors of M are 3,3,113,181,114827. The small divisors are 1,3,9. The only reduced pair is 113+114827=3284·35, with s=1629, f=2377223. The exact denominators are (604508868,614282652972,51059791790269192071). The original seed and legal moves are unchanged. The pair (101,109) at p=67424628049 also gives a first M hit at 35 with no small divisor, but N₃₅ succeeds there too. Stop the proposed small-divisor restriction.

### Exact classification for every Q=35 test in this branch

Put M=(35p+1)/4=3R. Then R≡3 mod 35. The units modulo 35 are uniquely 3^d or 6·3^d with −5≤d≤6, since 3 has order 12, 6 has order two outside that subgroup, and −1=6·3⁶. Call the latter prime occurrences negative. Use multiplicity. If there are none the test misses. Otherwise let T be the sum of all |d| in R minus the smallest |d| on a negative occurrence. **There is a miss exactly when at least one of the following holds.**

1. T≤4.
2. At most one prime occurrence of R differs from 1 modulo 7.
3. Removing residues 1 modulo 35 leaves exactly 31,31,33.

**Proof by finite closure.** An opposite pair is equivalent to a signed product of prime occurrences equal to −1, each exponent in {−1,0,1}. This follows by cancelling a common divisor, and conversely putting the two signs on opposite sides. Reserve the first 3. Process R in any order. Track its product modulo 35, its set S of signed products, the sum of absolute exponents clipped at 11, the minimum on negatives with sentinel 7, the number of exceptions modulo 7 clipped at 2, and the sorted nonidentity residues while they can still match case 3 (a dead state otherwise). Start at (1,{1},0,7,0,empty). For each of the 24 possible next residues v replace S by S∪vS∪v⁻¹S and update the other fields literally. The clip at 11 is safe because the minimum removed is at most 6. Closure in q35_opposition.py gives 3365 distinct states, 134 with product 3. In each such state S avoids −1,−3,−1/3 exactly under the stated miss conditions. The enumeration is over arbitrary residue lists, with no prime-size or length cutoff. A reviewer independently checked the equivalent exception using absolute exponents and the product constraint. This is a finite computer-assisted proof, not a Lean verification.

**Direct proof for the subcase 9|M.** Write M=9V, V≡1. Recompute T on V. Aside from the all-positive case a miss occurs exactly for T≤3 or all primes of V congruent to 1 modulo 7. Indeed there is an even number of negatives. Using an odd number of them with a signed exponent sum between 4 and 8 suffices since the two reserved 3s adjust by up to two. If T≤3 the triangle inequality precludes it. When all V factors are 1 modulo 7 the two reserved 3s cannot reach −1 modulo 7.

Let a be the largest negative magnitude. A single a≥4 wins. For a=3 every positive magnitude must be 0 or 6 on a miss, since adding any of 1 through 5 wins. The sum of the magnitudes of any two other negatives must also be 0 or 6. With at least four negatives, all others therefore have magnitude 0 or all have magnitude 3. Total exponent zero modulo 6 excludes the former, and with just two negatives forces the other magnitude to be 3 as well. These allowed factors are all 1 modulo 7. For a≤2 every positive magnitude is at most 3−a or addition wins. Start with a, omit a minimal other negative, add positives singly then remaining negatives in pairs, always choosing nonnegative contributions. Each increment is at most four. If T≥4 the first crossing lies in [4,7] as required.

**Controls.** For the two-3 rule, 9649 misses at T=3 and 2521 succeeds at T=4. For the general rule, p=33937 realizes the isolated exception with R=31²·103. The verified simultaneous N,M misses through 35 include 27420121 (all positive), 1433771161 (small T alone), and 55575034321 (the modulo 7 exception alone). There is no implication from those earlier failures to universal success at 35.

### What remains of the general strategy

Two reviewers checked the switch argument. For any W|M_Q split W=sbB with b≡B modulo Q minimizing s, permitting a common factor. On a miss the divisors of s are distinct modulo sign. Otherwise cancel a common divisor in a collision and put its coprime parts on opposite sides. Equality decreases s, opposition wins. Also s is squarefree by moving a repeated prime to both sides. In the unit group modulo sign let A be the divisor residues of s and T the residues t²/(bB) for t|bB. Then A/A∩T={1}. Indeed t=c(B/d) for c|b, d|B, so swapping c,d changes the ratio by (d/c)² and a collision would allow the same transfer. Hence |A/A|+|T|≤φ(Q)/2+1. Along any chain of such swaps with c,d increasing by divisibility, distinct squared ratios Z give disjoint translates of A by the same argument applied to the difference of two steps. Thus |A|·|Z|≤φ(Q)/2. Both bounds are attained on the miss p=241, Q=15, W=8 with (s,b,B)=(2,2,2). No strict improvement follows from counting alone.

A related pointwise test uses K, the subgroup of squares of the units modulo Q. If M=L C and squared divisors of L cover K, a miss forces all primes of C into a single index-two subgroup excluding −1. Otherwise their classes modulo K span the class of −1 in the elementary binary quotient. Pick a product u|C in that class and t|L with t²≡−1/(4u). Then H=u t² is a hit. Conversely, separation from the span gives the asserted subgroup. The coverage hypothesis matters. At p=2689, Q=7, M=2·13·181 the inclusion-minimal u with −u square are 13 and 181, but only u=26 and 362 work. At p=169807029841, Q=23, each minimal choice needs the additional factor 6. Both are first successful Q. Keep the full divisor test.

**Review decision.** Reject both minimization shortcuts. Carry forward the exact Q=35 classification and the sign constraints, with no dissent on the conclusions. These statements concern label selection, not a relaxation of the legal descent. The unproved step is still forcing one exit from p alone.

**Replay** with assertions enabled from this directory.

    nice -n 10 python3 opposite_first.py | cmp - opposite_first.log
    nice -n 10 python3 q35_opposition.py | cmp - q35_opposition.log

**Next lemma and stopping test.** Move from fixed 35 to Q=35w with w≡1 modulo 12. Then M_Q=3R, R≡3 mod 35, so the classification decides opposition projected modulo 35. For a constructive starting family choose a positive v≡−1 modulo 35 coprime to 105p, and take w≡−(35p)⁻¹ modulo v together with w≡1 modulo 12. This forces v|M_Q for odd v. For instance v=139 always works for these p. The missing information is exactly in the kernel of reduction of units from Q to 35. Write C=M_Q/v. A sufficient lift is a signed divisor ratio of C equal to −1/v modulo Q. First test whether changing v and the representative w is actually more than searching a preselected solution. In particular a single v retained in a normalized pair can discard solutions. Use the stronger sufficient criterion that the signed ratios of C mapping to 1 modulo 35 have size exceeding half the kernel **in each of two disjoint multiplicative blocks** of C. Their product covers the kernel by intersection. Seek a deterministic arithmetic source of both blocks, or disprove this density route by bounding their possible sizes using τ(C²). Stop the density proposal if the size bound obstructs every admissible choice for a single p. Do not infer full lifting from the projected sign. No proof ready for Lean.

**Immediate stopping control.** The preceding fixed-base lift already fails at 73. The complete smaller-orientation enumeration, with swaps, has only Q=3 and 23. Neither is divisible by 35. This rules out choosing any multiple of 35 universally, even with arbitrary v and no density condition. Keep the 35 test local.

**Next open step, with Q free.** Keep the entire square class of the omitted factor. For M=M_Q let K be the subgroup of squares and t the binary dimension of the units modulo K. Take any inclusion-minimal product u|M representing the class of −1. Partition the remaining prime occurrences of M/u into blocks B of length at most t+1. In K form A(B) from residues of divisors of B² lying in K. We need the product of the A(B) to contain −1/(4u). This retains the neutral factors that the simple square-root test dropped. Allowing every such u and partition is exact. Indeed strip u from the squarefree kernel of H and partition the remaining kernel into minimal zero-sum subsequences of binary classes. Each has size ≤t+1 by linear dependence. Put all remaining occurrences into singleton blocks. The square part of H can be distributed within the available multiplicities. Conversely u times any chosen product divides M².

Seek a pointwise contradiction to failure using the block sizes. If a partition fails, its product set has a proper stabilizer J in K, and Kneser forces Σ_B (|A(B)J|/|J|−1) ≤ [K:J]−2. For the same u, every partition would have to fail. Determine whether the separate possible stabilizers can be replaced by a single proper subgroup satisfying all these inequalities or whether changing the partition rules out different subgroups without forcing a hit. Test only true misses where the class of −1 is generated, starting with the simultaneous controls above and the prime 12841 at Q=11. Stop the common-subgroup claim on the first exact counterexample. If it holds, use it to constrain prime factors across Q, with Q unrestricted. A size inequality at one chosen Q does not prove that some Q succeeds.

## Dec 15, 03:16 Pacific round — the common subgroup and the next shared factor

**Verdict on the pending lemma.** For prime powers Q≡3 mod 4 one subgroup works simultaneously for every omitted u and partition at that Q. For general composite shifts the assertion is false, even on an actual prime and even for a single u. The criterion below also limits which factors can return at different labels. All results concern deciding an exit from p before making the original moves. The fixed start still covers every existing smaller exit. Existence is open.

### Common period theorem for prime powers

Let G be the units modulo Q, K their squares, S the set of signed products of all prime occurrences in M=(pQ+1)/4 using coefficients −1,0,1. Assume −1∉S. A negative occurrence means a nonsquare in G. If there are none, the class of −1 is unavailable. Otherwise their number n is positive and even. Here G={±1}×K with K cyclic of odd order. Let J be the stabilizer of S in G. It is contained in K, since every even-order subgroup contains −1. It is proper in K, since a negative occurs. Work in G/J and write d=|K/J|. No negative can project to −1. Every full signed subproduct has trivial stabilizer in this quotient, since any period would persist on multiplying by the signed sets of the remaining occurrences.

For a partition as in the preceding open step, u is one negative occurrence. Dividing A(B) by the product of the block entries gives the signed products in that block having the sign of that product. Strip the signs to get a set in K/J. This translation preserves sizes. The selected signs multiply to minus. Their product therefore omits the identity in K/J. More generally, on a list of negative pairs we may select odd parity in one pair and even in the others, with the same omission. Unused entries may be set to zero.

**Proof of the common bound.** Score a set by its size minus one. Suppose the sum of the block scores in K/J is ≥d−1. By Kneser the product has a proper nontrivial stabilizer H, say |H|=h≥3. The sum of the scores projected further modulo H is at most d/h−2. Call factors inside ±H internal. For each singleton or pair, its score is at most h times its further projected score plus the score from its internal entries alone.

Here are details for that inequality. A singleton is immediate. For a pair with just one internal factor the identity fiber consists only of the internal choices for the usual block test, and the other fibers have at most h elements. For an odd negative pair one can instead use size ≤4 and projected size 3 in this case. Fully internal blocks keep their score. With both external, each ordinary pair projects to at least three points (the two nontrivial singleton choices and their product, including identity). Mixed and negative pair scores are at most 5 and 4 respectively. Odd negative pairs have score ≤3 and projected size ≥2. Two positive factors have score at most 8. The only possible problem is h=3 and projected size 3. Then the full positive pair support has ≤9 elements and odd size by inversion symmetry. Size 9 fills three H cosets, impossible by aperiodicity. Thus its score is ≤6.

Summing would give internal score ≥(d−1)−h(d/h−2)=2h−1. But the unrestricted signed product on the internal factors lies in ±H and is aperiodic there. Each internal selected set has size at most that of its unrestricted signed block. Kneser bounds the sum of these scores by 2h−2. This contradiction gives the promised common J. The proof applies to every partition simultaneously even if the stabilizers of the individual partition products differ.

**All positive entries can be combined.** For the negative pair test take the one block B of all positive signed products, b=|B|. Define δ=h|πB|−b where π reduces modulo H. Its score excess over h times its projected score is h−1−δ. If the bound failed, the internal negative score would therefore be at least h+δ. The full signed product U of those internal negative entries has size at least h+δ+1 by aperiodicity. Each of its two sign fibers has at least δ+1 elements. Each occupied H coset in B has at least h−δ points. Pigeonholing their products fills both signs of each such coset, giving the forbidden period H for BU.

Write each negative projection as −x with x in K/J. Let c be the largest multiplicity of x up to inversion. Pair the n negatives, making min(n/2,n−c) pairs of different inversion classes. If one class is a majority, match all outsiders with it. Otherwise sort by class and pair the two halves positionwise. Even parity in a pair gives score 4 for different classes, 2 for equal classes. Odd parity reduces one score by one. Thus every miss with a negative factor requires a **single** quotient with

    b + n + 2 min(n/2,n−c) ≤ d.

Also every x and every product of the remaining negated entries after one omission must avoid B. These tests use the same J. The bound is attained at p=193, Q=23 and p=35401, Q=19. At p=650488317649, Q=43 the smaller quotients fail by overlap. At d=21 there is no such overlap but the score is 25. This forces an exit missed by pair_bound.py. At p=5929517521, Q=27 the score permits a genuine hit. On the preexisting 333 selected inputs at eight prime labels through 47 the M-only test certified 177 hits versus 112 for the older test. All 65 additions in that selected comparison already follow from positive support overlap. No additional gain from the score alone is claimed on that file.

### Why the unrestricted common-subgroup claim fails

Take Q=31395=3·5·7·13·23. Put

    D=211·991·8191·35491·36871,   V=673·347·607·887,
    M=D⁴ V·251·x,   p=(4M−1)/Q.

The last line of common_period_seek.log specifies x (173 digits) and p (256 digits). Both are certified primes, p≡1 mod 24. The certificate uses 2²¹⁰|x−1 and 3²¹⁰|p−1. For each candidate n and corresponding prime power F, the order check with base 3 implies every prime divisor is 1 mod F. Since n<F³, a composite would be (aF+1)(bF+1) with ab<F, hence a+b≤F and a+b≡(n−1)/F mod F. The discriminant test rules out that possibility. The search used probable primes only as filters. Replay needs no primality oracle.

Use the homomorphism κ(y)=(y mod 3,y mod 5,y³ mod 7,y³ mod 13,y¹¹ mod 23). Its kernel N lies in K and has order 99, with K/N of order 4 and exponent 2. Each D block has A(D)=N. The keys of the four occurrences of V are, in order,

    (1,3,1,12,1), (2,2,1,1,1), (1,2,6,1,1), (2,2,6,1,1).

The other two keys both equal (2,1,6,12,22). A signed product equal to −1 must use exactly one of those two by the last coordinate. The fourth coordinate then forbids 673. The first and third coordinates force all or none of the other three V factors. Either way the second coordinate cannot be 4. Full replay finds 6138 signed residues excluding −1. A rejected earlier design with fourth coordinate 1 instead of 12 gives a hit and is retained as a negative control for the obstruction.

Fix the legitimate minimal omission u=251. For any proper J≤K put e=[N:N∩J]. Four D blocks contribute 4(e−1). If [K:J]≤2e and e>1 this alone exceeds [K:J]−2. At index 4e the four V singletons add 4, since their squares project nontrivially outside N. At e=1 and index 2 any line J/N missing the common square class of the V factors also fails. For the remaining line take all four V factors together. Their product is a square outside that line, so the score is positive at index 2. The unused x can always be a singleton. All blocks have length ≤6 as required. This is a counterexample to a common quotient for the partition inequalities, not to Erdős–Straus.

### Pointwise restriction on factors shared across labels

For any prime-power Q≡3 mod 4 take a block L|M of positive prime occurrences. Before quotienting, let B be its signed ratios and D=K∖B. Suppose D has no triple x/z,x,xz with x,z in K and z≠1. Then a miss has exactly the following alternatives.

* All prime factors are positive.
* Outside L there are exactly two negative occurrences −x,−y with x,y∈D and xy=(4L)⁻¹ mod Q. Every other residual prime is 1 modulo Q.

Indeed, fixing one negative −x, any positive signed product z of the remaining residual entries would require x/z,x,xz all in D. Thus z=1. This settles the positive factors. Two other negatives would have both their product and ratio equal to 1, forcing them to be −1 by odd order of K. This is impossible on a miss. The converse follows since an odd choice uses exactly one of the two negatives. This argument only needs the no-triple condition at centers x with (4Lx)⁻¹∈D, since the complementary product provides the second element.

**Cross-label consequence.** For each residual positive prime r in the second alternative, r=1+mQ with m even, m≥2. The next M label divisible in its shifted number by r is Q+4r≥9Q+4. The first N label with that factor is Q⁻¹ mod 4r, explicitly 3+m(3Q−1)≥6Q+1, since Q times this integer minus 1 equals r(3Q−1). Thus all such factors are excluded from *both* earlier prefixes, with the displayed extra ranges. Both lower endpoints are attained by r=23 at p=71233, Q=11, L=3. This is an individual M miss, not a claim of earlier misses at 71233.

At Q=11, L=3 the only negative pair of residues is (2,6). At Q=23, L=6 it is (5,14). If both M labels miss with negatives, the restrictions on extra powers of 2 and 3 force p≡1 mod 144. At Q=43 and L=47·181·23 the holes are 14,25,31,40 and the only pairs are (3,29),(12,18). The branch requires L|M. It is not a universal condition.

**Jury and scope.** Independent reviews supported the prime-power proof, the composite obstruction after correction, and the no-triple test. The composite witness changes the route. Use the common quotient for prime powers only, and keep individual partition tests elsewhere. No dissent on the corrected statements. No successful exit is assumed in the initialization. The missing implication remains that some label must succeed. No final theorem is ready for Lean.

**Replay** from this directory. The optional common_period_seek.py regenerates the large prime candidates. The independent arithmetic verification reads the saved line.

    for t in common_period_cert common_prime progression_holes; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### A size bound for each prescribed set of parities

The following strengthens the pair argument and also works at N. In {±1}×K′ with K′ of odd order d assume only that the unrestricted signed support is aperiodic. This passes to every sublist. Take B the signed support of the positive occurrences of a sublist, b=|B|. For the negatives write −x with x∈K′. No x can be 1, since that single occurrence would introduce a period. Partition the negatives into singletons and pairs. Prescribe even or odd usage in each block, strip signs, call the resulting set C_i and put s_i=|C_i|−1. The singletons give {1} or {x,1/x}. The pairs give {1,xy,x/y,y/x,1/(xy)} or {x,1/x,y,1/y}. In odd order the two scores differ by exactly one. Then

    |Z| ≥ b + Σ s_i,       Z=B·∏ C_i.

**Proof.** Induct on d, with d=1 immediate. First handle Z proper. Aperiodic Z follows from Kneser. Otherwise take its period H of size h with 1<h<d, projection π and δ=h|πB|−b. Call a negative block internal if all its x lie in H. Every other score is at most h times the projected score. Indeed an even pair projects to at least three points and an odd pair to at least two, with scores upstairs ≤4 and ≤3. Singletons are immediate. Kneser downstairs pays all such scores with δ to spare.

If the sum k of the internal scores exceeds δ, the internal blocks are nonempty. In {±1}×H their full signed support U is aperiodic. By induction with positive support {1}, one sign has at least 1+k points and the other at least k by flipping one block. Every occupied H coset of B has at least h−δ points. Thus BU fills both signs of every occupied coset by intersection. This gives a period H of an unrestricted subproduct, impossible. Hence k≤δ. Finally, if Z is full and there are negatives, flipping one block gives a proper product, since otherwise the unrestricted subproduct would be the whole group. The proper case at this same d loses at most one in the score and proves the result. With no negatives it is equality.

**Two reserved negatives.** Use the M quotient above. Split positives into a reserve of signed support B₀ and the rest of support B₁. Put D=K′∖B₀ and D_x=xD∩x⁻¹D. Reserve two negatives −x,−y. The remaining even support lies in D_x∩D_y, since using either reserved negative in either orientation must still miss. The remaining odd support lies in D∩D_{xy}∩D_{x/y} using neither or both. For m=n−2 remaining negatives with largest inversion multiplicity c (zero if empty), pair as many different classes as possible and choose all even. Therefore

    |D_x∩D_y| ≥ w = |B₁| + m + 2 min(m/2,m−c),
    |D∩D_{xy}∩D_{x/y}| ≥ w−1    if m>0.

Here |B₁|≥1+2a for a leftover positive occurrences outside J by Kneser, since their unrestricted product is aperiodic. In particular at J=1 one can count every leftover positive occurrence whose prime also divides M_s at s≠Q below 9Q+4 or N_f below 6Q+1, by the preceding isolation argument. At nontrivial J count only r with r^|J|≠1 modulo Q.

At p=2977252817977, Q=43, M=29·73·89·181·463·2027, the earlier global inequality permits d=21 with score 17, and excludes the smaller quotients. Reserve every positive and take x=13,y=40. The available set is {1,6,36}, but w=5. The forced exit has f=5711,H=61393. Exact fractions give denominators 744313205922, 388026197452958140362, 95288369178134609877709181. The even size test still permits the actual exit at p=5929517521,Q=27. This is a sufficient test only.

**N side.** For a prime power f≡3 mod 4 coprime to p, N=(p+f)/4, the target for signed products is −p since H|N² must satisfy 4H≡−1 mod f. Assume it misses. Divide by the full signed stabilizer. If the sign collapses, the quotient of odd order d misses two distinct inverse residues, so 1+2a≤d−2 for a nonidentity occurrences. Otherwise use the split quotient above. With n>0 negatives and largest inversion multiplicity c, the target has parity opposite n since N≡p/4. Choose even pairs and an odd singleton if needed, then flip one block. The score bound gives

    b+n−1+2 min(floor(n/2),n−c) ≤ d−2  for n odd,
                                ≤ d−1  for n even with p projecting to 1,
                                ≤ d−3  for n even otherwise.

For odd n the target is a nonidentity positive on a miss. For even n the two holes merge only when p projects to 1, and otherwise the left side is even. The n=0 case has no block to flip. The bound for odd n is attained at p=2521 and 60601, f=11. At p=433,f=19 the sign really collapses. The assertion concerns the original family 2 test alone.

### First composite negative label with a forced factor 2

Return to the first label F≡3 mod 4 with negative character modulo p. If composite it is 3ν, with ν the least positive nonsquare, a prime ≡1 mod 4. Indeed F≤3ν and it contains a negative prime ≥ν. Consider ν≡5 mod 8. Then F≡7 mod 8 and N_F=2R. The unit group modulo F is C₂×C₄×K, where |K|=h=(ν−1)/4 is odd. The target −p is negative modulo 3 and a nonsquare modulo ν by reciprocity. The same is true of 2. Hence exactly one of 2 and 1/2 has the target's two-primary component. Reserve that orientation. If the signed products of R with trivial two-primary component cover K, the label succeeds. In particular F=15 always succeeds on this branch.

**Short relation.** Project K further to any odd quotient. Call an occurrence active when its odd projection is nonidentity. Any five active occurrences contain a signed subword of length ≤4 trivial in C₂×C₄ and nontrivial in the odd quotient. For a proof assume no such subword and write the components additively. Zero in the two-part is excluded by a singleton. Each involution occurs at most once since the sum and difference of two would both have odd projection zero. Orient order-four entries to x or y, representatives up to inversion, with z=2x=2y. All copies of each have identical odd labels by differences. Four copies are impossible. Two of each are impossible by 2x±2y. Two x forbid z and forbid having both other involutions v,v+z. In each relation flip one involution, which changes the odd sum. The same holds for y. If both x,y appear they forbid v and v+z since x±y are precisely these two involutions. Thus with both types there are at most four entries, with just one type at most three copies and one involution or one copy and three involutions, and otherwise at most three.

**Bound on a miss.** Among disjoint signed subwords of length ≤4 trivial in the two-part, maximize the size of the product of their independent choices {1,w,1/w} in K. Break ties with the fewest subwords. Its support A is proper on a miss. Let J be its period of order j and d=h/j>1. In K/J the product is aperiodic, symmetric and proper. At most (d−3)/2 blocks are nontrivial there by Kneser. For blocks entirely projected to identity, take them first. Each must strictly grow the product or could be deleted, and symmetric subsets of J containing 1 have odd size. Thus at most (j−1)/2 such blocks occur. Five unused active occurrences would allow another block enlarging A by the short relation. Consequently for some proper J,

    #{r in R counted with multiplicity : r^(4j) ≠ 1 mod F} ≤ 2(j+d−2).

**Review decision.** A reviewer found that a shortest maximizing list can have a block generating J that vanishes on projection. For example in C₂×C₄×C₁₅ two occurrences with the same order-four component and odd components 1,6 have only the neutral difference ±5. Discarding such blocks from the occurrence count was unjustified. The corrected argument counts them inside J by strict growth. The second reviewer agreed with the correction. For prime h, j=1 and the bound is 2h−2. At F=39 this is sharp even for an actual first negative label. Both p=355609 and 451609 miss there, with R=2³·5557 and 2³·7057 respectively, all four active. These examples concern this label only. Neither establishes misses at every earlier label.

**Replay** from this directory with assertions enabled. The scripts check the counting tests against actual signed supports and the divisor condition. The short-relation replay also checks all five-entry active lists up to inversion for F=39,87.

    for t in common_period_cert common_prime progression_holes center_holes parity_size first_three; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### Applying the preceding labels at F=39

Assume F=39 and that both ordinary tests miss through 35. Thus ν=13 and p is square modulo 19. The two sharp examples above already succeed at earlier labels. In fact a miss at N₃₉ leaves only

    p≡241 or 1081 modulo 1560.

Indeed the two tests at 3 exclude p≡2,3 mod 5 by H=5. There remain twelve classes, combining p≡1 mod 24, p≡±1 mod 5 and p mod 13 in {2,5,6,7,8,11}. Residues 6 and 11 force 26 at N₇ or M₇, so H=26 works. For p≡4 mod 5, residues 2 or 7 force 195 at N₁₁ or M₁₁ and H=195 works. Corrected 17:06 Pacific. Residues 8 or 5 instead force 130 at N₃₁ or M₃₁ respectively. Write that number as 130R, so R≡t/520 mod31 with t=p or 1 respectively. A divisor H=hR^e with h|130², e=0,1,2 and 4H≡−1 mod31 exists for every unit t except 11,24,27 (first39.py). Those three are nonsquares modulo 31 and F=39 makes p square there. The previous 260 claim failed for p≡9 mod16. For p≡1 mod 5 the factor 10 divides N₃₉. For 5 or 8 modulo 13 the target −p modulo 39 is already in the signed support of 2 and 5. This leaves the two classes stated.

**Exact N₃₉ decision on these classes.** Write A=(p+39)/40 and s=p mod 39, respectively 7 or 28. For any divisor r|A the signed support of 2,5,r,A/r is available. Testing the 24 units for r, this misses −s only at 1 and s. As s² is neither, a miss requires exactly one prime occurrence of A congruent to s, all others 1 modulo 39. This also suffices by the signed test on 2,5,s. In particular p≡1 mod 16 and every prime of A is 1 modulo 3.

**Coupling with 19.** At 241 mod 1560 put W=N₁₉/65, t=p mod 19. At 1081 put W=M₁₉/65, t=1. In either case W≡t/260 mod 19. For every r|W the signed support of 5,13,r,W/r must miss −t. Among square t this leaves only

* t=17, with divisor residues in {1,13}. Ignoring 1, the prime occurrences are exactly [13].
* t=1, with divisor residues in {1,3,9,13}. Ignoring 1, the prime occurrences are [3], [9,13] or [3,3,13].

For the second row use 3·9, 9², 13² and 3³ outside the allowed set, and W≡3. All lists pass the full signed test. At 11 the paired occurrence of 13 is in M₁₁ in the first class and N₁₁ in the second. Its residue 2 forces the inverse 6 by the earlier 11 classification. On the N side this also forces p≡1 mod 11.

**Controls.** At 79161092641 both ordinary tests really miss through 35. It lies in the first class and succeeds at N₃₉ because 2803 divides A and has residue 34 mod 39. At 12199750201 both tests already succeed at 35, so using that as a full earlier-miss example would be wrong. Replay with nice -n 10 python3 first39.py | cmp - first39.log.

**Next lemma and stopping test.** On these two classes consider A, W and the companion at 11 divided by 39. The last must have precisely one prime occurrence 6 mod 11 and all others 1. Test whether these simultaneous lists together with the earlier N and M misses force a hit at M₃₉ or N₃₉. First use their exact linear identities and congruences at 3,5,7,11,13,19,23,31, including repeated factors. Stop this implication at the first certified prime with F=39 where all ordinary tests through 39 miss. A surviving congruence class alone does not refute it. If the exact lists remain compatible, pursue a variable new label built from the exceptional factor of A, rather than extending a fixed cutoff. The wider question is how a forced negative factor and two earlier labels can constrain the same residual product when F varies. Neither the two-class result nor closing F=39 would prove universal existence. All tests refer to the unmodified exit condition. No full theorem is ready for Lean.

## Dec 15, 03:46 Pacific round — exact stopping witness and variable exit

**The proposed implication fails.** At the certified prime p=2783747959441, F=39, p≡241 mod 1560, both ordinary tests miss at every label from 3 to 39. The complete factorizations and divisor counts in joint39_cert.log verify this independently of the candidate search. The three required lists coexist. A=69593698987 is prime, W=10706722921 is prime, and M₁₁/39=331·593020907. At f=43 the direct test succeeds with H=364027. This is a counterexample only to the cutoff. Stop expanding it. The auxiliary joint39.c checks congruences and joint39_seek.c located the witness. Neither filter is needed to certify it.

### A stronger obstruction to keeping the exceptional factor

Let d≡3 mod 4 be positive, N_d=ur with r prime, p=4ur−d prime as usual. Suppose the direct N_d test misses and

    r > d(d²+1)u².

An exit in this family has r dividing at least one denominator **if and only if** some positive t satisfies

    t | u²,     d | (ur+t)²,     d+4t | (u²r/t + 2u).

This sharpens the earlier affine denominator bound in this direction. If d is squarefree, the middle condition forces t/(ur)≡−1 mod d, a signed ratio since t divides (ur)². The sign test alone is only necessary. The three conditions work without squarefreeness.

**Proof.** Swap the first two denominators so f<p. Write N=(p+f)/4, H=(fQ−1)/4, M=(pQ+1)/4, Y=N²/H, N′=NM/H. Then f(4N′−p)=p²+4Y. Since N′H=NM and r≠p, retaining r requires r|N or r|M.

If N=r m then u≤m<2u. Equality is the assumed miss. Otherwise v=m−u is in [1,u), f=d+4rv, H=r^i z with i=0,1,2 and z|m². For i=0, 4z+1<f. For i=1, f divides v−dz, of magnitude below f. Equality v=dz gives f=d(4rz+1)=dfQ, impossible. For i=2, f divides 4v²+d²z, positive and below 4u²(1+d²)<f. This excludes r|N.

Now r|M forces dQ=4rc+1 for a positive c. Put t=(f−d)/4, so N=ur+t and dH=frc+t. As r does not divide t, reducing dN²=Y(frc+t) gives Y=dt−kr for an integer k. Since r∤Y,

    dN−Y=(du+k)r,    Y | (du+k)².

If k>0 then k<du since t<ur. Write N′=ru′, integral with r|N′ since r∤H. The swap identity gives f(u′−u)=4u²r−2ud−k. Consequently

    (du+k)²+4u²Y = f(du²−k(u′−u)).

Since gcd(f,Y)=1 by Y|N² and gcd(f,N)=1, f divides (du+k)²/Y+4u². This positive integer is below 4u²(d²+1), but df=d²+4Y+4kr>4r. Contradiction.

If k=−a<0, use fQ−1≥8fQ/9, Q>4r/d and N<2ur. Then Y<9du²r/(2f), so a<3du²/2+d²/(4r)<2du². Thus Y≥a(r−d²/4)>a d²u²≥(du−a)². The divisibility forces a=du. Then Y=dN, H=N/d and fc=u. This gives a direct hit at d with H₀=rc dividing ur, excluded.

Hence k=0. Substitution gives u²r+2ut=tfc, so t|u² because r∤t. Also d|N². Conversely take t satisfying the three tests. We have gcd(t,d)=1 from gcd(u,d)=1, and f=d+4t<p. Set Y=dt, H=N²/Y, c=(u²r/t+2u)/f. Then d(4H+1)=f(4rc+1). Coprimality of d,f gives the integral label Q=(4rc+1)/d, and r|M. This is an actual exit.

For the witness, d=39, u=10 and the threshold is 5935800. No divisor t of 100 satisfies the middle test. Thus the exceptional prime of A cannot occur in any denominator of any exit of this family, even after swapping. Three independent reviews agreed on the exclusion. The swap identity removes an unnecessary assumption about r not dividing f. The exact criterion uses d|N², since d|N need not follow for nonsquarefree d.

The exception is real. At p=210193, d=19, N_d=r=52553, the base misses and the size threshold holds. Taking t=1 gives f=23,Q=25280759 with r dividing M_Q. The replay verifies this positive control as well.

### A constructive transfer from a different failed label

For any q≡3 mod 4 choose a divisor f of M_q with f≡−p mod 4q. Set

    Q=q+4M_q/f,   N=(p+f)/4,   H=qN.

Then q divides N and fQ=4H+1, so H divides N². This is the earlier endpoint construction, with a specific arithmetic source. On the witness the only such pair through q=39 is q=11, f=13·331=4303, giving Q=7116250895. Exact fractions verify denominators (695936990936,450223838814237271584,13786406618499093676138440672069984). This uses the earlier failed label without keeping the forbidden prime. The original legal path reaches this exit by the fixed-start result in duality.md. No move rule changed.

Replay with assertions enabled from this directory.

    nice -n 10 python3 joint39_cert.py | cmp - joint39_cert.log

**Next lemma and stopping test.** In the 241 class write V=M₁₁/39. We know V≡1 mod 4 and V≡6 mod 11, with exactly one prime occurrence 6 mod 11 and the rest 1. For p≡4 mod 11 use f=3V. For p≡9 mod 11 any prime factor 3 mod 4 of V occurs among an even number of such occurrences, so at least one D is 1 mod 11 and f=13D works. The case p≡5 mod 11 forces 11|A and is impossible. Derive the exact remaining obstruction at 11 and its counterpart at 19 in the 1081 class. Test whether a variable q supplied by a divisor of one of the three constrained lists forces the endpoint transfer even when the original labels do not. A precise first test is q≡3 mod 4 dividing V, A or W, with f|M_q and f≡−p mod 4q. Stop any proposed sufficient list on the first certified simultaneous miss, keeping the demonstrated q=11 route available. Avoid requiring the exceptional prime of A in the exit. The outstanding universal implication remains existence of some exit from p alone. No complete theorem is ready for Lean.

## Dec 15, 04:16 Pacific round — transfer obstruction and a variable square part

### Resolution of the pending test

Use A=(p+39)/40 as above. In the 241 class let V=M₁₁/39 and W=N₁₉/65. In the 1081 class let V=N₁₁/39 and W=M₁₉/65. Assume both ordinary sides miss through 39 and F=39.

* At 241 the q=11 transfer works exactly for p≡4 mod 11, or p≡9 mod 11 with some prime of V congruent to 3 mod 4. Indeed p is square mod 11. The value 3 forces 11|W, forbidden by the W list, and 5 forces 11|A. Divisors of M₁₁ have residues in {1,2,3,6,7}, ruling out p≡1. For 4 use f=3V. For 9 one needs f=13D with D|V and D≡1 mod 11, D≡3 mod 4. Since V≡1 mod 4 and only one occurrence is 6 mod 11, any occurrence 3 mod 4 guarantees one satisfying both requirements.
* At 1081 the q=19 transfer works exactly when p mod 19 belongs to {4,6,11,16} and some prime of W is 3 mod 4. Write f=eD, e|65, D|W. All e are 1 mod 4. If D≡3 mod 4 then so is W/D. Their residues modulo 19 form {1,3} or {9,13}. For either pair, the squares among −eD are exactly the four stated values as e and the member of the pair vary.

**Stopping witness.** For p=42992302510081 the certified first negative label is 39. All 20 ordinary tests miss. No transfer with q=3,7,…,39 works. The three residuals are

    A=207013·5191981,    V=275591682757,    W=193·16278472453.

All five prime factors are 1 mod 4, so there is no proposed variable q≡3 mod 4. Even dropping this restriction, all seven nontrivial divisors together fail all four earlier endpoint tests, including f≥p. Do not extend this list just to gather examples. The shared prime 13 does work, with f=323 and Y=N²/H=13. Also (f,Q)=(1164713759,791) retains 193 in all three denominators, with 193 occurring just once in H. Here Q=19+4·193. For the previous p=2783747959441 the variable divisors alone all fail but q=11 works, as does f=539 with H=N/13.

### Exact complement to the preceding large-prime result

Let d≡3 mod 4, 3≤d<p, M_d=wr for a prime r. Suppose Q=d misses. Put z₀ the least positive residue of −w mod d. Assume

    r > max(2w², 2dw, (d+1/d)w²/z₀).

Then some exit of the original family has r in a denominator **if and only if** a divisor f of w satisfies f≡−p mod 4d. In smaller orientation this forces H=dN and Q=d+4rw/f. In particular the large prime occurs in the second and third denominators only. This is a sufficient size condition for an exact decision. The earlier test in duality.md around lines 3213–3240 uses different size hypotheses and has a second possible branch. The present threshold can be below 4w² when z₀ is large.

**Proof.** Use the smaller orientation f<p, N=(p+f)/4, Y=N²/H. As above retention implies r|N or r|M. We have gcd(d,wr)=1. If N=rm then m<2w/d and df=4rz+1 where z=dm−w is strictly between 0 and w. Write H=r^i e with i=0,1,2 and e|m². For i=0, f≤4e+1 implies r≤4w²/d+d/4<2w² since d<2w. For i=1, f divides z−e, and f>max(z,e) by the thresholds, so Q=d. For i=2, f divides 4z²+e by multiplying 4H+1 by 4z². Thus r<dz+w²/(dz)≤dw+w²/d≤max(2w²,2dw). This exhausts r|N.

Otherwise r|M gives Q=d+4rc with c≥1. Since H=dN+r(fc−w) we have N=dY+kr and Y|k² using r∤N. For k<0 set a=−k. Then ar/d<Y≤a² gives a>r/d, but H>fr yields a<dN²/(fr²)<4w²/(3d)<r/d. For k>0 put z=dk−w. Then

    df=4d²Y+4rz+1,   fc=dk+w+rk²/Y,
    f(dk²/Y−4zc)=4w²+k²/Y.

The middle identity follows by expanding H=N²/Y. The last eliminates r. We cannot have z=0 by coprimality. Negative z gives 4r<4d²Y+1≤4(w−1)²+1. Positive z gives z≥z₀ and f>4rz₀/d≥4w²(1+1/d²), impossible by the last identity since k<N/r<2w/d. So k=0, giving H=dN, fc=w and d|N. Conversely the displayed divisor condition gives d|N and the stated Q and H.

For p=2783747959441 take d=11,r=593020907,w=12909,z₀=5. The unique divisor is f=4303. For p=42992302510081 take d=19,r=16278472453,w=12545,z₀=14. There is no such divisor. This explains different outcomes without treating a negative factor as sufficient. Reviewers agreed on the proof, including the smaller residue-dependent threshold.

### Keeping 13 while freeing the square factor

Any exit with H=13t² has 13t|N, since 13 is prime. Its exact test is

    f | 1+52t²,     f≡−p mod 52t.                         (I)

The corresponding test for Y=13t² replaces 1+52t² by p²+52t², with the same congruence (II). Indeed the congruence gives H=N²/Y integral and 4Y(4H+1)≡p²+4Y mod f. Also gcd(f,4Y)=1 for a divisor passing the test when p∤t. We will use (II) for fixed t and p>t. Neither is a relaxation of any legal move. These two tests apply to a fixed squarefree part, which is a restriction on possible exits.

Here is an unconditional decision for the subfamily t=13^i v, 13∤v and **4v|p−1**, in (I). Write L=13^(2i+1). Both f and Q are −1 mod 4v, so in either order the factors of 1+4Lv² are

    h=4va−1,    j=4vb−1,    a≤b,    T=4ab−L>0,    vT=a+b.

Conversely any such pair gives (I) if either member is −p mod 13^(i+1). The search at each i is finite even when v is unrestricted, since L<4ab≤L+a+b. It suffices to take a≤√L and max(a, floor(L/(4a))+1)≤b≤floor((L+a)/(4a−1)). Test that v=(a+b)/T is integral and prime to 13.

At i=0,1,2,3 there are respectively 0,6,11,17 unordered pairs. Among p≡2 or 7 mod 13 the numbers of different compatible residues mod 13^(i+1) are 0,4,8,16. These counts are finite checks, with no assertion that doubling continues. At i=1 the residues are 46,98,119,158. The first and last would give 13² dividing M₁₁ or N₁₁ respectively, impossible under the forced lists. For the middle two, if p≡1 mod 72 take t=234. For 98 mod 169 use (f,Q)=(71,40103), and reverse for 119. The product equals 1+52·234² and both congruences hold. The replay verifies actual examples for the formulas without assuming earlier misses.

**A limitation uniform in the prime.** Replace 13 by an arbitrary odd prime r and 52 by 4r. With L=r^(2i+1) the same pairs apply when 4v|p−1. Since T≤a+b≤ab+1, 3T≤L+4. Also aTv=a(a+b)≤2ab=(L+T)/2≤L. Thus at least one of a,T,v is ≤L^(1/3). For fixed a, T divides 4a²+L by hT=4a²+L. For fixed T, ab=(L+T)/4. For fixed v factor 1+4Lv². All three divisor counts are O_ε(L^ε) for every fixed ε>0 by the elementary divisor bound, adjusting its exponent since the arguments are polynomial in L. Therefore there are O_ε(L^(1/3+ε)) pairs. At each i each pair covers at most two classes of p modulo r^(i+1).

For any depth n, count the unit classes mod r^n covered by levels i<n, even ignoring the extra condition 4v|p−1 when counting these projections. Their fraction is

    O_ε( Σ_{i≥0} r^((2i+1)(1/3+ε)−i−1) ) = O_ε(r^(−2/3+ε))   for 0<ε<1/6.

The same order holds among nonsquare classes. This is a bound on residue classes, not on the density of actual prime inputs. For every sufficiently large r, no fixed finite menu of t can force an H=rt² exit even with r the least nonsquare. Indeed take n beyond the menu's valuations, choose an uncovered nonsquare unit class, and require p≡1 modulo 24, all primes below r, and every 4v in the menu. These congruences are compatible by CRT, with infinitely many primes by Dirichlet. This does not prohibit a choice of t depending on p outside the menu or another squarefree part.

### Conditional obstruction at 13 and the earlier twenty residuals

Here only the simultaneous prime-values conclusion is conjectural. Fix any finite set of t with valuation at 13 at most three. For b=2 or 7 impose p≡b modulo 13⁴, and p≡1 to sufficiently high powers at all other primes through Z. Take Z above 23 plus twice the size of the menu and all prime divisors of the fixed t and 1+52t². For each q=3,7,…,39 strip D=(q+1)/4 from N_q and M_q. Multiply D by 13 before stripping at N₁₁,M₁₉ for b=2, or N₁₉,M₁₁ for b=7. Ask for simultaneous primality of p, all twenty residuals, (p+13)/14, (13p+1)/14, and all

    (p²+52t²)/(1+52t²).

On the resulting progression these are integral irreducible polynomials. At primes ≤Z other than 13 take the imposed powers large enough to leave unit residuals after division and to preserve residues at the labels. At 13 the two exceptional numerators are 13,39 or 26,78 mod 169 respectively, so each extra factor occurs exactly once. All remaining forms are units there. At larger primes the leading coefficients are nonzero and the degree sum bounds the number of roots. This proves local admissibility. Schinzel's hypothesis H would give arbitrarily large simultaneous prime values.

On any such sufficiently large input F=39. All twenty ordinary tests fail and every q-transfer with q=3,7,…,39 fails by the fixed products checked in thirteen_levels.py. Moreover **none of the twenty residual primes can occur in any exit denominator**. On the N side the earlier large-prime theorem would require q|(DR+t′)² for some t′|D² with R the residual. On the M side the new theorem would require a divisor of D congruent to −p modulo 4q. The replay excludes these for every q, including nonsquarefree q, using only the prescribed classes.

Both linear endpoint tests at 13 miss since the odd divisors come from 7 and the respective prime residual. The third test at 4·13+1=53 misses too. For (I) the counts above exclude b=2,7 at all four levels. For (II), if f were a successful divisor, its complement would also be −p mod 52t. One of them must divide 1+52t² since the stripped quadratic is prime. This contradicts the same pair computation. These obstructions are conditional for the combined set of tests, not counterexamples to existence. The count at each level and the direct arm (I) need no conjecture.

**Review and replay.** Independent checks agreed on the two transfers, the counterexample to proposed divisor lists, the large-prime exclusion, the level count and local admissibility. No dissent on the corrected statements. The stronger all-twenty exclusion uses the same proof on each label. The candidate filter transfer39_seek.c is optional and is not part of the proof.

    for t in joint39_cert transfer39_cert thirteen_levels; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

**A spacing bound for the tail.** Suppose k≥2 distinct divisors of X in [B,2B] lie in one unit class modulo m. Then

    m^(k(k−1)) < X^floor(k²/4).

For each pair divide both members by their gcd. The quotients differ by at least m and have ratio at most two, so their product exceeds m². Multiply over all pairs. A prime power ℓ^e exactly dividing X contributes exponent at most e floor(k²/4), since the sum of the absolute differences of the k valuations counts pairs on opposite sides of each of the e cuts, at most floor(k²/4) per cut. This proves the bound. For example m≥X^(3/10) allows at most five divisors per such interval. Apply it for fixed a to T≡−L mod 4a dividing X=4a²+L (when 13∤a), or for fixed v to h≡−1 mod 4v dividing X=1+4Lv². The compatible branches force 13∤ab because neither h nor j is −1 mod 13. For fixed T, a divides (L+T)/4 and satisfies 4a²≡−L mod T, so the bound applies separately to each root class. It alone does not control small moduli or the number of root classes. If P_i counts unordered pairs compatible with the two branches, each covers at most one residue per branch. A sufficient tail target after level 3 is

    Σ_{i≥4} P_i / 13^i < 1 − 2/13 − 4/169 − 8/2197.

This uses a union bound and allows overlaps in the prefix. The right side is a lower bound for the uncovered fraction, not an estimate based on independent random choices.

**Next lemma and stopping test.** Determine if the two 13-adic branches contain a residue at every depth outside the direct pairs with 4v|p−1. The asymptotic estimate for large r does not settle r=13. Use the divisibilities T|4a²+L, vT=a+b and the prefix relation between the residues. For the special reciprocal choices p≡2 or 1/2, after orienting the pair one needs a+2b=n·13^(i+1), hence T|52n²+1 since 13∤T. The latter follows by reducing modulo T and using 4ab≡L. Stop a specific branch on its first exact covering pair. A few additional uncovered levels are not a proof. Seek an explicit tail bound smaller than the uncovered fraction after the finite prefix. If it rules out the restricted strategy, move to variable t with 4v not dividing p−1, keeping (I) and (II) separate. If a finite residue cover exists, translate the pairs into explicit formulas on the compatible p progressions. The gap in the initial-condition argument is still the guarantee of an exit. No final theorem is ready for Lean.

## Dec 15, 04:46 Pacific round — a descent on the reciprocal branches

**Resolution.** There is no direct pair at any depth above the coherent 13-adic choices 2 and 1/2 when 4v|p−1. In particular the second choice is 85 modulo 169, not the integer 7 at all levels. The spacing approach did not give the needed explicit sum by itself. Stop that calculation. The following integer descent decides both branches at once and gives a pointwise restriction for all squarefree parts. It concerns factors of an exit. It is not a new move in the control graph. The fixed-start argument in duality.md still requires existence of an exit.

### Exact restriction on H

For every exit at a prime p≡1 mod 24, write H=D t² with D squarefree. Then Dt|N. Suppose at least one of

    4Dt | (p−1)(p−2),            4Dt | (p−1)(2p−1)                  (*)

holds. Then D=5 and p≡2 or 3 mod 5. Conversely every such p has an exit satisfying (*) with t=1, using (f,Q)=(3,7) for 2 and (7,3) for 3. Thus, for a prime still unresolved after those tests, every exit needs a prime power of 4Dt outside the first product and a prime power outside the second. They may differ.

**Proof.** Let s=p−2 or 2p−1 as appropriate. Since gcd(p−1,s)=1, uniquely split D=AB, t=uv with Au|s and 4Bv|p−1 by allocating full prime powers. Here A,u are odd, B may be even. The exit gives (D/p)=−1 as proved in duality.md. Every prime of B has positive character, including 2. The primes of A see p as 2 or its inverse. Reciprocity gives (2/A)=−1. Further 3∤A. Thus A=5 or A≥11 (7 has positive character).

Since fQ=1+4Dt² and f≡−p mod 4Dt, orient (h,j)=(f,Q) for s=p−2 or (Q,f) for s=2p−1. Then h≡−2 and j≡−1/2 mod Au. Both are −1 mod 4Bv. Put

    h=4Bva−1,   j=4Bvb−1,   T=4Bab−Au²,   vT=a+b,
    a+2b=Au n,  K=B n²,     c=2AK−2.

These are positive integers. The last linear relation follows from 4Bv(a+2b)=h+2j+3. Both a,b are units mod Au, hence gcd(T,Au)=1. Also T is odd. Modulo T use a≡−b and 4Bab≡Au². Squaring a+2b and multiplying it by a, respectively, gives

    T | 4AK+1,       T | 4Ban−u.

Set z₀=u, z₁=2Ban−u. Define z on all integer indices by zᵢ₊₁=c zᵢ−zᵢ₋₁. Then

    c zᵢ zᵢ₊₁ − zᵢ² − zᵢ₊₁² = 2KT,            T | zᵢ+2zᵢ₊₁.

At index zero the first identity is 2AKu z₁−(u+z₁)²=2K(Au z₁−2Ba²). It is invariant by substitution. The second relation propagates since the next linear expression equals −2 times the current one plus (2c+5)zᵢ₊₁, and 2c+5=4AK+1. The argument works backwards because T is odd. Every adjacent product is positive, so every term is positive. Every term is odd as c is even.

Take the least value y in this bilateral sequence. Let w≤l be its two neighbors. Then y≤w, w+l=cy and

    2KT=wl−y² ≥ (AK−2)wy,       T≤2w+y≤3w.

For A≥11 these inequalities contradict each other. For A=5 they force y=1 by oddness. Now w≤5K−1 and

    w(6K−2−w) ≤ 2K+1.

At K≥2 the concave left side exceeds the right at both endpoints 1 and 5K−1, a contradiction. Thus K=1, B=n=1, D=5. The odd choices w=1,3 give T=3,7 respectively. Both occur. At p=97 take (f,Q)=(3,7). At p=577 take (23,87) with u=5,v=2,a=3,b=11, H=500, T=7. The latter corrects a tentative parity objection. Consecutive sums alternate modulo 4 in that example.

### What this proves at the original 13 obstruction

For any fixed finite menu of positive H, there are infinitely many primes with least nonsquare 13 for which none works. Impose p≡2 or 1/2 modulo a power of 13 covering every 13-part of 4Dt in the menu. Set p≡1 on the other parts and modulo 24,5,7,11. Use CRT and Dirichlet. Then (*) holds for every menu item and the exceptional D=5 class is absent. The character at 13 is negative and those below it are positive. The same construction, covering every prime power up to any prescribed bound and taking the powers of 2 sufficiently high, forces every exit to have some prime power in Dt above that bound. As Dt divides gcd(N,M), this also gives unbounded necessary prime powers in the common divisor even when the least nonsquare is fixed. This is an if-an-exit-exists restriction, with no assertion that the primes lack exits.

The earlier **conditional** obstruction to all twenty tests and both arms at 13 now allows arbitrary fixed finite menus of t. In that argument take the exponent at 13 at least max(4,1+max v₁₃(t)), choosing 2 or the inverse of 2 there. The two exceptional numerators at the inverse are 104 and 936 modulo 169 (8·13 and 72·13), so the stripped forms are still units. The residual checks are unchanged as the replay verifies. At other primes take the powers as before. The same argument even allows a finite menu of squarefree D and t for the two arms. If 13∤D use (D/p)=+1 to exclude both H and Y=N²/H of that squarefree part. Otherwise 13∤(1+4Dt²) and the same admissible quadratic (p²+4Dt²)/(1+4Dt²) applies. Increase Z to cover all fixed factors and the total degree, remove duplicates, and impose p≡1 to sufficiently high powers away from 13. Simultaneous prime values still require Schinzel H. This extension does not assert that escape from arbitrary p-dependent menus is possible.

### The other arm can still succeed

Assume (*), D≠5 and p∤t. Write m=4Dt, X=1+4Dt², J=p²+4Dt², G=gcd(X,J). An exit with Y=Dt² is equivalent to a divisor f of J congruent to −p modulo m, with the complement also in that class. Neither factor can divide X by the direct theorem. Hence J/G has at least two prime occurrences. Indeed for each factor discard the part dividing X by dividing by its gcd with X. The product of the two leftovers divides J/G by valuations. Both leftovers exceed one. When J/G=rs for primes r,s, there is an exact test

    some d | G satisfies rd≡−p mod m.

Each leftover then has just one occurrence and one is r. Conversely rd is a suitable divisor. No coprimality between G and rs is required. At D=13, t=2, p=241 and 2113 both give G=11. The first quotient is 7·757 and fails. The second is 71·5717 and succeeds at f=71, Q=323. Thus even knowing the number of extra occurrences is insufficient. These tests retain the original legal exits.

**Review and replay.** Three independent investigations converged on the reciprocal descent, including the two checks of the proof after its discovery. The mixed split and exception were cross-checked. The only parity objection was withdrawn after correction. Keep the exact descent, stop the proposed infinite tail estimate, and allow an unrestricted square factor next. The arithmetic replay checks the two 13-adic choices, both exceptional T values and positive and negative controls on Y. It does not replace the proof.

    for t in joint39_cert transfer39_cert thirteen_levels reciprocal_exit; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### Freeing the square factor at D=13

Let C₀=(p−1)/4, v=gcd(t,C₀) and k=t/v, with no restriction on k. For an H=13t² exit, f=4va−1 and Q=4vb−1. Hence

    T=4ab−13k²,     vT=a+b≤ab+1,     4v≤13k²+5.

For fixed p,k test v|C₀ with gcd(k,C₀/v)=1. Put m=52kv, X=1+52(kv)². If p∤t then the smaller factor of X is <m and must be one of the two least positive residues −p,−1/p modulo m. Testing divisibility and restoring orientation is exact. Here p|t would imply p|N and hence p|f and p|H, impossible since p∤M. The earlier inequality on v makes even a fixed k a finite source of possible t independent of p.

**Targeted check.** Determine the first nonempty k on each obstruction example, stopping immediately after that k. For p=2783747959441 it is k=9, v=3, (f,Q)=(227,167). For p=42992302510081 it is k=83, v=60, (f,Q)=(479,2692319). The earlier tests on the three constrained lists do not give these pairs. The replay checks every smaller k and sums the three fractions. The two k divide p−7 and p−19 respectively. This prompted the signed offset test below.

### A positive remainder cannot stay fixed at large retained factors

Fix positive integers u,q and put p=ur+q. For sufficiently large r no exit has r dividing either of its first two denominators. Here r need not be prime. This assertion concerns a divisor with a fixed quotient and positive remainder, not an arbitrary divisor. Write F<p for the smaller orientation, N₀=(p+F)/4, N′ for the other denominator, F′=4N′−p and H₀=(FQ−1)/4. Then

    H₀Y=N₀²,    FF′=p²+4Y,    N′=QY−N₀.

Constants below may depend on u,q. Work along an assumed sequence r→∞.

If r|N₀ then N₀=rm and F=zr−q with m,z bounded positive. We have H₀ | (zQN₀)², hence H₀ | m²(qQ+1)² by FQ≡1 mod H₀. Since H₀≫rQ this forces Q≫r and Y=O(1). Now F divides q²(u+z)²+4z²Y by multiplying FF′ by z². This positive bounded integer cannot be a multiple of F.

If r|N′ put N′=rm, S=F+q and P=qQ+1. From FF′=p²+4Y and 4N′=4QY−p−F we get integers

    k=(qS+4Y)/r,      h=SP/r.

Thus FQ≫r, Y=O(r) and k=O(1). Put A=uq+k. Direct substitution gives

    F(4m−u)=u²r+2uq+k,       4kN₀=4uY+A S,
    F | A²+4u²Y,              Y | A² S².

The first divisibility follows by multiplying the first identity by k. Hence F=O(Y), forcing Y≫r by the equation for k. Then FQ=O(r) and h=O(1). Multiplying the first identity by h also gives F | u²qP+(2uq+k)h. This forces F=O(Q), so F²=O(r). Consequently j=A² S²/Y is a bounded positive integer. Multiply F | A²+4u²Y by j to get F | A²(j+4u²q²). This forces F bounded, contradicting Y≫r and Y|A² S². No step assumes r|M from r|N alone.

**Explicit prime version.** If r is prime, no denominator can contain it once r>(10+2q)u²q². Indeed r|M implies r|N₀N′=MY, and r≠p. For r|N₀, z≤u, m≤u/2 and H₀=r^i d with i≤2, d|m². Then F | 4q^i d+z^i, impossible since r−q>2u²q². Otherwise r|N′ implies r∤Y and r|M by N₀N′=MY. Thus Q≥(r−1)/q. With the notation above, FY≤9p²q/(8(r−1)) from FQ≥9. Using p/r≤1.1u, r/(r−1)≤1.1 and F≥3 gives k<uq+1+2u²q and A²/k≤7u²q². Since 4qN₀=Ar−4Y, write A=4B and obtain Y|B² using r∤Y and Y|N₀². Now gcd(F,Y)=1 as F<p, so F | 4B²/Y+u². By convexity on 1≤Y≤B²,

    kr=qF+q²+4Y ≤ 4qB²+4+qu²+q².

Divide by k to contradict the threshold. This version permits effective exclusion of a large prime even when the quotient varies.

### Testing the observed offset rule against the earlier obstructions

**Conditional result.** Under simultaneous primality of the 34 admissible linear forms below (Dickson's conjecture suffices), for arbitrarily large primes on each reciprocal branch there is no H=13t² exit with

    k=t/gcd(t,(p−1)/4) dividing lcm(p−1, p−q, p+q, pq+1 for q=3,7,…,39).

This includes choices combining factors of different inputs. It does not restrict all k. The linear construction here is separate from the earlier Schinzel H construction with extra quadratics.

Take C=2⁷·3⁴·5²·7²·11²·17²·19²·23·29·31, L=13⁴ C². Take P≡1+C mod C² and P≡2 mod 13⁴. Use p≡P or P⁻¹ mod L. Require simultaneous primality of p, (p−1)/C, (p+13)/14, (13p+1)/14, and the 30 expressions p−q,p+q,pq+1 after dividing each by its gcd with L. These fixed contents divide 13C. Every stripped expression is integral and a unit at all primes dividing L by the replay. Every larger prime is ≥37 and sees at most 34 roots. The base period used for all twenty earlier exclusions divides L, and the two residue checks still hold. Fixed linear forms have positive slopes and are primitive by local admissibility. Thus the simultaneous-primality hypothesis applies.

For any sufficiently large simultaneous realization, none of the 31 residual primes supplying the lcm can divide N. For the positive remainders this follows from the preceding lemma with q including 1. For p+q and pq+1 use the earlier two large-prime tests with the checked fixed products. Thus k|13C and v|C/4 since 13t|N. It follows that t | 13C²/4. For every such t, 52t divides L. The two residue candidates for the smaller factor are the same on the two branches, in reverse order. The complete finite replay tests 19,743,750 divisors t, of which the two candidates per t give 4,963,387 candidates at or below √(1+52t²). None divides. The finite calculation and the retention theorem are unconditional. The simultaneous primes are conjectural.

**Decision and replay.** Independent reviews confirmed the prime exclusion and the linear forms. A proposed inference r|N ⇒ r|M was rejected. The composite proof uses the two separate orientations to avoid that gap. The lcm version subsumes the proposed individual offsets. Stop extending a fixed offset list for its own sake. Reproduce from this directory with assertions enabled.

    for t in variable_square offset_cover; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### Return to a pointwise construction with the squarefree part free

Allow all 1≤R<p/2. Define a,b as the least positive residues of −p,−1/p modulo 4R, and w=(ab−1)/(4R). Precisely the following test is needed at some R. Find t|R with

    t = w + i b + j a,     i,j≥0,     ij=0,       a+4Ri<p.

Then (f,Q)=(a+4Ri,b+4Rj) and H=Rt. Since R|N and t|R, this is an exit. Conversely in the smaller orientation choose R=gcd(N,H). Then t=H/R divides R by H|N². Both lifts cannot be positive since H/R≤R. This proves equivalence, with no squarefree assumption on R/t. In particular R/t has negative character so t≤R/ν. Also the squarefree decomposition H=D s² has Ds|R. Hence for p≡1 or 4 mod 5 we can omit every R for which 4R divides either product in (*). These restrictions do not supply an R.

**Stop two shortcuts.** The least successful R can require a lift. For p=26053160401 it is 1313 with a=83,b=1139,w=18,t=101 and Q=6391. The first success with w|R comes later at R=1924. Nor can one generally remove the lift while preserving the first successful f. At p=16921 the labels 3 and 7 fail, and f=11 allows only R=4233 and t=51,249. Both require lifting Q. The replay exhausts R|N,t|R for these three labels. Neither check refutes a global assertion with a different R and different first label.

    nice -n 10 python3 exit_modulus.py | cmp - exit_modulus.log

**Next lemma and stopping test.** Work with the complete two orientations, not a fixed list of factors. For each p left after the 3 and 7 tests, set S to the R above passing both product exclusions, with a<p and w≤R/ν. Split S by c=ceil(p/(4R)). On each such interval a=4Rc−p and w=cb−(pb+1)/(4R). Seek a pointwise lower bound of one for the total number of divisors t|R, w≤t≤R/ν, with t≡w mod a (an unrestricted lift of Q) or t≡w mod b with a+4R(t−w)/b<p. First decide whether the Q-lift direction alone suffices after changing R. An independent falsification test is to take a fully enumerated exit list, allow both swaps, and check for f<p and f<4 gcd(N,H) at some exit. Stop on the first prime with no such orientation, retaining both terms of the count if this happens. Successful samples cannot prove the lower bound. Prioritize a structural relation between the two directions or adjacent c intervals. The missing implication is still that this count cannot vanish. No unconditional proof of existence or final Lean theorem is ready.

### Keeping the first label small, and explicit starts on the two reciprocal classes

The graph is unchanged. We need an exit H|N², equivalently H|M², since M=QN−H and Q is invertible modulo H. As in duality.md (fixed start and slopes 1,2), reaching an already specified exit does not prove existence. Here the formulas below take p alone as input.

**A transfer that fails.** Put R=gcd(N,H), A=H/R, D=R/A, B=M/R, C=N/R. Then A+B=CQ, gcd(A,B)=1 and fQ=4RA+1. The desired orientation f<4R is equivalent to A<Q. For f<p the first denominator N is smaller than NM/H, hence A<B. Swapping replaces A by B, since both H and N are multiplied by B/A. Thus a failure A>Q cannot be repaired by that swap. It also implies f>4νQ by D≥ν. Here D need not be squarefree.

At p=1158361, (f,Q)=(290903,115) gives R=30193, A=277, B=1103, D=109, C=12. Of the 65 exits with f<p, 63 have f<4R, for example (11,41207). The input itself is the only one of the 65 whose M shares even one prime with the input M=109·277·1103. Independent enumerations by H|N² and by R,t agreed. Therefore a change preserving even one old M prime cannot always achieve f<4R. This also precludes preserving an old H prime since H|M². Existence with unrestricted change of R remains open. Keep both lift directions.

**One legal step.** Suppose p≡1 mod 792 and p≡2 or 7 mod 13. Set k=(p+143)/72. Take

    p mod 13    (x,y)     H      r
        2       (2,9)     4k     2
        7       (9,2)    81k     3

Set f=143, N=18k, Q=(4H+1)/143. Indeed 143|px+y by checking 11 and 13. Since H=Nx/y and xy|N we have integral Q≡3 mod 4, H|N² and R=N/y. Here p>1287 (793 is composite), so f<min(p,4R). Start at (143+4r,Q+4r). Stop if e=0, else subtract 4r(1,1). This is legal since r|R and the two entries N,M change by r,pr. No search or supplied successful state enters the rule. The construction proves existence before using the move. It explains why the earlier conditional obstruction for H=13t² with restricted offsets does not block these inputs.

    p=19801           (151,39), e=400          → (143,31)
    p=36433           (155,1163), e=25113      → (143,1151)
    p=42992302510081  (151,66810104919)        → (143,66810104911)

**Remaining 1081 branch at F=39.** Assume the earlier misses through 39 on both sides and p≡1081 mod 1560. Above we proved p≡1 mod 16 and mod 11, with p square mod 7. The following pointwise formulas all give f<p and f<4R.

* At p≡1 mod 9 apply f=143 above. At 7 mod 9 write N₁₁=117z. We have z≡2 mod 11 so H=13z² yields integral Q and R≥13z. This already contradicts the misses.
* At p≡4 mod 7 write M₁₉=455z using 5,7,13. Then 455≡−1 mod 19 gives H=z, Q=19, f=(4z+1)/19, R=z. Again this contradicts the misses.
* At 4 mod 9 and 2 mod 7 use f=63, H=13N/2. Here 26|N and 63|13p+2. Thus R=N/2.
* This leaves 517441 mod 720720. If p≡1 mod 32 then N₆₃=104z and 63|p+104. Use H=z and R=z.

Consequently the remaining progression for these formulas is **1238161 mod 1441440**. This is only the 1081 branch, not the reciprocal 241 branch or the full problem. Put Z=(p+63)/208. Here Z≡31 mod 63 and −p≡41 mod 63. For each divisor u|Z the products of 2,2,13,u,Z/u with exponents −1,0,1 are available in the signed test. Of the 36 units u modulo 63, only 1 and 31 miss 41. Since 31² is neither, a miss requires exactly one prime occurrence 31, the rest 1. Conversely the support on 2,2,13,31 misses 41, so this is exact for N₆₃. The prime controls in branch39.py check the formulas only. They are not assumed to pass the earlier misses.

### What can a bound in the least nonsquare force?

Fix a prime r≥11 with r≡3 or 5 mod 8, an integer cutoff K≥r and P=4K+50. Prescribe p≡2 or 1/2 at r and p≡1 at all other primes up to P, using sufficiently high powers throughout. These compatible progressions of primes have ν=r by reciprocity. Take p>K². This develops the coherent residue tests of duality.md, allowing arbitrary label size up to K.

For each label d=3,7,…≤K, put W=N_d or M_d. Write W=gz where g is the part of (d+1)/4 away from r, multiplied by r^e with e=v_r(d+2) for N and v_r(2d+1) for M on the 2 branch. Exchange the two valuations on the inverse branch. Take the modulus divisible by every d and 4g times every prime ≤P, with each local exponent strictly above the valuations being tested (allow two extra powers at 2). Thus z is coprime to every prime ≤P. We first test H=h z^i, h|g², i=0,1,2. This is exhaustive if z is prime. An exit at the label means 4H≡−1 mod d.

* For i=0 write h=D t² with D squarefree. Then Dt|g and 4g divides one of the two products in (*). This contradicts p≡1 mod 5. For i=2 and r∤d, 4W≡1 mod d, so multiplying by 4g²/h reduces to 4(g²/h)≡−1 mod d, the preceding case. For r|d, 4g=d+1 divides p−1. All factors of g are squares modulo p and (H/p)=−1 is impossible for i=2.
* For i=1 reduce h/g=x/y. Equivalently gcd(x,y)=1 and xy|g. We need d|x+y on M or d|px+y on N. If r∤d both give x+y=md. Unless r|xy this is impossible since x+y≤xy+1≤(d+1)/4+1<d. Otherwise exchange x,y as necessary and write x=r^i a, y=b, i>0, (d+1)/4=abc. Then a(4mbc−r^i)=m+b and r^i divides b+2m or 2b+m. Hence 4mb≤m+b+max(b+2m,2b+m). With u=min(m,b), v=max(m,b) this gives 4uv≤2u+3v, forcing u=1,v≤2 and r^i≤5. Impossible.
* If r|d then g=(d+1)/4. Size excludes M. On N put L=r^j, j=v_r(d), d=Ls. Exchange x,y on the inverse branch. The exact remaining equations are

        4cxy=Ls+1,    x+y=sm,    2x+y=Ln,    gcd(x,y)=gcd(L,s)=1.

  All variables are positive integers. Necessarily j is odd since (H/p)=(N/p)=(d/p)=(2/r)^j. Conversely these data, reversing the exchange when needed, give f=d, H=Nx/y with R=N/y and f<4R since p>K². For r=13 the tuple (x,y,c,m,n,s)=(2,9,2,1,1,11) explains the explicit rule above. Treating every such label as a miss would be false.

**Sparsity lemma.** There are at most exp(O(√log(2X))) integers 11≤L≤X admitting the displayed equations, even allowing general integer L. Here is a descent used only for counting, separate from the legal moves.

Put a=min(x,y), b=max(x,y), E=cm. Then (4Ea−L)b=La+m, so E(4a−1/a)≤2L, a≤L/2, m≤2L/(3a), b≤La+m. Put U=mn, J=cmn, T=4J−3. Multiplying the two linear relations yields

    2x²+y²+U=Txy,     J≥2.

For J≥8 write this as A a²+B b²+U=Tab with {A,B}={1,2}. Reflect the larger coordinate to b′=(Aa²+U)/(Bb)=Ta/B−b>0. Each step at most doubles a common denominator. While a≥1 we have b≥(T−U)a/3≥Ja/2, so the new minimum is at most 4a/J+2. After at most h=ceil(log X/log(J/4)) steps the minimum is ≤5 by summing the geometric series. At that time a≥2^(−h). If b<Ta/6 then U≥Tab/2 and b≤2U/(Ta). Otherwise one more reflection gives b′≤12a/T+6U/(Ta). In both cases the resulting coordinates are at most 10·2^h on common denominator D=2^(h+1). Retain their original coefficient ordering as x,y. Then

    F=2x²+3xy+y²=U(4cxy−1)>0.

Thus U≤D²F and J=(U+F)/(4xy)≪64^h. Taking logs gives log J≪√log(2X), also valid for J<8.

For each fixed triple c,m,n put Δ=T²−8, nonsquare since T≥5. For the original integer solutions z₀=2y−Tx+x√Δ has norm −4U and 2U/(Tx)≤z₀≤2y. The linear congruences imply gcd(m,n)=1 and mn divides x₁y₂−x₂y₁ for any two solutions. Hence the ratio of the larger z₀ to the smaller has norm one and coefficient of √Δ a nonzero multiple of 1/2, by conjugation. Distinct positive solutions give different z₀. The ratio exceeds √Δ. The bounds on a,b therefore allow only O(log X) solutions per triple. Each determines L=m(4cxy−1)/(x+y). Counting the triples proves the lemma.

**Implication and limit.** For each fixed B≥1, except for at most exp(O_B(√log Y)) primes r≤Y of the indicated kinds, no power L=r^j≤Y^B supports a tuple. This follows by uniqueness of the prime base. On the corresponding progressions with K=floor(r^B), an exit with either label at most K must split a residual z, using a divisor of z² other than 1,z,z². This necessity is unconditional. It does not prove that the labels miss for actual p.

Conditionally on Dickson's prime tuple conjecture we can simultaneously make p and every residual z prime, for each fixed progression. These linear forms are units at primes ≤P and the slopes vanish there. Larger primes see fewer forms than residues. One may also prescribe a known exit outside the range. Choose f₀>K, f₀≡3 mod 4, and a prime R₀>max(P,Kf₀) with 4R₀≡−1 mod f₀ by Dirichlet. Add p≡−f₀ mod R₀. Every earlier form stays a unit there since 0<d<f₀ and 1<df₀<R₀. Then H=R₀ works at f₀. Thus conditionally no fixed polynomial in ν bounds min(f,Q) even among primes with an exit. This says nothing comparable about log p and supplies no universal contradiction.

**Finite control at r=19.** Write αb+βa=nL with {α,β}={1,2}. Then b≥nL/3 and a≤s/n by 4cab=Ls+1. Since (4nca−αs)b=βsa+n, we have b≤2s²/n+n and L≤6s²+3. Thus d>L^(3/2)/3 for L>9. At K=19^10 this excludes j≥7. The replay finds no tuple at j=1,3,5. To see completeness, E−L/(4a)=(La+m)/(4ab)>0 and it is <1. For a≥2 use b≥L/3 to bound it by 3/4+1/(2a²). For a=1 use b≥(L−1)/2 to get 5L/(6(L−1)). Therefore E=ceil(L/(4a)). Also 8ca²≡−1 mod L for a=x, or 2ca²≡−1 for a=y. This determines c≤E<L, then m and b. Independent direct enumeration checks small positive and negative controls. This cutoff applies only to the unsplit test on the specified progressions.

**Review and replay.** The independent reviews supported the reduction and the conic count. The tuple for 13 defeats the blanket miss claim. Keep the distinction between necessary splitting and conjectural simultaneous primality. No outstanding dissent on that choice. Run locally in this directory with assertions enabled.

    for t in lift_disjoint mixed_levels branch39; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### The whole 1081 branch has a decomposition. The original exit still needs work

In fact when p≡4 mod 9 and p≡1 mod 7 in this branch we have p≡22 mod 63. Already 208|p+63 (use p≡1 mod 16 and p≡2 mod 13). Put

    Z=(p+63)/208,     k=(2Z+1)/63=(p+167)/6552.

These are positive integers, since 63|p+104. Then

    4/p = 1/(52Z) + 1/(26pk) + 1/(52pZk).

Indeed the last two terms sum to 63/(52pZ). This works on both lifts modulo 32. It is F1, with two multiples of p. Along with the preceding direct formulas it settles the 1081 branch under the stated F=39 hypotheses for three fractions. It does **not** prove e=0 there. No relaxation of the legal graph is being used for the exit question.

**An actual exit on part of the last progression.** At f=167 take N=1638k, H=1638k². Then 167|4H+1 iff p²≡63² mod 167, by multiplying by 6552 and using 6552+63²=63·167. In particular p≡63 mod 167 gives Q=(4H+1)/167 and R=N. For p≡−63 mod 167 the factor 167|Z already contradicts the N₆₃ miss since 167 mod 63 is 41. For the positive sign 167|Z+1. Substituting k gives 63Q=1+4Z·104(Z+1)/167, so Z|M_Q by p=208Z−63. The replay includes the positive and negative divisibility controls and checks the separate F1 identity with exact fractions.

If Z is prime, Z>63(63²+1)52² and N₆₃ misses, the earlier large-prime criterion makes p≡63 mod 167 **necessary** for Z to occur in any denominator of a family-2 exit. Indeed among t|52² the only one with 63|(52Z+t)² is t=26. The final test is 167|104(Z+1). Thus insisting on keeping Z can again be too restrictive.

**Next lemma and stopping test.** Stay with the original two lift directions. In the remaining progression 1238161 modulo 1441440 with N₆₃ missing and p not congruent to ±63 modulo 167, the earlier simultaneous lists must hold for

    5A=26Z−3,     3V=4Z−1,     5W=76Z−23,

where A=(p+39)/40, V=(p+11)/156 and W=(19p+1)/260. Seek an exit without requiring Z in any denominator. First test the implication that the simultaneous lists force some endpoint transfer from a divisor of A,V,W,Z, on either orientation. For each q≡3 mod 4 dividing one of the four numbers, test f|M_q and f≡−p mod 4q and its swapped solution, also checking the direct small labels and the earlier q=19 criterion separately. Stop that proposed implication at the first fully certified simultaneous miss or an admissible conditional obstruction, clearly separating the latter. A more restrictive finite menu cannot settle the universal statement. The outstanding step is that the unrestricted R,t count cannot vanish for any input. The 241 branch and other F remain outside the 1081 argument. No universal theorem is ready for Lean.

### Four linked lists, 05:46 Pacific round. Resolution of the proposed transfer test

**Decision.** Stop requiring a divisor of A,V,W,Z to supply an endpoint. There is a conditional obstruction even if one allows products of all the stripped factors through 63. There is also an unconditional upper bound on how many inputs can gain a new endpoint from a large divisor. Neither statement proves pointwise absence of exits. The deterministic start and slopes in duality.md under “Strict descent from a fixed start” are unchanged.

Fix a small label d≡3 mod 4. Write N_d=(p+d)/4 or M_d=(dp+1)/4. For q dividing one of these, gcd(q,p)=1 when p>d. The four endpoint tests ask for f≡−p mod 4q dividing one of

    p+q,    pq+1,    4q+1,    p²+4q.

Set N=(p+f)/4. The corresponding H is N/q, qN, q, N²/q respectively. In every case H|N² and f|4H+1 by multiplying by q,1,1,4q respectively, using gcd(q,f)=1. Thus each gives an exit and q|N. No size restriction on f is imposed. The second test with q≡3 mod 4 is exactly the proposed f|M_q transfer since f is odd. Its swapped solution exists exactly when the original one does.

**Unconditional whole-list exclusion for that transfer.** On the remaining progression p=1238161+1441440j, V,W≡1 mod 4, A≡3 mod 4 and Z≡1+2j mod 4. Suppose q=A or Z, so N_d=nq with (d,n)=(39,10) or (63,52). Write fc=pq+1. Then f=d+4kq, dc=1+ℓq, where ℓ≥1. If k=0 this is the assumed direct miss at d. Otherwise

    4(dn−kℓ)q=dℓ+4k+d².

Thus k,ℓ<dn and q<(d²(n+1)+4dn)/4. This excludes A. For Z only j=1,3,5,7 can remain, and 79,23,31,29 respectively divide those p. Thus a successful transfer of the indicated kind would require a proper divisor. This fact by itself does not rule out proper divisors.

**Conditional obstruction with a known original exit.** Let S consist of all primes through 61 together with 167, L the product of their twelfth powers. Prescribe p≡17 at the full power of 2, 4 at 3, 2 at 13, and 1 elsewhere. This progression is contained in 1238161 mod 1441440 and has F=39 for large primes, by quadratic reciprocity on the labels through 39. For every d=3,7,…,63 and each side U=N_d,M_d set G=gcd(U,L/4), r=U/G. The 16 pairs of contents are

    (1,1) (2,2) (39,9) (8,64) (5,65) (54,6) (7,7) (4,4)
    (3,3) (10,10) (11,11) (48,216) (1,1) (14,14) (45,15) (52,4).

The replay checks 16dG|L, gcd(r,L)=1 and that every prime of S divides the slope of each r. Thus p and these 32 positive linear forms are units at all primes in S. Any other prime is ≥67 and sees at most 33 roots. Dickson's conjecture therefore gives arbitrarily large simultaneous prime realizations. The following conclusions about these realizations use no additional conjecture.

* Both direct tests miss through 63. At each side all H|U² are h r^i with h|G² and i=0,1,2. None satisfies d|4H+1. On the M side no e or er with e|G is −p mod 4d, excluding the small transfers including 19.
* On N the earlier large-prime test needs t|G² with d|(Gr+t)². The only surviving triple is (d,G,t)=(63,52,26). The last test fails since G²r/t+2G≡136 mod 167, invariant on this progression. On M the earlier large-prime criterion requires e|G with e≡−p mod 4d, already excluded. All fixed thresholds hold for sufficiently large realizations. Thus none of the 32 primes can divide any of the three denominators of any original-family exit. This argument covers both orientations.
* In particular A,V,W,Z are four of these residual primes. Any q coprime to p containing even one of the 32 primes fails all four endpoint tests, since each would put q in the first denominator. This includes unrestricted positive powers and products. An independent calculation also excluded products of A,V,W,Z by comparing coefficients in the linear forms.

**A direct one-step rule bypasses the obstruction.** In the remaining progression it suffices to have p≡1 mod 43, as on the progression just constructed. Put

    f=559=13·43,    H=35N/8,    Q=(4H+1)/559.

Here 280|N since p≡17 mod 32 and p≡1 mod 35. Also 559|35p+8, checked at 13 and 43, so Q is integral and H|N². Now 5|gcd(N,H)=N/8. Start at (579,Q+20) and stop if already solved, else subtract 20(1,1). The rule uses p alone. All its assertions are unconditional. The conjecture concerns simultaneous failure of the specified transfers, not the validity of this exit. A candidate search was stopped on obtaining the conditional obstruction as specified in the preceding stopping test. No actual simultaneous prime example is asserted.

### Counting endpoints that can add an exit

Fix d, take d<p≤X prime and d²<Y≤X. Allow every q≥Y dividing N_d or M_d, including composite q of any parity. Set n=N_d/q or M_d/q and B=X/Y. Count witnesses as well as inputs, fixing the endpoint type and discarding the cases explicitly giving a direct hit at d. The estimates below are unconditional. Their constants depend on d.

For N write p=4nq−d, f=d+4kq. The k=0 case is a direct f=d hit in all four tests. For M write dp=4nq−1, df=1+4kq. In either remaining case k≥1.

1. If fc=p+q then c≡−1 mod q, hence c=ℓq−1 with ℓ≥1. Thus kℓ≪_d X/q². For each q,k,ℓ the value of p is determined. Summing gives O_d(B log(2+B)).
2. If fc=pq+1 then on N use the preceding equation for dc=1+ℓq. On M write c=d+ℓq. Since q>d and 4|c, we have ℓ≥1 and

       4(n−kℓ)q=ℓ+4dk+1.

   Thus in either case kℓ≪_d B, and q divides a positive fixed linear expression in k,ℓ. Each triple determines p. For the smaller index j≤√(C_d B), as the other index varies these expressions are distinct integers ≤C′_d B/j. Summing the divisor function up to that bound, then summing over j, gives O_d(B log²(2+B)).
3. If fc=4q+1 then on N the positive k case is too large. On M we need c≡d mod 4q, so c=d. This is already a direct Q=d exit with H=q since q|M_d.
4. If fc=p²+4q, both factors are −p mod 4q. Order them f≤c. Define ℓ by c=d+4ℓq on N or dc=1+4ℓq on M. Set z=n²−kℓ. Expansion gives

       N:  4qz=d(k+ℓ+2n)−1,      d(n+k)²=4qkz+k+dz.
       M:  4qz=k+ℓ+2n−d²,         (n+k)²=4qkz+d²k+z.

   Thus z>0 on N and z≥0 on M. On M, z=0 forces k=a², n=a(d−a) by (n+k)²=d²k. Then H=a²q divides (nq)² and df=4H+1. This gives a direct Q=d exit.

   Otherwise n,k≪_d B since f≤√(p²+4q) and q≪_d X. The second identities give kz≤T=C_d X²/Y³. For each k,z the congruence modulo kz for n+k has O_d(τ(kz) gcd(k,z)) roots, where τ counts positive divisors. Indeed, with g=gcd(k,z), the gcd of kz with k+dz or d²k+z is at most d²g² by writing k=gu,z=gv, gcd(u,v)=1. On N first divide by gcd(d,kz) if soluble, then allow at most d lifts. The elementary square-root count modulo m for right side b is at most 2τ(m)√gcd(m,b), by prime powers (remove the square valuation, allow at most two unit roots at odd primes and four at 2). Each n recovers q uniquely.

   If T<1 there is no such pair. Otherwise the number of witnesses is bounded by

       ≪_d (B+T) Σ_{kz≤T} τ(kz) gcd(k,z)/(kz)
       ≪_d (B+T) log⁸(2+T).

   For the last bound use τ(g²uv)≤τ(g)²τ(u)τ(v)≤τ₄(g)τ(u)τ(v), where τ₄ counts ordered quadruples with product g, and sum the eight harmonic factors separately. In particular q≫_d X^(2/3) is impossible for this test outside the direct cases. Taking Y=X^(1/3)(log X)^4 gives o(X/log X) witnesses. A density estimate still allows a particular counterexample to lie in the exceptional set.

**An unconditional consequence for rough residuals.** Even without Dickson there are ≫ X/(log X (log log X)^32) primes in the prescribed progression up to X for which every one of the 32 residuals has no prime divisor ≤y=(log X)^5. Here are details to make the distribution input explicit. At each prime ℓ≤y outside S the residuals forbid vℓ≤32 nonzero residues, of relative weight wℓ=vℓ/(ℓ−1)≤32/66 in the reduced classes. The product of (1−wℓ) is ≫ (log y)^−32 by the prime harmonic estimate and Σwℓ²=O(1).

Split the sieving primes into blocks y^(2^(−i−1))<ℓ≤y^(2^(−i)), i≥0, stopping when empty below 67. Each block has Σwℓ bounded by an absolute constant, so its product density is bounded below uniformly. In block i take even and odd inclusion-exclusion truncations U_i and L_i through degrees 2D+2i and 2D+2i+1. If I_i is the indicator of avoiding the block, 0≤I_i≤U_i and L_i≤I_i. A lower weight is

    ∏U_i − Σ_i (U_i−L_i) ∏_{j≠i}U_j ≤ ∏I_i.

In the independent residue model the block differences have expectations ≤C^(2D+2i+1)/(2D+2i+1)!. Choose a fixed D large enough that the sum of these divided by their block product densities is <1/2. Thus the main term retains at least half the product. Every expanded modulus divides L times a squarefree integer ≤y^C′ since Σ(2D+2i+1)2^(−i)<∞. The total number of classes with multiplicities is at most a fixed power of log X, using 32^ω(m)≤m^5 and at most one term per block choice per squarefree index in each product. Apply the Siegel–Walfisz estimate used in growing-shifts.md §3 in this fixed polylogarithmic range. Its summed error is negligible. This proves the lower bound.

For each such residual, every nontrivial divisor is ≥y. The preceding counts remove only o(X/(log X (log log X)^32)) inputs for tests 1–3 at Y=y and test 4 at Y=X^(1/3)(log X)^4. Consequently many primes on this progression have no such **new** transfer from a divisor of any individual residual in the indicated ranges. These primes may already have small direct hits. The sieve does not impose the earlier simultaneous misses. The conditional obstruction above and this unconditional count have different hypotheses.

**Review and replay.** Three independent analyses supported stopping the four-list implication at the conditional obstruction. Two further checks agreed on the fourth-test congruence and estimate. A concern that z=0 might require roughness was withdrawn after checking H=a²q directly. No unresolved dissent. The local controls include both exceptional direct hits at p=337 and positive z on both sides, with a failed divisibility control in each case. To replay from this directory with assertions enabled

    for t in four_lists transfer_count; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### Returning to the original exit after the F1 formula at 63

Recall k=(p+167)/6552. A natural attempt to convert this formula into the required exit keeps the whole factor 1638 in the common divisor R. Since 167·5375=1+6552·137, this is exactly the following two-variable problem

    f=167+6552i,     Q=5375+6552j,      i,j≥0,
    w=137+5375i+167j+6552ij,            w | 1638(k+i)².

Indeed N=1638(k+i), H=1638w, and conversely 1638|R forces both congruences. Here the lifts are taken modulo 6552, not modulo the full 4R. Hence both may be positive. This is still the original graph. The axis i=0 asks for a divisor of 1638k² congruent to 137 mod 167. The axis j=0 asks for a divisor of 1638(5375k−137)² congruent to 137 mod 5375 using M instead.

* For p=288084721, (i,j)=(53,0) works. At p=2839433521 both axes miss and both direct sides at 63 and 167 miss, yet (i,j)=(295,2) gives (1933007,18479). The two lifts really can matter.
* Even allowing both lifts, at p=146823601 none of the 260 exits in the smaller orientation has 1638|R in either orientation. This disproves the progression-wide version. It already has the unrestricted exit (11,511855), so it is **not** a counterexample under all the earlier misses. No claim that the controls meet the simultaneous-list assumptions is intended.

For the last check write N=RC,H=Rt,M=R(CQ−t) with gcd(C,t)=1. Swapping replaces R by M/t since N′=(M/t)C and H′=(M/t)(CQ−t). Both common divisors divide M, so the filter Q≡5375 mod 6552 is necessary. Enumerate 1≤R<p/2 by the earlier normalized two lifts with f<p and test both common divisors. Independent reviews checked exhaustiveness, the swap and integer widths. On the positive control 22859761 the scan finds three retaining exits, two only after the swap. At 9886801 it finds none. Replay locally

    nice -n 10 python3 common1638.py | cmp - common1638py.log
    nice -n 10 cc -O3 common1638.c -o /tmp/esc_common1638
    nice -n 10 /tmp/esc_common1638 | cmp - common1638.log

**Next lemma and stopping test.** Keep both lift directions and free all factors of the common divisor except one. On the 1081 branch test whether some exit must have 13|M. This is much weaker than fixing the squarefree part to 13 or requiring 1638|R. It is equivalent to 13|R in at least one orientation, since R·R′=(R/t)M, both divide M and 13 is prime. The exact positive-input problem with V,W as above is

    f=11+52i,   Q=19+52j,    h=4+19i+11j+52ij,
    h | 13(3V+i)²    ⇔    h | 13(5W+pj)²,         i,j≥0.

These follow from N=13(3V+i), M=13(5W+pj), H=13h. The earlier N₁₁,M₁₉ misses force i,j>0. Seek a pointwise argument that the count on this grid cannot vanish, permitting new common factors. First check whether the claim already fails on the broader progression p≡1081 mod 1560 with F=39 by a complete smaller-orientation enumeration filtering Q≡19 mod 52. Stop that broad implication at the first certified failure, checking the precise earlier misses separately. If it fails, do not assume an exit contains 13. Use the same grid with a variable prime r dividing M, and identify how a missing grid at 13 forces a usable alternative r. A positive count on one fixed grid is sufficient, and failure at one fixed grid is not a counterexample to the conjecture. No unconditional proof of universal exit existence or final Lean theorem is ready.

### 06:16 Pacific. What retaining 13 actually requires

**Status of the open step.** On p≡1081 mod 1560 with F=39 the broad falsification check found no failure up to 10⁹. There are 4096 eligible primes in this range. For each the replay constructs one exit using the smaller orientation, checks Q≡19 mod 52 and exact fractions, swaps when needed and verifies a legal last step with 13. The prime filter uses reciprocity at 7,11,19,23,31, with the characters at 2,3,5,13 fixed by the progression. The direct character check confirms F for each row. A miss would have triggered exhaustive enumeration up to R≤(p−1)/2 and stopped the test. All 4096 witnesses use a genuine split defined below. Stop increasing this range. This is a finite control, not a lower bound for every input.

For Q≡19 mod 52 put M=(pQ+1)/4 and

    T=(Q+1)(2Q+1)/4,    G=gcd(M,T)=gcd(M,(p−1)(p−2)/4),    Z=M/G.

Here Z is local to this section. The gcd identity follows by multiplying the latter product by Q² modulo 4M. Every exit at Q is equivalent to

    H=M x/y,    gcd(x,y)=1,    xy|M,    x+y=mQ,

by reducing H/M and using H|M², 4M≡1 mod Q. Swapping exchanges x,y. Conversely these equations give f=(4H+1)/Q, N=(M+H)/Q and zero error. To use 13 in the last move, exchange x,y if necessary so 13∤y. Then 13|H,N and (f+52,Q+52) is a legal start with prime 13 and slope 1, stopping immediately if already solved. A proof still has to produce Q,x,y from p.

Define J=xy/gcd(xy,T) and h=JT/(xy). Thus gcd(h,J)=1 and J|Z. An unsplit choice H=h₀ Z^i with h₀|G² and i=0,1,2 includes every case where Z is a prime or 1. The cases i=0,2 are impossible by (*) above applied to H or M²/H, since p≡1 mod 5. The middle case i=1 is exactly J=1 by reducing h₀/G. Thus J>1 forces Z composite, with a genuine split of Z² between H and its complement. This statement allows gcd(G,Z)>1.

**A conic for the split.** Set U=2x,V=2y. Then

    J(U+V+2m)(U+V+m)=2hm²UV,    K=2hm²/J−2>2.
    V′=KU−3m−V=(U+m)(U+2m)/V.

Reflecting the larger coordinate is an auxiliary calculation on this equation. It changes no legal move. For J=1,2 it preserves integrality, m|U+V and gcd(U,V,m)=gcd(2,m). The last equality initially follows from gcd(x,y)=1. Sort U≤V and reflect while V²>(U+m)(U+2m). The sum decreases strictly. At a terminal pair

    h ≤ J(2/m²+3/(mU)+1/U²).

Indeed for U≤V≤√((U+m)(U+2m)) the expression for h is decreasing in V, so use V=U. Every original pair occurs up to order on the bi-infinite recurrence (U,V) ↦ (V,KV−3m−U) through some terminal pair. Both signs of the index are essential.

**Complete decision at J=1.** For m≥3,U≥2 the bound gives h<1. For m≥5,U=1 we need V=m−1 by m|U+V and the terminal inequality, hence h=3/(m−1)<1. The case m=4,U=1 violates the gcd condition. For m=1,2 the bound together with hm²>2 gives U≤3. Checking the remaining pairs gives only (m,h,U,V)=(1,3,3,4),(1,5,1,2),(1,6,1,1). The periods modulo 104 are 24,28,112. Requiring U,V even and U+V≡38 mod 104 leaves only h=5 and indices n≡9 mod 28 on

    a₀=1,  a₁=2,  a_{n+2}=8a_{n+1}−3−a_n,    Q=(a_n+a_{n+1})/2.

The equation implies gcd(a_n,a_{n+1})|2, so the two halves are coprime, and the signed sequence stays positive. On these indices Q≡2 mod 5. The condition xy|M becomes exactly

    B=(Q+1)(2Q+1)/5=4xy,    p=2Q+3+cB.

Indeed Q is a unit modulo B and (2Q+3)Q+1=5B. Equivalently Q+1|p−1 and (2Q+1)/5|p−2. Here c≥1 by size and p≡1 mod 5. Conversely M=xy(5+cQ), which gives the original exit explicitly.

On p≡1238161 mod 1441440 compatibility with this progression restricts n to **149,233,401 mod 420**. This tests compatibility, not equality with a particular p. The finite recurrence modulo 2·32·9·25·7·11·13·61 returns to its start in 16800 steps. For every n≡9 mod 28 test gcd(B,1441440)|1238161−2Q−3. The surviving indices all give Q≡−1 mod 61. Consequently **p≡1 mod 61 is necessary** for any unsplit exit on this narrower progression.

The first possible unsplit hits below are sharp for primes with F=39. Neither row assumes all earlier tests fail.

| progression | signed index | Q | c | first eligible p |
|---|---:|---:|---|---:|
| 1081 mod 1560 | 9 | 95613927 | 8+15j | 8202223197091835641 |
| 1238161 mod 1441440 | −19 | 18846771579130007 | 4436+4620j | 73491897785893743342833275483427810161 |

The sequence grows strictly in both outward directions. In the first row every other compatible index has n≤−19 or n≥37. In the second every other has n≤−187 or n≥149. Already B at these cutoffs exceeds the displayed p in the respective row. Earlier j≥0 at the winning index fail a necessary character or the base-2 Fermat test. The replay certifies j=149 and 111 respectively by recursive Lucas certificates, checks F, the two fractions after the first, and the legal move. The second prime is 1 mod 43, so it also admits the earlier f=559 rule. The first bound concerns the unsplit method alone.

The n=−19 condition is even compatible with the earlier conditional obstruction for 33 forms. Here gcd(B,L)=19032 for the modulus in four_lists.py and the two prescriptions agree on this gcd. Every extra prime dividing B is >127. Since p is 1 or 2 there, none of p,p+d,pd+1 vanishes for d≤63. This retains local admissibility, so Dickson would give examples with all those misses and this very exit. No reliance on that conjecture enters the recurrence or its thresholds.

**J=2 is impossible on the narrower progression.** We have h odd, m odd since xy even and gcd(x,y)=1. The valuation of 2 in xy is v₂(Q+1)−1. As xy|M, we have v₂(pQ+1)>v₂(Q+1), forcing v₂(Q+1)=v₂(p−1)=4. Thus Q≡15 mod 32. The terminal bound gives U≤6 (use h>4/m² for m=1). At m≥9,U≥2 the bound is <1. For m≥9,U=1 again V=m−1, h=6/(m−1)<1. The six terminal pairs and their periods modulo 832m are in grid13_two.log. Only (m,h,U,V)=(1,5,6,7) attains both label congruences, at signed indices n≡−7 mod 168. Its recurrence has K=3, returns modulo 18 after 168 steps, and forces Q≡8 mod 9 on these indices. Thus 9|T and 9|xy. But 4M≡4·8+1≡6 mod 9. Contradiction.

**Four constructive branches.** On p≡1238161 mod 1441440 the following extra congruences force xy|M. Take the indicated Q,x,y, put H=Mx/y and start at (f+52,Q+52) as above. The checks only use p and the table.

| p condition | Q | x | y | J |
|---|---:|---:|---:|---:|
| 21 mod 25 | 19 | 13 | 25 | 5 |
| 49 mod 128 | 175 | 143 | 32 | 8 |
| 56 mod 121 | 175 | 1573 | 2 | 11 |
| 134 mod 343 | 279 | 4459 | 5 | 49 |

The first contradicts the assumed miss at 19. In the other rows x+y is 1, 9 or 16 times Q, respectively. The replay checks all lifts of the stated extra modulus and verifies F=39 controls, without assuming the controls miss at earlier labels.

**Pointwise restriction for every J.** For all exits above,

    h ≤ 42 J⁵ exp(√(2 log J log(2Q))),     4T/h | p−2Q−3 ≠ 0.

For the first inequality we can assume h≥9J, so K≥16. Apply the reflection over positive rationals. After s steps the coordinates have common denominator dividing D=J^s, and m|D(U+V) since U+V′=(2hm²/J)U−3m−(U+V). While m≤U≤V, we have V′≤6U, hence V≥(K−9)U and V′≤6U/(K−9). Thus after at most 1+log(2Q)/log((K−9)/6) steps the minimum is <m. If the other coordinate exceeds √6 m, reflect it once more. Both are now ≤√6 m. Their product is at least m/(2D²), since the sum is at least m/D and the minimum at least 1/D. The conic gives hm≤42JD². Use (K−9)/6≥h/(8J) to get

    log h ≤ log 42 + 5 log J + 2 log J log(2Q)/log(h/(8J)).

If log h exceeds log(42J⁵), the excess squared is at most 2 log J log(2Q), as claimed. For the divisibility use 4T/h|4xy|pQ+1 and (2Q+3)Q+1=4T. Equality p=2Q+3 would give M=T and J=1, excluded by the classification and p mod 5. Hence J=Q^{o(1)} implies Q≤p^{1/2+o(1)} along any sequence with Q growing. This restricts candidate exits and does not prove any exist.

**Reviews and replay.** All three reviews support the conic reduction. The signed index correction matters, since considering only nonnegative indices would miss the first compatible Q in the second row. Two checks supported the rational descent and a separate audit confirmed the J=2 contradiction. No outstanding dissent. Run in this directory with assertions enabled.

    nice -n 10 cc -O3 grid13_seek.c -o /tmp/esc_grid13
    nice -n 10 python3 grid13_replay.py /tmp/esc_grid13 | cmp - grid13_replay.log
    for t in grid13_conic grid13_two grid13_rules; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### Next positive step. Keep both sides of the residual split

At p=3671761 (F=39 on the broad progression), the very first possible Q=19 already works. G=65, Z=179·1499 and the only coprime pair up to order is x=895=5·179, y=1499. No divisor b|Z has −b in the signed support of G. Thus even at the first successful Q one may need to put residual factors on both sides. The weaker one-sided search first succeeds at Q=227 with b=58713. This example, checked in grid13_rules.py, does not assume earlier simultaneous misses. Do not restrict the next search to a single residual divisor on one side.

**Next lemma and stopping test.** Seek a constructive split, preserving the original 13 condition and freeing J. Put H=s a² with s squarefree. At fixed Q the exact test is

    s|M,    a|M/s,    4s a²≡−1 mod Q.

This is equivalent to the full test H|M² by valuations. Local solvability requires (−s/ℓ)=1 for every prime ℓ|Q. For prime Q on this grid, −13 is always a square by reciprocity, but a square root modulo Q alone is not a divisor of M/s. First test whether the squarefree part can always be taken to divide G at *some* Q in the grid. This allows genuine splitting and arbitrary square factors outside G. Since H′=M²/H has the same squarefree part it suffices to use the smaller orientation and Q≡19 mod 52. Start with the recorded controls, not a larger sample. Stop this extra restriction on a certified full miss with an unrestricted grid hit. If it fails, isolate the forced outside prime and keep both possibilities s|G and s∤G. The desired next implication is an actual divisor in one of the root classes for at least one Q depending on p, rather than a bound on Q for a hypothetical solution. The grid itself is a sufficient subproblem of universal existence. Neither its pointwise success nor the general exit guarantee is established. No full theorem is ready for Lean.

### 06:50 Pacific. Two one-sided ways to construct an exit

**Squarefree check.** The same 4096 primes, with no increase of range, all have an exit with s|G at some Q. This is finite evidence only. At p=155521 there is no exit with s=13 even if Q is freed. Write H=13a², N=13ac in the smaller orientation. Then p/52<ac<p/26, so the smaller factor is at most 77. Checking both orders gives none. For s=26 instead the grid works at (63,799) and (7759,33039). The original Q=19 example has s=2273 outside G. The independent checks agreed. At any exit the identity

    −p(f+2Q+3) ≡ (p−1)(p−2) mod 4s

follows from 4s|p+f and 4s|pQ+1. Thus s|G iff 4s|f+2Q+3. This does not supply the required divisor in a root class.

**A separate constructive restriction.** Free s again. For p≡1081 mod 1560 and Q≡19 mod 52 write W=M/13. We can find an exit with t=H/gcd(N,H) dividing 13 iff W has an ordinary positive divisor in one of the three classes

    −1,   −13⁻¹,   −13  mod Q.

Indeed gcd(N,H)=gcd(M,H), so t is the numerator of H/M in lowest terms. For numerator 1 take H=M/y, y|M and y≡−1. Such y is either a divisor of W or 13 times one. For numerator 13 take H=13M/y, y|W and y≡−13. These triples produce f=(4H+1)/Q. Cancellation in the last construction is allowed. If 13 does not divide gcd(N,H), swap the first two denominators, preserving Q, before using the legal last move with prime 13 from (f+52,Q+52). The one-sided condition need only hold before the swap. Splitting the prime occurrences for signed forward and backward reachability gives exactly the old unrestricted test, with no new existence implication.

Here are two equivalent searches for the union of those three classes. The letters m,k are local to this section.

    A    H=169k,   N=13mk,   f=52mk−p,   fQ=676k+1.
    B    H=k,      N=mk,     f=4mk−p,    fQ=4k+1.

In fact t=13 forces 13|gcd(N,H) by H|N², giving A. The case t=1 gives B. Both are sufficient and can overlap. For H=dk and p+f=zk m with (d,z)=(169,52) or (1,4), respectively,

    0<f≤(4dk+1)/19<zk,    k≤(19p+1)/(19z−4d).

Thus f=zk−(p mod zk) is the only possible candidate. This is a complete finite decision including both orientations, without a guessed shift cutoff. Equivalently put x=13 or 1, respectively. Then

    f(mQ−x)=xp+m.

For A it suffices to take f|13p+m, f≡−p mod 52m, with p∤m. Indeed f is coprime to m and f divides 676k+1 by multiplication by m. Then Q≡19 mod 52 since f≡11 mod 52. In actual solutions the k bound gives m<p (use m≤p/z+1). For B one may simply take y|p+m with y≡19m−1 mod 52m. Then f=(p+m)/y, Q=(y+1)/m. Since y≡−1−m mod 4m we have p+m≡−py mod 4m, so 4m|p+f. The converse follows directly. At m=1 both tests ask for a divisor f≡11 mod 52, of (13p+1)/2 for A and (p+1)/2 for B. In B use (p+1)/2≡21 mod 52 and complementary divisor 35 mod 52.

**Sufficient pointwise factor counts for A.** For m=1 put D=(13p+1)/2≡7 mod 52. If at least 11 prime occurrences r of D satisfy r⁴≠1 mod 52, A works. When 7|D, nine such occurrences in D/7 suffice. For m=2 on p≡1238161 mod 1441440, put D=13p+2≡15 mod 104. Then 45|D. Seven prime occurrences in D/45 with 25 among their powers modulo 104 suffice. These tests count multiplicities.

Finite proof in grid13_kernel.py. Start with the divisor residues of 1,7,45 respectively and the product residue of that base. Modulo 52 forbid 11 and 29, the two complementary targets in D. Modulo 104 forbid 63 and 25. Append any allowed prime residue r by taking B union rB for the divisor residues B and multiplying the product by r. Drop states meeting a target. Skipping the other factors is safe since a divisor of the partial product divides D. Every unit has order dividing 12, and modulo 52 containing 29 among the powers is equivalent to r⁴≠1 by the components modulo 4 and 13. The numbers of surviving states starting at length zero are

    1,14,95,380,722,570,275,144,69,23,5,0
    1,12,66,158,156,98,50,19,3,0
    1,19,149,381,277,80,9,0.

Each penultimate stage permits the correct total residue as witnessed in the replay. Sharpness is only for abstract lists. At p=66102961 both m=1,2 in A fail but m=1097 works. At p=214571281 take m=1,f=48093563 and at p=93490321 take m=2,f=48614967. All three examples have F=39 on the narrower progression. No earlier simultaneous misses are assumed.

**Stopping results.** A alone fails even allowing every m at p=450967441, F=39 on the narrower progression. All 27462760 possible k fail. B works with k=5123, f=3, Q=6831, and the earlier squarefree search works with s=13, f=167, Q=227. The independent R,t enumeration confirms the A failure. For that check any A solution has f<p. Otherwise mQ=13+(13p+m)/f≤26+m/p forces m=1,Q=19 and 6|13p+1, impossible modulo 3. Thus R≤p/2, 13|R, t=1 or 13 and 169|Rt suffice in the normalized search. In the other direction B alone fails at p=1489321 after all 393015 possible k, while A works with k=21767, f=774447, Q=19. Stop both single-rule claims. Among the original 4096 primes A missed 51 and B missed 69, with no shared miss. Each success was replayed with exact fractions and a legal final step. No inference of independence or pointwise coverage follows. The s|G and one-sided checks can use different exits.

**Review.** Independent reviewers confirmed the two-arm derivation, the three divisor targets and the seven-factor criterion. Tracking the total product explains the count 277 instead of 276 at one intermediate step. No dissent on the equivalences. Replay locally with assertions enabled.

    for t in grid13_kernel grid13_direct grid13_parameter grid13_short; do
        nice -n 10 cc -O3 "$t.c" -o "/tmp/esc_$t" || exit 1
    done
    nice -n 10 python3 grid13_kernel.py /tmp/esc_grid13_kernel | cmp - grid13_kernel.log
    nice -n 10 python3 grid13_direct.py /tmp/esc_grid13_direct /tmp/esc_grid13_parameter /tmp/esc_grid13_short | cmp - grid13_direct.log

**Exact next lemma and stopping test.** Given failure of B for every m, force A for some m, or disprove the combined restriction. For B each m forces (19m−1)(f+p)≡0 mod 13, so either f≡11 mod 13 or m≡11 mod 13. The latter is the only way a B solution can have 13∤N. In particular for each m≡11 mod 13, any divisor f|p+m with 13∤f and f≡−p mod 4m gives B, since (p+m)/f≡0 mod 13 and Q≡1/m mod 13. Use this exception rather than imposing 13|N on both arms. Couple the ordinary divisor restrictions on p+m and 13p+m via their difference 12p and gcd dividing 12m. On the existing 69 B misses first test whether A may be forced with 13∤m and a proper divisor f of 13p+m below a specified bound. In fact 13|m in A would give B, so that part is automatic. A concrete stronger target is m≤√p. Stop that extra bound on the first certified failure using the k loop, then keep both sides of (m−1)k<p/52. Do not extend the same sample count. A failure of both rules would require allowing numerator t outside {1,13}. The earlier fixed-start theorem is still conditional on an exit. No universal result or final Lean theorem is ready.

**06:53 update, short-parameter test completed.** All 69 B misses have an A hit at m≤√p. The largest least m was 3932 at p=557885161. The independent loop takes each m and checks

    p/(52m) < k ≤ (19p+1)/(988m−676),    52mk−p | 676k+1.

The upper bound is exactly Q≥19. Both the Python and C searches passed the existence check. The replay above verifies the solutions. Stop the finite test here.

**Next live implication.** Use the unshifted integer V=(p+11)/52. For every i≥0 let f=11+52i. B failure implies the ordinary divisors of V+i avoid −1/52 mod f, since H=13d for such a divisor d gives B with Q≡19 mod 52. A failure is exactly avoidance of −1/676 mod f in the same divisor sets, for every i, by H=169d. In both cases a positive integral Q is automatically on the grid by reduction modulo 52. Preserve also the B exception m≡11 mod 13 above for f off this grid. The dual sets are the divisors of (19p+1)/52+pj at Q=19+52j with the three targets above. Seek a contradiction from both sets of avoidances, using the shared integer p and allowing i,j to vary.

For an A hit with B absent, set y=mQ−13. Then no d|m can be 13 mod f and no d|y can be 13 mod Q. Otherwise H'=13kd divides N or M respectively and gives B at the corresponding fixed label. The first replacement has 13|H' so Q' remains on the grid. These are restrictions on an existing A hit only. Do not start a proof by assuming one. A concrete next test from p alone is to use d|V+i with (52d+1)/f or (676d+1)/f integral, and retain the possibility d=(V+i)/m. Test whether the **whole** divisor or its quotient by one prime suffices at some i when B fails. Equivalently, can A then always take m=1 or prime? Use the 69 B misses and the full m,k bounds above. Stop this extra restriction on the first full miss, checking the unrestricted A witness, and allow composite m. The actual open lemma is that B failure forces some A hit, not that the quotient is prime. No lower bound or completion date for a universal proof is available.

### 06:54 Pacific round. Composite quotients are necessary, and fixed algebraic labels cannot suffice

**Stop the prime quotient test.** At p=17126761, on the broad progression with F=39, the entire A list in (m,k,f,Q) order is

    (14,   23526, 167, 95231)
    (3261,   101,  11,  6207).

Here 14=2·7 and 3261=3·1087. B has no solution. This is the first full failure reached on the 69 saved B misses. The first row gives the p-specific legal move (219,95283) → (167,95231), with error 1170481 → 0. The second gives (63,6259) → (11,6207). Both use 13 and slope 1. This disproves the stronger restriction, not A or B together.

For a short independent certificate let x=13 for A or 1 for B, z=4x. Then

    H=x²k,   N=xmk,   fQ=4x²k+1,   fy=xp+m,   y=mQ−x.

For m≤T=1+floor(√(p/z)), enumerate f|xp+m and test zm|p+f and Q. For m>T use k≤(p−1)/(zT) by (m−1)k<p/z, with m=floor(p/(zk))+1. This exhausts both orientations since Q≥19 gives 0<f<zk. The independent certificate agrees with the k loop.

**A positive rule off the f grid.** In B, p=mfQ−m−f. Necessarily f or m is 11 mod 13. If m≡11 mod 52 swap m and f in this equation. The new H=(mQ−1)/4 is integral and divides the new N=fH. Hence the only extra m classes needed when f is off the grid are 24,37,50 mod 52. On p≡1238161 mod 1441440 with p≡23 mod 47 take m=24,f=47, k=(p+47)/96, Q=(4k+1)/47. Indeed p≡49 mod 96 and 47|p+24. The equation gives Q≡3 mod 4 and Q≡1/24 mod 13. Swap denominators for a last step using 13 if required. At p=461057521 this gives Q=408739. This input is a control for the progression only.

**Unconditional limitation of fixed formulas.** Consider any finite collection of nonzero polynomials in two variables with fixed coefficients. Permit arbitrary selection, depending on p, of one polynomial vanishing at (p,f) and another vanishing at (p,Q). On the broad p≡1081 mod 1560, F=39 branch no such collection can always select an A or B solution. In fact there is a fixed reduced arithmetic progression of primes on which *both* A and B solutions exist and at most O(√X) inputs up to X have an A or B solution described by this collection. Thus infinitely many primes on it escape the collection by the prime number theorem in a fixed progression. This concerns the labels in the orientation satisfying A or B. It places no such restriction on a fixed starting seed with an adaptive path, on changing the numerator t, or on factor-dependent choices outside algebraic functions.

**First, an elementary exclusion.** Given C≥1 we can require by finitely many congruences that every A or B witness satisfy

    k>C,     and either m>C or min(f,Q)>C.                     (E)

Take p≡2 to high precision at 13 and p≡1 at every other small prime. It suffices to use all primes through max(31,676C,C²+13) with powers exceeding that maximum. This ensures the progression and F=39 by reciprocity. If k≤C then 4H|(p−1)(p−2), impossible by (*) in “Exact restriction on H” since p≡1 mod 5. Suppose m≤C and f≤C or Q≤C, with the m bound applying to both alternatives. One of f,y is then at most C²+13. Denote that factor of xp+m by b.

In A, if 13|m the same exit is B with parameter m/13 and new k=169k, so handle it there. Otherwise 13∤13p+m and b|13+m by the prescribed residues. If b=y, then 19m−13≤m+13 forces m=1 and y=6, which does not divide 14. If b=f, then f≡−1 mod 4m, so 4m−1≤m+13 gives m≤4. No f≡11 mod 52 divides any of 14,15,16,17.

In B, b divides

    D(m) = (m+1)·13^(v₁₃(m+2)−v₁₃(m+1)).

For 13∤m, both f and y are −1 mod m, and f≡−1 mod 4m. Thus b≥4m−1. Write b=aD with a a power of 13 dividing m+2 and D|m+1. Put c=(m+1)/D. If a=1 this is impossible by size. Otherwise m≥11, and m|a+c since bc=a(m+1). Now c≤a(m+1)/(4m−1)<a/2 and a≤m+2, so a+c=m. This gives a|c+2 with 0<c+2<a, a contradiction.

For 13|m, write m=Lu with L the exact power of 13. Here b|m+1 and y≥19m−1, so b=f. Since f≡−1 mod 4u and f≡−2 mod L, we get f≥4u−1 and c=(m+1)/f≥(L−1)/2 by 2c≡−1 mod L. Their product exceeds Lu+1 for L≥13,u≥1. This proves (E).

**Counting algebraic outputs.** For any fixed nonzero polynomial P and positive integer output b≤K√X, the condition P(p,b)=0 holds at O(√X) inputs p≤X apart from finitely many constant b. Indeed each b gives at most deg in p many roots unless all coefficients vanish at b, which can happen for only finitely many b. Here mk=O(p) from (m−1)k<p/(4x) and k≤(19p+1)/(76x−4x²), hence fQ=O(p). Apply the count to the smaller of f,Q. Outside O(√X) inputs one label is a constant from a fixed finite list.

With f fixed, Q is (4x²k+1)/f or (x+(xp+m)/f)/m. With Q fixed, f is (4x²k+1)/Q or (xp+m)/(mQ−x). Substituting into the polynomial for the other label gives nonzero polynomials in (p,k) and (p,m) after clearing denominators, since each substitution is nonconstant in the second variable over the field of rational functions in p. Apply the count to the smaller of m,k. Apart from O(√X) inputs either k is in a fixed finite list or m and one label are both in fixed finite lists. Choose C covering these lists and apply (E). The lists come from the given polynomials, independent of the eventual progression.

To ensure actual solutions on the progression, choose two distinct fresh primes R,S≡11 mod 52 above the cutoff. Additionally impose 13p≡−1 mod R and p≡−1 mod S. The Chinese remainder theorem gives a reduced class compatible with (E). A uses m=1,f=R and B uses m=1,f=S by the earlier divisor criteria. There is no requirement that these newly chosen constants be in the original menu. The obstruction does not rely on the absence of solutions. These same primes are 1 mod 792, so the earlier f=143 rule also gives an unrestricted exit. This is not a conclusion for the narrower progression.

**Stronger but conditional observation.** Under Dickson's simultaneous prime-values conjecture one can instead make all four parameters m,k,f,Q larger than any prescribed C in every A or B hit on the broad branch. For labels f,Q≤C taken individually, the small-prime contents of p+f and pQ+1 under the same local prescriptions are fixed: use f+1 or Q+1 away from 13 and f+2 or 2Q+1 at 13. Let U exceed C and 13 plus every such content. Add the forms p+m for m≤U and 13p+m for m≤U with 13∤m. Strip each form by its fixed content, namely D(m) or 13+m for these latter forms, and include p. Choose the small-prime cutoff above all contents and the number of forms, with exponents high enough to make every stripped form a unit at the specified primes and to apply (E) at U. As functions of the progression index, at each larger prime each linear form excludes at most one class. Remove duplicates. The forms are admissible. Under the conjecture take simultaneous prime values. If m≤U then f or y divides the content since the residual is prime, giving the same contradiction as above. If f≤C then k divides p+f, so either k divides the content or m is bounded by that content. If Q≤C then 4xky=pQ+1, so either k divides the content or y is bounded by it, giving m≤U. Both alternatives are excluded. This conditional result is separate from the unconditional polynomial limitation.

**Review and reproduction.** The independent split and direct enumeration agree. Two reviews supported the congruence exclusions. One recommended a convex-curve lattice argument for the polynomial extension, another found the shorter output count used here. No outstanding dissent. The local program checks the two witnesses, the off-grid control, both content exclusions through m=1000 and an example of the two fresh primes. The latter checks identities at representatives, without assuming they are prime.

    nice -n 10 python3 grid13_menu.py | cmp - grid13_menu.log

### Next live step. Use the two labels at one common divisor

Return to the original positive-input grid. Put V_i=(p+f)/52, W_j=(pQ+1)/52, h=(fQ−1)/52, with f=11+52i, Q=19+52j. Define

    g=gcd(V_i,W_j)=gcd(V_i,h)=gcd(W_j,h),   r=h/g.

The last equality uses gcd(Q,h)=1. The exact exit test is r|13g since H=13h, N=13V_i. Neither existence nor an exit is needed to evaluate r. In particular min r≤4 from i=j=0, but g=1 there when p≡1 mod 8, so this observation alone gives no exit. A or B succeeds on the grid iff r=13 or 1 at some pair. For B originally off this grid, keep the extra classes 24,37,50 above separately. The simple formulas just ruled out were a restriction on A and B, not on this exact test.

**Next lemma and stopping test.** On simultaneous A and B failure, try to force a grid pair with r=2,3,4 and r|g. These are genuine original exits and would suffice even without a proof of B failure implying A. For each t=2,3,4 the sufficient direct test is

    k | (V_i/t),    f | 52t²k+1,    t | V_i.

Indeed h=t²k, V_i=tmk and r=t/gcd(t,m), so the test also allows reductions to a lower numerator. Conversely r=t with t|g supplies k=g/t. On the opposite label replace V_i,f by W_j,Q. Use the same t on both sides. Start with a structural check before any search. At f=11, V_i=(p+11)/52, B and A already exclude divisor residues 4 and 2 respectively. For t=2, the divisor tk would have to be 2 mod 11. For t=3, it must be 5 mod 11, and removing its factor 3 yields 9 mod 11. Here 3|V_i always, so the existence of a divisor 5 mod 11 is **not** by itself ruled out by deleting an unrelated 3. Check this carefully using the full cofactor. At Q=19, classify the permitted prime residue lists of (19p+1)/260 after enforcing A and B and test the extra three conditions including valuations. If these labels supply no implication, stop treating them as sufficient. Move to the first variable label using V_i or W_j, testing whether either r|13g is forced or a strictly smaller r can be obtained without presupposing an exit. A pair of equal minimal r with inadequate g blocks a descent on r alone. Keep the fixed-start theorem conditional and avoid using density or a successful target as initialization. No final Lean theorem is ready.

**07:03 update. The two fixed labels have now been checked.** At Q=19, W₀=(19p+1)/52 is odd and prime to 3. Thus none of t=2,3,4 can help here. The A/B misses leave ten multiplicity lists for W₀/5, recorded in grid13_lists.log. At f=11, V₀ is odd so only t=3 can help. For Z=V₀/3 it requires a divisor k≡9 mod 11, and this suffices by taking H=117k. Under the two avoidance tests at this f, Z has only the following possibilities, ignoring prime occurrences 1 mod 11.

* p≡1 mod 11 leaves [6], and 3 leaves [3,6], [6,6,6], [7]. None yields t=3.
* 4 and 5 are already impossible by the two divisor tests.
* 9 permits seven lists. All give t=3 except [3,7] and an odd number of occurrences 10.

To reproduce, Z≡6p mod 11. Every divisor of Z avoids 2,4,5,8 since V₀=3Z. At Q=19 use W₀/5≡3 and the three earlier targets with multipliers 1,5. Require the complement of each divisor to pass too. Append nondecreasing prime residues, forming the union of the old subset products and their multiples by the new residue. All powers must remain permitted up to the chosen multiplicity. The only repeatable nonidentity residue is 10 at 11, and multiplying any other permitted nonidentity by it is forbidden. Two copies alone have product 1 and cannot give any of the required totals. This justifies reducing its multiplicity to parity. The independent list calculation agreed.

    nice -n 10 python3 grid13_lists.py | cmp - grid13_lists.log

**Next live step.** Stop at these fixed labels. Work on the variable g before assuming a solution. For t in {1,2,3,4,13}, put x=t/gcd(t,13). At a pair with r=t the exact obstruction is x∤g. Write fQ=1+52tg, V_i=mg, W_j=(mQ−t)g and gcd(m,t)=1. For a given g the least positive f,Q congruent to −p,−1/p modulo 52g are forced when both labels are below 52g. Otherwise retain the lift in one label. Use these relations to test a change of g which supplies x|g or a smaller r. A first definite falsification question is whether the minimum value of r among all grid pairs must itself be achievable at a pair with r|13g. At a B miss this minimum is 2,3 or 4. For any such t one has f≤(52tg+1)/19<52g, hence f=52g−(p mod 52g), g≤(19p+1)/(52(19−t)). Enumerate this finite range on the existing B misses and stop the minimum proposal on the first fully checked failure with a known unrestricted hit. A positive test would still need proof. A failed minimum calls for a change increasing r temporarily, not a new restriction on the legal moves. Throughout, r is an auxiliary integer at a label pair and changing it in a search is not itself a legal move. No proof ready for Lean.

### 07:24 Pacific round. The minimum fails, and a useful increase of r

**Stop the minimum proposal.** At p=1489321, the first saved B miss, the complete grid enumeration has no pair at r=1,2,3, only (11,19) at r=4 and two pairs at r=5, neither successful. The unique minimum has g=1, e=13 and no legal decreasing move. The first success is at r=6. For example (m,g,f,Q)=(77,372,167,695) works since 6|372. The legal step is

    (219,747) → (167,695),     e: 29913 → 0,      prime 13, slope 1.

The denominators are 372372, 3320875558 and 385390886253204. This is an auxiliary increase of r in the choice of target, not a move out of (11,19). Independent verification used both the stated g bound and a split at m≤170 using f|rp+m there and g≤floor((p−1)/(52·170)) otherwise. This input is on the broad progression only. It does not satisfy simultaneous A and B failure.

**A pointwise construction at f=167.** On the narrower progression p≡1238161 mod 1441440 put

    K=(p+167)/6552≡189 mod 220,    u=1638,    N=uK,    V=126K.

Here K is prime to 167 since p is prime. There is an exit on the grid at this f exactly when some b|K² has residue in

    T={−(52d)⁻¹ mod 167 : d|13·126²}.

Indeed H=13db then divides N² and Q=(52db+1)/167 is a positive integer ≡19 mod 52. Conversely any grid H is divisible by 13, and H/13 divides (13·126²)K², so factor it accordingly, even if the products share primes. The start (219,Q+52) and prime 13 work by construction. Taking b=K or K² alone covers **127 of the 166 nonzero p classes modulo 167**. These are residue classes, not a probability estimate. The full unrestricted f=167 test with H=d' b for d'|u² adds residues 42 and 127 already from these powers. To use such an off-grid exit one can choose a prime dividing gcd(N,H) and reverse the last step as in duality.md. No modified move is required.

More strongly, count prime occurrences of K which are not 1 mod 167. **At least 22 force a grid exit.** The only abstract missing list of length 21 after deleting ones is 16 copies of 43 and five copies of 101, requiring p≡14 mod 167. For the finite proof, T has size 90. Every divisor of K must on failure be in U={r≠0 : r,r² outside T}, of size 39. Start with the residue set {1}. Append nonidentity prime residues a from U in sorted order with repetition, replacing B by B union aB union a²B. This is exactly the support of the square of the accumulated product. Drop a branch as soon as it meets T. The numbers of remaining multisets at lengths 18,19,20,21,22 are 29,12,4,1,0. The threshold is sharp for abstract residue lists only. In the cases p≡40,127 a further simplification holds. K has residue 31,136 respectively. Testing all products b^i(K/b)^j for i,j in {0,1,2} leaves only b≡1 or K for every b|K. As K² is neither residue, there is exactly one nonidentity occurrence on a miss.

At p=982858801 the whole powers fail but b=9 gives Q=227 and an exit. At p=1093849681, K=166949 prime, the full f=167 grid test fails. The pair (153879,19) works. Thus the new fixed-label rule cannot settle this progression by itself.

**When the large prime must be discarded.** Assume further that K is prime above 167(167²+1)u² and that the full f=167 test misses. Then a grid exit with K|M exists if and only if

    p≡156 mod 167,    p≡167 mod 16043.

The earlier large-prime criterion in “A stronger obstruction to keeping the exceptional factor” applies with d=167,r=K. Its t below is an offset, not the last move's slope. Enumerating j|u² and i=0,1,2 excludes every K class with 167|4jK^i+1. On the remaining 37 classes, t|u² and 167|uK+t leave only

    (p mod 167,t) = (40,324), (40,27378), (70,567), (156,3969).

For F=167+4t the criterion needs c=(u²K/t+2u)/F integral. Since 167Q=4Kc+1, the grid requires 13|c and then a swap if necessary. Multiplication by 4t gives F|u(p−167). At t=324 this fails modulo 11 and at 567 modulo 5. For 27378, u²/t=98 so 13∤c. For 3969, F=16043 is coprime to 4tu and 13|c follows from integrality. This proves necessity. Sufficiency works even for composite K: set

    F=16043,   H=(26K+63)²/167,   c=(676K+3276)/F,   Q=(4Kc+1)/167.

The two congruences give integral H,c. Since 167(4H+1)=F(4Kc+1), Q is integral. N=63(26K+63), so H|N². Also K|M by 167Q≡1 mod K and p≡−167 mod K, using 167∤K. Here F≡27 mod 52, so swap the first two denominators before the legal last step with 13. The original F itself is not on the grid.

The positive control p=83767540573794001 has Q=164971295351810752906263. The negative control p=81877965493280881 has p≡1 mod 167, so none of the four offsets can retain K. Yet (63,19) works with H=299. Both K and p are certified prime in both controls. No assumption about earlier simultaneous misses is needed.

**A conditional limit on selecting the next Q.** For each g|V at f=167, try the least positive t≡−(52g)⁻¹ mod 167, hence Q=(52gt+1)/167, then free f at that Q. This even allows g to be a proper divisor of the actual gcd. Stop this selection rule at the following conditional obstruction. As in four_lists.py impose p≡17 at 2, 4 at 3, 2 at 13 and 1 at the other chosen primes, to high powers. Here K=13s, V=1638s. Impose simultaneous primality of p, s, all 32 earlier stripped forms through 63 and the stripped pQ+1 at the 16 Q generated by g|1638. There are 49 distinct forms after removing duplicates. The 36 chosen primes include all primes below 67, 167, and every prime of a,b,a+b for the original positive linear forms ap+b, ignoring zero. On the resulting progression each stripped form is a unit there. Every other prime sees at most 49 roots. Thus Dickson's conjecture would supply arbitrarily large inputs. This is not an assertion of actual simultaneous primes.

For those inputs the replay checks the earlier misses, the unrestricted f=167 miss with u=21294 and s≡28 mod 167, and the absence of any t|u² with 167|us+t. The large-prime criterion excludes s from every exit denominator. Consequently g divisible by s cannot lead to a successful Q since s|M. For the other g the 16 fixed Q all miss on the grid: W=(pQ+1)/52=Gz with z prime, and no b|13G² and i=0,1,2 has 52bz^i≡−1 mod Q. This blocks the proposed least-Q construction even when one fully re-solves each resulting label. These inputs still have the original f=559 exit since p≡1 mod 43. The obstruction concerns only how to choose an exit.

**Review.** Independent reviewers agreed on the minimum failure, the residue criterion and the large-prime exclusions. The swapped orientation was essential at 16043. The residue count and both large controls were replayed independently of the search. The simultaneous obstruction is a local admissibility calculation with the conjectural step isolated. Run locally in this directory with assertions enabled.

    for t in grid13_minimum grid13_167 grid13_pivot; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

**Parking note.** The prior algebraic obstruction extends to any fixed finite set of grid r values. For fixed r write r=t, V=mg, W=yg, y=mQ−t. Put x=t/gcd(13,t), g=xk at an exit. Then mk and fQ are O_t(p) since fy=tp+m and m=(p+f)/(52g). The earlier output count reduces to bounded k or fixed m and one fixed label. Bounded k is excluded by (*). If f is fixed then 4tm|p+f and f|tp+m. If Q is fixed then 4ty|pQ+1 and Q|t+y. Under the previous local prescriptions let A be the 13-part of tm or ty respectively, writing the two factors in either order as Au,v by coprimality. In either case for the fixed label d, 4uv|d+1, d|Au+v, and v/A≤(d+1)/(3d−1). At f one has A|f+2, so 2u+(f+2)v/A is a positive multiple of f smaller than f for f≥11. At Q use A|2Q+1 and u+(2Q+1)v/A<Q for Q≥19. This establishes the same obstruction, with no assertion about growing r, the other orientation or arbitrary factor-dependent choices.

### Next live step. Use variable factors without keeping the failed label's large prime

Keep the original initial-condition goal and allow the last prime to differ from 13. At p≡1238161 mod 1441440 the f=559 calculation suggests using any f≡559 mod 1120 dividing 35p+8. Then 280|N and H=35N/8 works, with last prime 5 since N/8 is a multiple of 35. Equivalently D=(35p+8)/13≡391 mod 1120 has a divisor 43 or −43 mod 1120 when requiring 13|f. The two target classes are complementary since 391≡−43². Do not require 13|f in the full test. A second orientation is f≡559 mod 1120 dividing 8p+35, with H=8N/35 and last prime 2. It cannot be removed merely by swapping labels. More generally any coprime a,b with 4ab|p+f and f|ap+b yields H=aN/b. This follows directly from fQ=4H+1 and gcd(f,b)=1 for p∤b. It uses the same original moves.

Seek a pointwise implication on the narrow class after f=167 fails, including the unrestricted test. Test first whether either of these two ratios is forced, beginning with the certified control p=1093849681 after checking the full f=167 miss. Stop the two-ratio implication on a certified double miss. If it fails, classify the exact residue obstruction on D together with 8p+35 and replace the fixed ratio by a factor-dependent choice. In particular seek a proof using a prime factor of D without requiring it to divide any final denominator. The earlier exclusion for 32 retained primes shows why that distinction matters. Do not extend the fixed-Q sample or interpret a conditional obstruction as an actual failure. No universal guarantee or final Lean theorem is ready.

**07:36 update. Stop the two-ratio proposal.** The existing control p=1093849681 has an unrestricted miss at 167 because its K is prime and p≡15 mod 167. Yet 35p+8=13·2944979911 and 8p+35=241·36310363 are factored into primes and neither has a divisor 559 mod 1120. The replay in grid13_167.py verifies both. In the general case put D=(35p+8)/13 and E=8p+35. The exact miss condition is that divisors of D avoid {43,1077,559,169} and divisors of E avoid {559,517} mod 1120. Indeed D≡391, E≡43, and the respective complementary pairs are {43,1077}, {559,169} for D and {559,517} for E. For D, a divisor 43 gives a solution on multiplication by 13, while 559 works directly. The affine denominator theorem above excludes the large prime D of this control from every exit denominator (use u=35,v=8,h=13 and no admissible f|13).

**A further restriction on using a failed factor as a label.** For any positive coprime u,v, suppose D divides both up+v and an exit label f. Put h=(up+v)/D, L=f/D, C=h+uL. Reduce H/N=a/b with N=sab, so f|pa+b. Thus

    4usab=CD−v,    va−ub=jD.

If j=0, the reduced ratio is exactly u/v. Otherwise D is bounded in terms of C,u,v even if it is composite and even in the larger orientation. For j>0,

    (Cv−4usbj)a=Cub+vj,     bj<Cv/(4u).

For j=−l<0,

    (Cu−4usal)b=Cva+vl,     al<C/4.

These follow by eliminating D. The displayed positive integer coefficients are at least one. Therefore a≤(Cu+v)Cv/(4u) in the first case and b≤(Cv+v)C/4 in the second. Using D≤va or D≤ub respectively shows D=O_{u,v}(C²). In particular if the ratio u/v fails, no exit with f≤p can use a common divisor D≫_{u,v}p^(2/3) with a sufficiently large implied constant, since C≤(2up+v)/D. For the control even f=D=2944979911 is impossible by the two explicit bounds with C=48. This calculation restricts the first label, separately from the earlier denominator theorem.

**Next live implication, superseding the two-ratio test.** Investigate whether a large factor excluded from denominators and small labels can be used in the second label Q, and whether that can actually force an exit. In reduced coordinates put y=mQ−t, where t/m=H/N in lowest terms. Then M=R y, H=R t, R=gcd(N,H), t+y=mQ, and ty|M. For D|Q with up+v=hD, write Q=DL and 4M=(hD−v)DL/u+1. The exact test is to factor M as wty with t+y=mDL. Derive the analogue of the preceding elimination when D also divides up+v, allowing swaps. As an initial stopping test take the same control and D=(35p+8)/13. Decide whether any Q multiple of D can work, using the proven bound on Q from duality.md and a sharper bound on the smaller label from fQ≤4N²/ν+1. Use congruences before enumerating lifts, and stop any necessity of reusing D on the first certified exclusion. Do not confuse D|Q with D|M (they are coprime). If it fails, focus on an implication from a missed factor to a different factor with no retention. The legal path remains conditional on finding an exit.

### 08:03 Pacific. A large failed factor in Q and the limits of choosing a ratio from p±1

**Unconditional stopping result.** At p=1093849681, D=(35p+8)/13=2944979911 cannot divide Q at any exit, even after allowing both orientations and every multiple. Together with the preceding denominator and label exclusions this ends the proposed necessity of reusing D in Q. An actual legal path is (55,15515607) → (47,15515599) with r=2 and slope 1. Its start is constructed from the hit, so this example alone gives no initial-condition theorem.

Here is the elimination. In the notation of duality.md, “Strict descent from a fixed start”, take f<p by swapping, Y=N²/H≥ν, Q=DL, up+v=hD with positive u,v,h. Put n=fL, w=YL, A=uf−v. Then

    4Y(nD−1)=(p+f)²,    Y≡−4N² mod D,
    w≤B(f)=floor((p+f)²/(4(fD−1))).

The real bound decreases up to p. Multiply the first equation by u² and use u(p+f)=hD+A. This gives a positive integer J and two identities

    J=(A²+4u²Y)/D=2uf(2uw−h)+h(2v−hD),
    (Jn−h²)(nD−1)=(An+h)².

In particular J≡h(2v−hD)−2uh mod 4u. If An=−h then fL(v−uf)=h and H/N=u/(v−uf), a fixed ratio. Otherwise Jn−h²≥max(1,n−h²)≥n/(h²+1), so

    (|A|+h/n)² ≥ (D−1/n)/(h²+1).

Thus for fixed u,v,h and growing p the nonexceptional labels have f≫√p. Up to f=p^(2/3) we have Y≤w=O(√p) and J=O(p^(1/3)). Each J allows O(1) integers f since A² lies in an interval of width O(√p) with |A|≫√p. Each f then fixes Y by the residue and L by the original equation. Beyond that split w=O(p^(1/3)). Use

    g=(2Dw−p−f)/2,     g²=Dw(Dw−p)−Y.

Indeed Dw=((p+f)²+4Y)/(4f)>p, so g is a positive integer. Since Dw(Dw−p)≥p and 1≤Y≤w, at most one square fits for large p. Check Y|w and the original equations. This bounds arithmetic candidates by O_{u,v,h}(p^(1/3)), independently of the number of proposed lifts L. The exceptional equation itself gives finitely many fixed pairs f,L.

**Two checks of the exclusion.** Here ν=13, B(3)=33857252<D. Checking the least residue of Y through f=7926863 eliminates all 1981716 labels, then B drops below 13. Independently J≡139 mod 140. The convex upper bound (uf−v)²+u²(p+f)²/(fD−1) for JD is below 139D at 3 and 18000 (convexity follows by division into a linear term and a positive reciprocal plus the square). Up to 200000 the remaining intervals JD−27650700≤A²<JD for 118 possible J give just five labels, all excluded. Beyond 200000 the square test for 13≤w≤508 gives 245 candidate labels after size and residue checks, none with 1≤Y≤w. The replay also checks a real hit at p=73.

**Variable ratios.** For positive a,b with ab|p²−1, any f|ap+b satisfying 4ab|p+f yields H=aN/b and Q=(4H+1)/f. In fact gcd(b,f)=1 and b(4H+1)≡ap+b mod f. Also N²/H=bN/a is integral. This includes unreduced ratios. At a hit a prime r|H divides N and M. The reverse step adding 4r to both labels gives a legal predecessor, as before. Existence of a hit is the missing part.

For d|(p−1)/16 and ab=8d the least positive f≡−p mod 32d on this branch is 16d−1. Its divisor test is f|p+2b² by multiplying by 2b. The first control above works with d=3,a=4,b=6. At p=81877965493280881 no such least label works for any d. Allowing lifts works there with d=1,a=8,b=1,f=440399,Q=1487341533359. Stop the least-label restriction.

**Conditional obstruction even with all lifts and ab|p²−1.** Assume Dickson's conjecture for a finite admissible system of linear forms. Then arbitrarily large primes p≡1238161 mod 1441440 with F=39, K=(p+167)/6552 prime, unrestricted miss at f=167 and D=(35p+8)/13 prime have no exit from any of these ratios. The same progression has an explicit original exit. This is a limitation of one proposed sufficient rule. No simultaneous prime example or universal conclusion is asserted.

Use all primes through 1800, all prime factors of a, nonzero b and 9a+b for the forms below, and ℓ=10016801. Let L be the product of their 32nd powers. Set p=P+Ln using the following residues at the full powers, 9 elsewhere.

    prime     2   3   5   7   11  13  17  19  41  43  71  73  101 157 167 197 20789   ℓ
    residue  81   4  16   8   34  15   4   5   3   2   2   6    4   2   2   2     2  −271

Take ap+b for the 1701 ordered positive pairs ab|36960 and add p,p−1,p+167. These include p+1 and 35p+8. Include also p+q and pq+1 for q=4d−1 with d|4620, for 1789 forms in total. Divide each by G=gcd(aP+b,L). The replay verifies each stripped form is a unit at every chosen prime and all prime factors of a were included. The 979 distinct forms after stripping are primitive with positive slopes. Every other prime exceeds 1800 and misses some input since each form has at most one root. This proves local admissibility. Only now assume simultaneous primality for arbitrarily large n. The progression fixes F by reciprocity. The contents for p,p−1,p+1,p+167,35p+8 are 1,18480,2,6552,13. Thus K≡60 mod 167 and no H=jK^i with j|1638², i=0,1,2 has 167|4H+1. This excludes f=167 even off the grid.

Write p−1=18480R, p+1=2R′. Neither large prime can divide N in either orientation. For R use “A positive remainder cannot stay fixed” with u=18480,q=1. For R′ use “Transfer from an affine prime” with u=v=1,h=2. It would force f=1, Q=1, f|2 or f≡1 mod 4. Thus ab|N and ab|p²−1=36960RR′ force ab|36960. For each of those pairs, every f|ap+b has form e or e times the stripped prime, e|G. The replay verifies 4abG|L and excludes both forms modulo 4ab for every e.

**Strengthening at 08:06.** On the same conditional inputs even allowing arbitrary ratios cannot give f+1|p−1 or Q+1|p−1. Indeed for either label q=4d−1, d|4620R. If R|d then R|N or R|M respectively, impossible by the same positive-remainder theorem. Otherwise d|4620. For all 48 labels on both sides the stripped prime z of the corresponding form gives N or M equal to gz with g=G/4. Every proposed H divides the square of that number, since H|N² implies H|M². The replay excludes q|4jz^i+1 for every j|g² and i=0,1,2. This upgrade required changing local residues and retesting the full system. It includes q=167 at d=42.

For a positive control valid even without Dickson, 52ℓ|p+271 and 271·1922043=52ℓ+1. Take H=13ℓ|N and (f,Q)=(271,1922043). From (323,1922095) stop if already solved or subtract 52 from both labels using 13. The new prime ℓ changes none of the contents since 0<|b−271a|<ℓ for every form. This control was imposed separately and does not supply an exit on the entire narrow class.

**Review and replay.** Two independent reviewers concurred on the obstruction and positive control. One flagged that the preliminary residue 2 at 13 made K composite. Changing it to 15 and adjusting the other residues to make D a stripped form passed the full replay. No dissent on the original scope. The additional 96 row tests were checked by local residue calculations and replayed with a full CRT representative. Run in this directory with assertions enabled.

    for t in affine_Q ratio_neighbors; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### Next live implication. Separate the part forced to come from outside p−1

**Unconditional reduction.** At any exit put C=gcd(N,p−1), B=N/C. Each prime of C is a square modulo p by reciprocity and p≡1 mod 8. By valuations write H=jw with j|C² and w|B², without assuming C,B coprime. Necessarily (w/p)=−1. If w=B then H/N=j/C in lowest terms has numerator times denominator dividing C, since at each prime the absolute difference of exponents is at most its exponent in C. Conversely if the reduced ratio product divides p−1, it divides C because it divides N, hence w=B is possible. Thus on failure of the p−1 ratio test, every successful orientation must have B composite. Indeed B=1 is impossible by the character and B prime forces w=B. This argument applies to actual inputs without Dickson. Factors of B can include extra powers of primes dividing C.

**Next lemma to test.** Can the nontrivial part w/B always be taken to be a single prime occurrence or its inverse in at least one orientation, after also allowing w=B? Equivalently, try j|C² and a prime r|B with

    r ≡ −pj/C mod f   or   r ≡ −C/(pj) mod f,

respectively for w=B/r or Br (use f<p so the inverses exist). These follow by multiplying 4H≡−1 by units, using 4CB≡p. For either sign the necessary character is (r/p)=−(B/p). For the larger orientation check f|4jw+1 directly if a unit is in doubt. This permits changing the final prime and keeping neither D nor K. First test the necessity on the existing complete solution lists, including both orientations via the swap. Stop at the first certified input missing all three choices and record the minimum number of prime occurrences needed in reduced w/B. If it fails, keep arbitrary signed products and seek a pointwise lower bound for actual divisor residues of B against the targets from C at the same f. Do not extend sample counts to infer a guarantee. A successful choice still has to be proved for every p. The fixed route to existing exits remains intact, and no universal theorem is ready for Lean.

**08:09 progress on that lemma.** For any hit let A=NH/gcd(N,H)², the product of the reduced ratio numerator and denominator. The minimum number of prime occurrences in the reduced w/B over allowed decompositions is exactly Ω(A/gcd(A,p−1)). Indeed at a prime with valuations n,h,c in N,H,C the total signed exponent h−n splits between [−c,c] and [−(n−c),n−c]. Clipping h−n to the first interval leaves the smallest possible absolute remainder, max(0,|h−n|−c). Sum over primes. This handles repeated factors shared by B and C. The eight existing complete controls all have minimum zero, though at 3049 one orientation costs five. Hence those controls cannot test the proposed one-occurrence implication. Direct decomposition agrees with the formula and verifies both residue signs. Replay with nice -n 10 python3 ratio_outside.py | cmp - ratio_outside.log.

**Next discriminating test.** On p=24R+1 with R prime above 6912 the positive-remainder bound excludes R from N, so cost zero requires ab|24. A targeted search through R<2000000 found no cost-zero miss. Do not extend it. Check the algebraic reason first: if every ratio ab|24 misses, the divisor classes of each ap+b and its complementary divisors must avoid −p modulo 4ab. Test whether their forced contents and products are compatible simultaneously, separating the residue classes of R. If incompatible, prove the resulting positive subcase. If compatible, check if the progression with p−1=18480R above admits cost one via one extra prime r in a ratio, explicitly accounting for arbitrary r rather than a fixed list. The conditional cost-zero obstruction does not imply a cost-one obstruction. This is still the exit selection step, with no change of starting path.

**First local test and handoff.** The 23691 prime pairs in that finite check each have a cost-zero witness. At period L=80640 there are still 64 admissible p residues surviving the forced-divisor test, least 1129. Indeed take e|gcd(ap+b,L). Test e directly and (ap+b)/e when 4abe|L. Either can force a hit. Use gcd(p,L)=gcd((p−1)/24,L/24)=1 for the prime pair, since R is known only modulo L/24. Replay with nice -n 10 python3 ratio24.py | cmp - ratio24.log. This is only a necessary local test. Next try to complete one of these 64 classes into an admissible system for p,R and the stripped ap+b, or prove no class survives by exhausting the additional prime constraints. Use a branching residue calculation with early cuts, no further prime sample. A successful admissible system would be a conditional obstruction, not a proved example. Then return to the one-occurrence test above.

### 08:52 Pacific. A fixed least nonsquare, and both orientations of the one-occurrence test

**Decision on the 64 classes.** Stop looking for a finite congruence contradiction from those 64 alone. The class 24889 modulo 80640 admits the construction below. There is a pointwise exit on the constructed subprogression. The simultaneous failures of the proposed cheaper rules are conditional on Dickson's conjecture for finite systems of linear forms. The proof of the local checks and the individual control below use no conjecture. No change to the initial state or allowed moves.

**Claim, conditional on Dickson.** For every fixed bound D there are arbitrarily large primes p=24R+1 with R prime and least nonsquare ν=37 with the following properties.

* There is a legal exit with f=4847 and H/N=98, costing two extra prime occurrences.
* No exit in either orientation costs zero. No exit costs one with its extra prime at most D.
* Even allowing the extra prime to be arbitrarily large, no exit of cost one has a swapped orientation whose reduced ratio numerator times denominator is at most D.

This does not rule out cost one with both products growing. The cost restriction is optional for the original initial-condition problem. In particular the first bullet is sufficient on these inputs.

**Ratio and swap identities.** Write H/N=a/b in lowest terms. Then N=sab, H=sa² for an integer s because H|N². We have

    f k=ap+b,    k=bQ−a>0,    4ab|p+f,
    H′/N′=M/N=k/b,    gcd(k,b)=1.

Conversely the divisor and congruence conditions yield the exit when gcd(p,b)=1, as in the earlier ratio test. Define c(n)=Ω(n/gcd(n,p−1)). The two costs are c(a)+c(b) and c(k)+c(b). For large R the positive-remainder theorem with u=24,q=1 excludes R from either N. Thus replace p−1 by 24 in both costs. For bounded a,b and p sufficiently large the character identities are

    (f/p)=−(a/p)(b/p),    (k/p)=−(a/p).

Indeed N≡f/4 mod p, (H/p)=−1 and fk≡b mod p. Neither orientation may be discarded.

**Local prescription.** At sufficiently high powers of 2 and 37 put p≡57, at all other selected prime powers put p≡4. This gives v₂(p−1)=3, v₃(p−1)=1, and no other selected prime divides p−1. Include all primes through 131. Then p≡24889 mod 80640 and ν=37 by reciprocity, since 57^18≡−1 mod 37. For each reduced pair in any fixed finite list include all primes of a,b and 4a+b. Write

    X=57a+b,   Y=4a+b,   P=XY,   G=X_{2,37}·Y/Y_{2,37},

where the subscript takes the full part supported on 2 and 37. Thus G is exactly the selected-prime part of ap+b under the initial prescription. If the stripped z=(ap+b)/G is prime, every f is e or ez for e|G. Equivalently f or k divides G. Their residues are determined by p mod 4abG.

**Uniform finite certificate over the possible extra primes.** For ab|24 or ab|24r, r prime, the local test just described always fails to produce an exit. This is a statement about local data for any given r. We never impose primality of infinitely many forms at once. For r=2,3,37 and the base case the replay checks the union of 83 reduced pairs. Otherwise let AB|24, gcd(A,B)=1 and use either a=Ar,b=B or a=A,b=Br. All primes of a,b are squares modulo p. If 37∤X the same holds for G. Thus f and k must both be nonsquares but one divides G, impossible. This leaves one residue of r modulo 37 for each orientation.

Here is why this reduces to a *bounded* calculation even as the proposed menu grows. For each surviving r we have p≡4 mod r. If f|G then f≡−4 mod r. If k|G then 4k≡−B on the left or k≡−A on the right. Choose positive g,h and constants d,e from the corresponding row.

    side    small factor       g         h          d      e
    Ar,B         f             f        4P/f        4      B²
    Ar,B         k             4k       P/k         B      4B
    A,Br         f             f        P/f         4      57A²
    A,Br         k             k        P/k         A      228A

Each row satisfies g≡−d and h≡−e mod r since gh≡de and r∤d. Write g=tr−d, h=ur−e, gh=Ur²+Vr+de. On the left (U,V)=(912A²,244AB) and on the right (B²,61AB). Consequently

    l=tu−U=(et+du+V)/r ≥ 1,
    r ≤ max(d,e)(U+2)+V

by t+u≤tu+1. Across 42 families the maximum bound is 2107112. The replay tests the 14089 ordinary prime cases remaining after the character cut. None has the required divisor. The initial check of the CRT representative incorrectly expected the residue from a different 2-adic prescription. Recomputing it gives 24889, directly in the recorded 64. The bound and exclusion were replayed independently with a second elimination.

**A real exit and the role of the swap.** The original prescription gives 392|p+4847 and 4847|98p+1 since 4847=37·131, 98·57+1=37·151 and 98·4+1=3·131. Thus

    H=98N,   Q=98+(98p+1)/4847.

Because 98|N the hit is exact. Start at (4855,Q+8), stop if already solved or use the legal prime 2 at slope 1. The cost of this orientation is two since gcd(98,p−1)=2. This is a formula from p alone on the indicated congruences. The fixed-seed theorem also applies. If z=(98p+1)/14541 is prime and large the swapped ratio is 3z, of cost one. Thus excluding bounded extra primes by itself genuinely leaves room for the swap.

More precisely, allow all f at a/b=98. With R>11 prime, gcd(98p+1,p−1)=3, so a cheap k must be 1,3,r or 3r. Since p≡249 mod 392, the required k≡−(98p+1)/p≡61 mod 392 allows exactly a prime factor r of z in classes 61 or 151 mod 392. Neither 3,37 nor 131 qualifies. This is an equivalence since the congruence recovers f=(98p+1)/k. The total residue z≡151 does not force a prime factor in either class.

**Unconditional stopping control.** At p=28730531314489, R=1197105471437 both prime, ν=37, the above exit works with Q=580893763007. But z=1423·1867·72883 has prime residues 247,299,363 modulo 392. The only k for the 98 rule is 580893762909. No choice of f there achieves cost one on swapping. This control uses the congruences for the exit and ν, not the entire simultaneous primality hypothesis. It says nothing against other ratios.

**Exclude every bounded companion, not only 98.** Increase D to at least 98. First list all reduced pairs ab≤D. Add all reduced pairs with ab|24r for r=1 or any prime up to D or dividing any original G. For the latter added pairs require the stripped prime as above. This finite enlargement already eliminates bounded prime choices and cost zero. For a bounded pair of cost at least two suppose k/b has cost one. If b∤24 then the one extra prime lies in b, hence is ≤D, already excluded. Otherwise k=dr with d|24 and a prime r. A prime of G cannot be this r by the enlargement.

Put m=4ab, T=−(ap+b)/p mod m. Among units modulo m at most eight classes x satisfy dx≡T for some d|24. Indeed gcd(T,ab)=1. For even ab only odd d are possible and they must be units. For odd ab, even T forces d=2,6 if T≡2 mod 4 or d=4,8,12,24 if T≡0 mod 4. Each gives at most one residue modulo ab and two unit lifts modulo 4. Odd T is simpler. Also φ(m)>16: the replay checks ab≤144, and φ(n)≥√(n/2) follows from the prime power formula. In fact the finite minimum for the expensive pairs is 36.

The residue Z=(ap+b)/G mod m is a unit by the local prescription. Choose a unit x such that both x and Z/x avoid those at most eight classes, possible since the union excludes at most 16. By Dirichlet choose a distinct fresh prime ℓ≡x mod m for each such bounded pair with b|24. Take all these primes above the original selected primes, coefficients, number of forms and all absolute nonzero pairwise determinants, including the p and p−1 forms. Prescribe vℓ(ap+b)=1 by a lift modulo ℓ². No other reduced form vanishes at this prime by the determinant condition. Require (ap+b)/(Gℓ) prime instead of (ap+b)/G. Now neither new prime can serve as r. For 98 one possible split of 151 mod 392 is 5·187. The fixed legal hit survives this change.

**Where the conjecture is used.** Include all primes up to the number of forms in the original local set. Give the original powers enough precision for every 4abG and for exact valuations with one digit to spare. Include p and (p−1)/24. On the resulting CRT progression every stripped linear form is a unit at every selected prime including the new ones. At every other prime its slope is a unit and there are fewer roots in total than residues. Merge duplicates. This proves admissibility. Dickson alone supplies simultaneous primes at arbitrarily large inputs. The finite obstruction and fixed exit formula do not require that conjecture.

**Review.** Three independent reviewers agreed on the quadratic bound and the fixed-37 obstruction. Two checked the strengthening and flagged two details now included: the list must contain primes through D as well as the content primes, and d cannot simply be cancelled modulo 4ab. No dissent on the resulting conditional scope. Replay locally in this directory.

    nice -n 10 python3 ratio37.py | cmp - ratio37.log

**Sharpness with a guaranteed cost-one exit on the same conditional family.** After the preceding finite choices take a prime f₀≡3 mod 4 larger than D, all coefficients and all selected primes. Choose a prime r₀≡−4 mod f₀ above all |af₀−b|, f₀+1 and all previous primes. Impose p≡4 at f₀ and p≡−f₀ at r₀. Take f₀ also above every 4a+b, so all previous forms remain units at both primes. The p−1 form remains a unit as well. Now f₀|p+r₀ and 4r₀|p+f₀. Thus H=N/r₀ works, at cost exactly one as r₀∤p−1. The swapped ratio k/r₀ is reduced and both products exceed D. No additional primality assumption beyond the same finite Dickson step is required. This proves a lower bound for selection among *existing* cost-one exits, not a vacuous failure. The extra prime can depend on D. The construction does not show that one input avoids all possible primes.

### Next live implication. Let both ratios grow, using the common N factor s

At cost at most one, one of the reduced numerator or denominator must divide 24 on the prime-pair branch. Thus put d|24 and use the earlier two divisor tests in both orientations without ordering them. For a nonsquare s modulo p and t=(p+f)/(4sd) integral, test

    H side: f | 4sd²+1,       a=d, b=t,
    Y side: f | p²+4sd²,      a=t, b=d.

Here s need not be squarefree. On both sides N=sab, H=sa², Y=sb². On the Y side multiply 4sa²+1 by the unit 4sd² modulo f. Conversely every reduced hit has (s/p)=−1 since H=sa². These rows include every cost-one hit on the branch. A hit with higher cost is still sufficient. With unreduced a,b the actual cost is computed after cancelling gcd(a,b).

**Stopping control.** For the same p=28730531314489 every d|24 and both sides miss at s=ν=37, even without any restriction on t. This rules out insisting on the least nonsquare in these tests. On increasing nonsquare s, the first hit costing at most one here occurs at s=86, Y side, d=1, t=83617230797 prime. The legal move is (33796079687,71167822578351) → (33796079679,71167822578343) with prime 2 and slope 1. The replay verifies a nonzero initial error and exact fractions. This is an example of selecting an exit, not a universal guarantee.

**Next proof question.** Seek a pointwise contradiction to simultaneous failure of the two rows as s varies. Initially keep d=1 and ask whether, for at least one nonsquare s, either 4s+1 or p²+4s has a divisor in the class −p mod 4s. This is the endpoint case already described in “Four exact tests”, so do not repeat its scans. The new constraint to exploit is the paired factorization for the Y row: when f f′=p²+4s, both f and f′ must lie in the target class together, while both H and Y numbers equal 1 and p² modulo 4s respectively. Track the actual divisors of the two numbers and the overlap gcd(4s+1,p²−1), using p²−1=24R(p+1) on the branch. In particular isolate the obstruction from primes dividing p+1 when 4s+1 shares no factor with 24R. First test whether s=86 needs any shared factor and whether the shared-factor restriction is necessary on the existing complete endpoint lists. Drop that restriction on the first failure. Keep all d|24 and both orientations for the full implication and allow higher costs when needed. There is no proof that some s must work. The fixed start still routes to existing exits, so the open part remains arithmetic existence. No final Lean theorem is ready.

    for t in ratio37 ratio37_rows; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

At s=86 the overlap is 15, with 3 from p−1 and 5 from p+1. Thus this example does not eliminate the proposed overlap condition. Next check the existing complete lists as specified.

### 09:09 Pacific. Shared factors of the two rows

**Outcome.** Requiring the overlap to contain 3 fails on the general p≡1 mod 24 problem. A shared factor is not necessary for an individual hit. Existence of *some* hit with a shared factor is unresolved. On the thinner branch

    p = 24R+1 = 10L−1,     p,R,L prime, R,L>43,

the entire overlap for either row with d|24 divides 15. This is a pointwise necessary condition, independent of conjectures. There is no assertion that every prime falls on that branch. The legal move rule is unchanged.

**Checks of scope.** For d=1 all eight saved complete controls had an exit with 3|4s+1. But at p=2161 exhaustive smaller-label enumeration followed by swapping gives 14 endpoint rows, counting orientations and both tests. The distinct s are 46,61,109,141,271,283,546,552. None has 3|4s+1. Nine have 5|4s+1, for example f=23,Q=95,H=s=546. Here R=90 is composite. At p=73 the individual Y exit (7,23) has s=10 with gcd(41,p²−1)=1. At p=3049 every H endpoint lacks overlap, yet the Y endpoint f=231,Q=71,s=164 has it. Stop all three stronger claims. The broader finite screens did not furnish an input with no overlapping exit across both tests, and are not evidence for a universal implication. Do not enlarge them.

The earlier p=28730531314489 example has a simpler cost-zero exit f=367, Q=78284826471, H=N since 367|p+1. Its s=86 result concerns the least eligible s in that test, not the minimum cost over s. A prime factor 3 mod 4 of p+1 always supplies this shortcut.

**Proof of the cutoff.** Put

    F=4sd²+1,    J=p²+4sd²,    N=sdt,    f=4sdt−p.

The H row has H=sd² and fQ=F. On Y we have H=st² and ff′=J with f′ the swapped label. In particular the full overlap is gcd(F,p²−1)=gcd(J,p²−1). For Y one may take f<p because the swap sends t to T=dQ−t=(pt+d)/f while keeping s,d. This uses both orientations exactly as in duality.md, “Strict descent from a fixed start”.

Suppose D|F and p=uD+ε with ε=1 or −1. Put F=kD, m=kt and j=m−du. Then

    jD=df+t+εd>0.

On H, f|kD implies f|k(t+εd). On Y use f|pt+d and the exact elimination

    j(pt+d)−udtf = (t+εd)(ut+εj).

An early simplification incorrectly removed the ut term. Its claimed f|k(t+1) on Y already fails at p=409, D=17, d=1, k=5, t=5, f=11. The repaired test recovers both f=11 and f=179. If ε=−1 the zero factors correspond to t=d or T=d (in the second case multiply by f to see T=d). These require a ratio-one hit, hence a divisor 3 mod 4 of p+1. For u=10 and D prime this is impossible: D≡5 mod 12, so all odd primes of 10D are 1 mod 4.

For Y, f<p implies kt<2d(uD+1)/(D−1), so j≤du+2d(u+1)/(D−1). For H and d=1 the inequality jD≤(k+1)(t+1)≤2(m+1) gives j≤2(u+2)/(D−2). For the other H cases let D be prime ≥47, d≤24, u≤24. If D∤f then f|k, so jD≤dm+d+1 and m≤(duD+d+1)/(D−d)<1200. If D|f then t≥D−d≥23 (excluding t=d as above) and f≤kD/3. Hence

    m ≤ du + (8/23)m + (m+d)/47 < 1200

where the last bound follows by first solving the linear inequality for m. The finite replay loops over these m, k|m, t=m/k, and divisors f of the appropriate positive absolute expression. It recovers D=(df+t+εd)/j and checks primality, the integrality of s, and the original row. No D≥47 works for either (u,ε)=(24,1) or (10,−1). The uniform threshold is sharp on the positive branch: D=43,p=1033,d=12,s=t=5,f=167,Q=3. For d=1 the positive exceptions (D,p,f) are (3,73,7),(3,73,15),(17,409,11),(17,409,179), and the negative list is empty. Thus on the two-prime branch only the odd part 15 of 240 can remain in the overlap.

**Scale of the corrected bound.** For d=1 and either sign, excluding the ratio-one degeneracy, the same argument applies to composite D. For D>2(u+1)+1 we have kt≤2u on Y, j≤u, and f≤(2u+1)(2u²+u), whence D=O(u³) and D=O(p^(3/4)). On H the earlier linear estimate suffices. A square-root bound from the discarded Y equation would be false. Take t=24n+5, u=5t−1, f=(t+1)(ut+1)/2, D=f+t+1, p=uD+1, s=(5D−1)/4. Then

    p+f=4st,     f(5t²+2)=4st²+1,     gcd(4s+1,p−1)=D.

These are integral Y examples with D of order p^(3/4). At n=11 the certified prime p=65597636161 has f=48807495, Q=361807, D=48807765. Infinitely many prime inputs from this sequence would follow from Schinzel H, not from the polynomial identities. The quartic p(n) is primitive and irreducible modulo 7, and has no fixed prime divisor by degree for primes greater than 4 and direct checks at 2,3.

### Conditional obstruction to selecting an overlapping label

**Why the cutoff matters.** On the two-prime branch an overlapping row has a label q divisible by 3 or 5. It is f or Q on H and f or f′ on Y. With q in the indicated position the following are exact tests for some positive factor x. Here s is recovered from the product and need not be supplied in advance.

    H at f=q:   (p+q)/4=sdx,    x≡−pd mod q
    Y at f=q:   (p+q)/4=sdx,    px≡−d mod q
    H at Q=q:   (pq+1)/4=sdx,   x≡−d mod q.

In the last row x=tQ−d and t=(x+d)/Q. Conversely this gives f=(4sd²+1)/Q, integral by multiplying the congruence by 4sd. In all three tests d is a unit modulo q. For Y use the swapped orientation if needed. At d=1 these three divisor tests agree with the complete lists.

**Conditional result.** For every preassigned finite bound B, Dickson implies arbitrarily large p on this two-prime branch with ν=37 and an explicit nonoverlapping exit, such that every *overlap-carrying* label q≤B in the three tests above must satisfy

    q=37^j v,   j odd ≥3,   37∤v,   3|v or 5|v,
    q≡−57 mod 512,   128|x,   q=f in one of the two N tests.

The label might instead exceed B. These are obstructions to restricted rules, not a counterexample to an exit or a proof that the remaining mixed cases work.

Use the prescription 57 at 2,37 and 4 elsewhere as in ratio37.py. Include the forms p,(p−1)/24,(p+1)/10 and the stripped forms for each p+q and pq+1 for the finite q list. The p+1 content is 10. Include all primes through 131 and the number of forms, those dividing q or the values 4+q,4q+1, and take sufficiently high powers to strip exactly and determine all residues below. This system is locally admissible by the same unit and root count proof. The f=4847, H=98N control persists. Here d=1 on Y and s=(p+4847)/392≡3 mod 15, so the overlap divides 15 and is 1. The known exit itself is outside the proposed overlap restriction.

Write X=q+57,Y₀=q+4 for N, or X=57q+1,Y₀=4q+1 for M. Let G be the 2,37-part of X times the part of Y₀ away from 2 and 37. Then 4sdx=Gz for the stripped prime z. In particular x or s divides G/(4d). All selected prime factors except 37 are squares modulo p. We have (s/p)=−1. Thus if 37∤q, one needs 37|X: otherwise G and z have only square factors by taking the character of 4sdx.

**Case 37∤q.** Then p≡4 mod q. With P=XY₀ choose g and constants D,E as follows, and put h=dP/g. In each case g≡−D, h≡−E mod q, DE=dP(0), since q is odd and coprime to d. Integrality follows from the small factor dividing G/(4d).

    test          small x: (g,D,E)      small s: (g,D,E)
    H on N        x,4d,57               4d²s,1,228d
    Y on N        4x,d,228              d²s,4,57d
    H on M        x,d,1                 4d²s,1,d

Apply the positive quadratic bound from ratio37 with q in place of r. No primality of q is needed. Since P has middle coefficient 61 and leading coefficient α=1 or 228, q≤max(D,E)(dα+2)+61d≤143736. Exactly 906 label-side cases survive the character cut before the d tests. All miss by the exhaustive divisors e or ez of 4sdx/(4d), e|G/(4d).

**Case 37|q.** Now 37∤G. Since s must be a nonsquare, z must lie in s. M is impossible since it is a square modulo p and all other factors are residues. For N the character of q forces odd j. Write u=37^j, q=uv, x=wh with w its full 2-part. Then h|q+4 and 4w·2^v₂(d)|q+57. Put y=(q+4)/h. The congruences at u and v give

    Ah+B=i u,     dy+C=l v,
    (A,B,C)=(w,57d,w) on H,   (57w,d,16w) on Y.

Indeed v|wh+4d on H and v|4wh+d on Y. With K=il−Ad>0 the exact identity

    (Ku−Bl)(Kv−Ci)=Ad(BC+4K)

has positive factors since v(Ku−Bl)=4Ad+CAh and u(Kv−Ci)=4Ad+Bdy. Thus u≤B(Ad+1)+Ad(BC+4), v≤V=C(Ad+1)+Ad(BC+4). For w≤64 enumerate the odd powers u up to the bound and whichever of h,y is at most √(uV+4). Their respective residues modulo u are −B/A and −4A/B. Each determines a finite list of v by the displayed divisibilities. None survives. Finally if u=37, use the small-x quadratic argument modulo v on P=(uv+57)(uv+4). It gives v≤228(du²+2)+61du. Checking the remaining 1595 (v,d) after the congruences at 2,3,5 excludes every w≥128 here. The surviving necessary conditions follow.

**Review and replay.** Independent checks confirmed the repaired elimination, the four small exceptions, the character cut and the mixed-factor bounds. The original divisibility claim was withdrawn after the failing 409 control. No assumption of a successful starting state is added.

    for t in overlap_pair overlap_labels; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

### 09:22 Pacific. What an initial rule can force from four primes

**Scope.** Keep the initial path and legal moves unchanged. Here f denotes the first label (called d at the start of these notes). Put S={2,3,5,37}. Work with primes p such that

    p≡9 mod 16,   p≡4 or 7 mod 9,   p≡4 mod 5,   c=p mod 37 nonsquare.

These local conditions follow from p=24R+1 with R prime >43 and ν=37. Indeed 5 is a square and p cannot be 1 mod 5. The converse is not required. An S-period formula means rational functions over ℚ giving the terminal labels f,Q for every sufficiently large integer of a progression with period supported on S. Require positive labels 3 mod 4 and H|N². A formula can be chosen separately for each residue class. A procedure using factors or an unbounded search need not have this form.

**Result.** Exactly eight of the eighteen c have automatic exits by S-period formulas. For each other c, even the union of all such formulas over all powers misses a positive proportion of primes subject to the displayed local conditions. This remains true with ν=37, R free of any prescribed finite list of small prime factors, and an explicit exit using extra primes. The assertion about missed primes does not include primality of R. For any *finite* collection of formulas the prime-pair version follows conditionally from Dickson. This is an obstruction to selecting an exit using only these congruences. It leaves the existence question open.

#### Positive rules and the control

Use either of the following tests, with positive coprime a,b or a,k respectively.

    F(f,a,b)      4ab|p+f,   f|ap+b.          H=aN/b,   Q=(4H+1)/f.
    Q(Q,a,k)      4ak|pQ+1,  Q|a+k.           H=aM/k,   f=(4H+1)/Q.

For F take the label f odd 3 mod 4 and coprime to b. For Q take Q odd 3 mod 4. Each produces integral positive labels by the congruences. In the second test H|M² implies H|N² by M=QN−H and gcd(Q,H)=1. In either case one can start at (f+4r,Q+4r) with r the least prime divisor of H and subtract 4r(1,1), stopping immediately if already solved. Indeed r divides N and M at both states. This uses a proved formula for these inputs. The predecessor by itself supplies no initialization for other inputs.

    c       6            8         14          18          22          31           32          35
    rule    Q(191,6,185) (103,23)  (23,103)    F(111,2,1)  F(111,5,1)  Q(31,1,185)  F(111,1,5)  F(111,1,2)

The two displayed pairs are (f,Q) with H=592=16·37 and 148|N. The next table gives sufficient additional assumptions for the other ten. In each row require p≡4 mod B. None fixes extra digits at S. The c=5 pair uses 37·49|N and H=37·7³.

    c     B                rule
     2    13·67·191        F(2479,382,13)
     5    49               (143,355)
    13    23               F(111,5,46)
    15    7·13·23·31       F(11063,372,7)
    17    11               F(407,2,3)
    19    17·31·61         F(1887,61,62)
    20    49·131           F(4847,98,1)
    23    23               F(111,230,1)
    24    19·23            F(3515,23,3)
    29    7·19             F(703,14,1)

**How the restricted search stopped.** For f=νh with ν=37 and 37∤h, take (a,b)=(wm,d) or (d,wm), d|24, w a power of two, m,h odd, gcd(wm,d)=1. Prescribe 57 at 2 and 4 at other odd primes except 37 to the powers needed by the test. With C=4w, d₂ the 2-part, δ=d or 16d respectively, the F tests are exactly

    C d₂ | νh+57,    (d/d₂)m | νh+4,    h | Cm+δ,    c≡−b/a mod ν.

Put i=(Cm+δ)/h, l=(νh+4)/m, z=il−Cν. Then zh=δl+4C>0, l≤ν(C+δ)+4, h≤δ(ν(C+δ)+4)+4C. Also C divides 57i+νδ and 57z+νδl. For C>A=max(114,2δν) we have h>C/(2ν), i>C/114 and l≤C(2ν+4). Thus z≤Z=2ν(δ(2ν+4)+4), l≤L=114(ν+floor(Z/A)+1) and C≤max(A,57Z+νδL). Enumerating to these bounds gives 30 parameter rows covering 12 residues. The restriction missed 2,5,6,13,15,19. Removing d|24 supplied five. For 5 one can use Q(503,96,407) with p≡57 mod128 and 4 mod11, or the simpler fixed pair above. No prime-tuples assumption enters these checks.

#### Why four types exhaust polynomial endpoint formulas

A rational function taking integer values on an unbounded sequence of integers is a polynomial. Divide over ℚ and use the fixed denominator of the quotient and a remainder tending to zero. This applies also to Y=N²/H and to the swapped label f′=4QY−2p−f. Indeed ff′=p²+4Y and swapping the first two denominators keeps Q and replaces H by M²/H. Choose the smaller first denominator on an unbounded subsequence. It is <p since pM is the third denominator and M>1. Hence after a possible swap f is constant or linear. These are polynomial identities and the chosen swap works throughout the progression.

* If f is constant, H divides N² in ℚ[p]. Thus H is constant, H/N is constant, or Y is constant.
* If f is linear and Q nonconstant then deg H≤2 forces Y positive constant. A linear f cannot divide p²+4Y. For Q constant, H is linear and divides M², so H/M is constant.

For a positive integer D let t(D) be the least t with D|t². The following periods 4m must divide the period of any such progression containing the prime in question. For F, reduction of H/N=a/b gives ab|N by H|N². Then f|ap+b, gcd(a,f)=1 and gcd(b,f)=1 since a common prime of b,f would divide all p on the progression and hence its S-supported period, impossible at our prime. Thus m=abf. For Q use H/M=a/k to get ak|M and Q|a+k, so m=ak. For constant H, m=t(H) and f|4H+1. For constant Y, t(Y)|N and f|p²+4Y. Each odd prime dividing f divides the period since otherwise p runs through the whole field. It is a unit on the input side, so subtracting adjacent values of p²+4Y shows the full prime power in f divides the period. Thus gcd(f,t(Y))=1 and m=t(Y)f.

Every such m contains 37. Indeed (H/p)=−1 since the squarefree part g of H divides N, p≡−f mod 4g and reciprocity gives (g/p)=(g/f)=(H/f)=−1. The same holds for Y. In F, N≡f/4 mod p implies (abf/p)=−1. In Q, M≡1/4 mod p gives (ak/p)=−1. The only nonsquare in S is 37.

#### Exclusion for the remaining ten, including arbitrarily large periods

Use uniform lifts of the specified local units with c fixed. This is counting residue classes, with no random assumption about outcomes of moves. For m=x₂ x₃ x₅ x₃₇ supported on S with xᵣ its full r-part and 37|m, any compatible residue mod 4m has conditional mass 1/D where

    D=max(1,x₂/4) · max(1,2 floor(x₃/9)) · max(1,x₅/5) · (x₃₇/37) ≥ m/3330.

**F, Q and constant H.** For each m use the following exhaustive upper count.

1. Assign each prime power of m to exactly one of a,b,f. When f≡3 mod4, solve p≡−f mod 4ab and ap≡−b mod f by CRT.
2. Assign them instead to a,k up to exchange. Each Q≡3 mod4 dividing a+k requires p≡−1/Q mod 4m. Q may have arbitrary prime factors.
3. For g|rad(m)/37 put H=m²/(37g). These are precisely the possibilities with t(H)=m and nonsquare H. Each divisor f≡3 mod4 of 4H+1 requires p≡−f mod 4m. There are at most τ(4H+1)/2 such divisors since the sum of the mod 4 character over divisors is nonnegative by multiplicativity.

Below 2^34 there are 2807 possible m. Take L=256·81·125·37. For resolved congruences with 4m|L take the actual union on all 7200 admissible residues mod L per c. For the others sum upper bounds. For large unresolved odd integers T, strip powers of all primes below 2^b and multiply the divisor count of the stripped part by 2^floor(log₂(z)/b) for the remaining z. Every remaining prime exceeds 2^b, so this is an upper bound. The first range uses b=14 on unresolved cases. For 2^34≤m<2^86 use the same bound with b=10 on the odd part of a+k and on 4H+1, counting even incompatible residues. This entire second range costs <0.040.

For m≥2^86 there are at most 320√m candidates per m. Indeed τ(T)≤16T^(1/4) by maximizing (e+1)^4/r^e separately for each prime r. Only 2,3,5,7,11,13 need positive exponents, respectively 5,3,2,1,1,1. Use ≤81 assignments in F, ≤8 unordered splits in Q with a+k≤2m, and ≤8 choices for H with 4H+1≤5m²/37. In 2^n≤m<2^(n+1) the three odd exponents determine the exponent at 2 uniquely. After subtracting 1 from the exponent at 37, the unit cubes above these exponent triples fit inside the positive simplex 1.5x+2y+5z<n+5, of volume (n+5)³/90. The resulting bounds by shell decrease by a factor at most 3/4. Total tail ≤4·3330·320·91³/(90·2^43)<0.005.

**Constant Y.** Write Y=2^u 37^j times its remaining odd part, j odd. The fixed f must use only 3,5 since it is odd and coprime to Y. Its exponent at 3 is odd since f≡3 mod4. If f is a power of 3 then 5 cannot divide Y since f would have to be 1 mod5. Reducing p²+4Y modulo 3 then forces u odd, inconsistent with 8|p+f. Thus f uses both primes, Y=2^u 37^j, and u is again odd by reduction mod3. Modulo 8 the exponent at 5 is odd, and mod5 we obtain u+j≡0 mod4. Hence

    f=15·9^i·25^l,   c≡−f mod37,   j=2r+1,   u=2s+1,   r+s odd.

Each root of p²≡−4Y mod f compatible with p mod3 and 5 lifts uniquely. There is at most one such root since the signs at both primes are prescribed. Sum over r,s to get the factor (4/3+5/111)·1369/1368 from the weights 37^(−r)·2^(−max(s−1,0)). Multiply by the sum over the indicated i,l of

    25^(−l) · (1 if i=0, otherwise 3/(2·9^i)).

Group each index modulo 36 and sum the geometric tails. Independent review corrected the i≥1 weight from 1/(2·9^i) since 3^(2i+1) has only 2·3^(2i−1) admissible lifts. An independent finite sum through i,l<24 now checks all 18 totals within 10^(−20).

**Transfer to actual primes.** The sum of the four upper bounds is <0.83 in each of the ten classes, with the largest bound <0.822 at c=17. These are upper bounds on coverage, not measured frequencies. To see why the infinite union is controlled, first restrict to p≤X. Orient with N<p. Then Q/H≤5 gives N′=NM/H≤5p², and in either orientation M≤2p³ using Q≤4p²+1 in the smaller orientation. Also Y≤p² is invariant. Thus all periods 4m used by a successful formula have m≤100X⁴ by ab|N, ak|M, t(H)|N and t(Y)≤p².

Up to m≤(log X)^8 use the Siegel–Walfisz estimate of growing-shifts.md §3 on each contributing progression intersected with the fixed input conditions. The compatible classes have precisely the relative weights above in the main term. There are only polynomially many in log X, so the summed error is negligible. For larger m count even composite inputs by O(X/m+1) per rule. In all four types the number of classes per m is Oε(m^ε) for any ε>0 by the divisor bound (for Y split m into t(Y) and f, then choose the squarefree kernel and the roots). There are O(log⁴ X) possible m. For the X/m term take ε=1/4 to obtain O(X/log² X), and for the +1 term take ε=1/8 to obtain O(√X log⁴ X). Both are negligible relative to X/log X. This step is essential since a finite-menu obstruction alone would not exclude all periods for one prime.

Impose p≡4 mod B from the positive table and mod every prime outside S up to any fixed cutoff ≥37. This is independent of the S coordinates, gives ν=37 by reciprocity, and excludes all these primes from R. Thus a positive lower relative proportion of primes in each such progression has an explicit exit but no S-period formula. For a finite menu one can instead choose a missed cylinder and apply Dickson to p,R. The fixed residues keep both forms units at all primes dividing the progression and there are at most two excluded residues at larger primes. Dickson alone does not transfer the infinite union estimate to prime pairs.

**Review decision and next lemma.** Two independent checks support the four types, the transfer to primes and the decision to stop lifting these four primes. The corrected 3-adic weight was the material disagreement. The missing implication is still an actual exit for each p. No claim that a polynomial seed has polynomial terminal labels is used. No complete theorem is ready for Lean.

Next allow one variable external prime ℓ instead of a menu of fixed extra digits. First test the following sufficient claim on the ten unresolved classes. For some f≡3 mod4, f<p, let N=(p+f)/4 and A be its full S-part. Does there always exist j|A² and a prime ℓ|N/A with 4jℓ≡−1 mod f, allowing also H=j or jℓ²? This uses a single distinct external prime in H and allows arbitrary powers in N. For higher valuations allow every power ℓ^i through 2vℓ(N) in the actual test. This differs from bounding the ratio or prescribing a particular shared prime. Check both orientations by also testing M²/H at each smaller hit. Stop the restriction at the first certified prime missing it in both orientations. If the existing controls all pass, do not enlarge the sample. Instead try to force the residue of one external factor by combining the congruence for the product N/A with the failed single-factor tests, or exhibit compatible product residues showing that this information alone is insufficient. Keep the distinction between a failed residue implication and an actual prime counterexample.

Replay from this directory with assertions enabled.

    for t in local37_exits local37_cover local37_mass; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

**09:24 stopping control for the same-row version.** The ten-class control p=28730531314489, c=20 already settles this without extending the sample. A preliminary bounded search at f=19 with R<2000000 was inconclusive. On the saved control, N=10501·12739·53693 at f=19. Among all 27 divisors of N² the only H≡14 mod19 is 12739²·53693. It uses two distinct primes outside S and the swap uses four. Thus even the actual full product and a successful row do not force a one-external-prime hit there. At f=111 the same p has H=2·5²·8450156269 and Q=15225506791, a one-prime exit. Replay with nice -n 10 python3 external_row.py | cmp - external_row.log.

**Next live question.** Can we force one such exit across different rows? In the small orientation f<p test both H and M²/H, with at most one distinct external prime in either. First derive the consequences of all such tests failing for the rows f dividing p²+4Y with Y fixed during a swap. Use ff′=p²+4Y and 4t(Y)|p+f to couple the two tests. Stop at a complete failed input or a counterexample to the claimed coupling. A mere relabeling or failure at a single f cannot disprove the cross-row assertion. A successful single-prime theorem would suffice for the original path on this branch, but its failure would only remove this restriction.

### 09:50 Pacific. Fixed-Y coupling fails, and a sharp sufficient exit at 111

**Scope and decision.** Continue on p=24R+1 prime, R prime >43, ν=37 and
c=p mod 37 in {2,5,13,15,17,19,20,23,24,29}. Keep S={2,3,5,37}. An outside prime means a distinct prime outside S. No moves are added. For a label q, take either W=N_q=(p+q)/4 or W=M_q=(pq+1)/4. A divisor H of W² with 4H≡−1 mod q supplies the other label (4H+1)/q, because M=QN−H and gcd(Q,H)=1. Thus

    H | N²  ⇔  H | M²  ⇒  (N, NM/H, pM) gives the three denominators.

At a computed hit any prime r|H divides both N,M. From (f+4r,Q+4r) either stop immediately or subtract 4r(1,1). The fixed-start construction in duality.md also applies after choosing the smaller orientation. This explains the relevance to initialization. Working backward from an assumed hit by itself supplies no existence proof.

**The stopping test.** At p=28730531314489, f=19, Q=1834402931127, H=8713413922853 and Y=N²/H=5920780856693. Write t(x) for the least positive integer with x|t(x)². Every first label at fixed Y divides D=p²+4Y and satisfies 4t(Y)|p+f. Of all 48 divisors of D only 19 and D/19 qualify, exactly the swap pair. At fixed Q the 2187 divisors of M² give only this pair. With either f fixed the 27 and 2187 divisors of N² give just the respective H. With H fixed, among 80 and 448 divisors of 4H+1 only the corresponding f qualifies. Thus even arbitrary alternation preserving any one of f,Q,H,Y at each change cannot escape this pair, with outside counts two and four. These are incidences among hits, not legal control moves. At f=111 the same p allows two Y, with counts (1,6) and (2,3).

Even allowing all labels, no H supported on S plus any one outside prime of this N₁₉M_Q works. To exhaust them orient f<p and write H=ga², Y=gb², N=gab, M=gak with g squarefree. Then H′=M²/H=gk², a+k=bQ and fk=pa+b. Since ab<p/(2g), k≤(p+1)ab/3<p²/g. Thus t(H)≤p² in both orientations. Enumerate smooth t through this bound and squarefree g|t with (g/p)=−1, putting H=t²/g. The sign follows from (H/f)=−1 by reciprocity since f≡−p at each prime of H, also mod 8 if H is even. One label is ≤√(4H+1)<4t, so must be the least residue of −p or −1/p mod 4t. Test divisibility of 4H+1 and reconstruct. This excludes each of 10501,12739,53693,11,79561,1375664383 as sole outside prime. The positive control 8450156269 yields (111,15225506791). This rules out a particular factor transfer, not an unrestricted exit.

**An actual first-label obstruction.** Order by the first available q on either side, testing the swap as well. At q=3,7,11,23, if a hit exists on a side there is a hit there costing at most one outside prime. Indeed D=1,2,15,12 respectively divides each W, and divisors of D² cover exactly the squares mod q. The nonsquare target requires a nonsquare prime of W, which one can multiply by a correcting square from D².

At 15 both W have the form 2B with gcd(B,2·3·5·37)=1 and W≡1 or 4 mod 15. The target 11 lies outside ⟨2⟩={1,2,4,8}. A prime of residue 11,13,14 works multiplied by 1,2,4 respectively. A repeated prime r≡7 works via 2r³. Otherwise if a hit exists the occurrences outside ⟨2⟩ all have residue 7 and their number is positive even. Two distinct ones give H=2rs². Thus two suffice.

This is sharp at p=231776025707209, R=9657334404467, c=24. Both sides miss at 3,7,11. M₁₅ misses and N₁₅=2·67·97·4457917097 has eight hits, each using at least two outside primes even after considering the swap. Two use three before swapping, so “exactly two for every hit” would be false. The unique 19 hit costs three and six. The first cost-one hit is (23,335), H=1926. The search used p=8·67·97(15n+2)−15 to test the two-prime case. No minimality in p is claimed. Independent checks support dropping the one-prime restriction from the main proof and retaining it only as a sufficient test. Existence of a one-prime exit somewhere else for every input remains undecided.

**Pointwise result at 111.** Write W=2·5^b B, b≥1, gcd(B,2·3·5·37)=1. Count prime occurrences of B that are primitive roots mod 37, with multiplicity. At f=111 ten force an exit. Nine can fail even when Q=111 also misses. The following are upper bounds for the count on a miss. A dash excludes a miss.

    b                               1   2   3   4   5   ≥6
    f=111                           9   4   3   2   1    —
    Q=111, some negative sign       6   5   4   3   2    —

Here sign refers to the unique representation (u,s) ↦ 2^u(−1)^s on C36 × C2 mod 111. The negative sign is s=1. Indeed 2 has order 36 and 5=2^23. Primitivity mod 37 is gcd(u,36)=1, unchanged by adding 18. The signed products H/W for H|W² allow −1,0,1 independently at each occurrence. On N let d be odd with c≡−2^(−d) mod 37, hence p≡−2^(−d) mod 111. The signed target −1/p is (d,0) and B has coordinates (33−23b−d,1). On M the target −1 is (0,1) and B is (33−23b,0). Without any negative sign M necessarily misses.

**Finite proof.** Start with (i+23j,0) for |i|≤1, |j|≤b. This covers all odd d at b=6 and every first coordinate at b≥7. List primitive occurrences in sorted order up to inversion, adjoining both translates ±x to the signed set at each step. Track possible actual totals separately, allowing either choice of representative. Compress all unlisted factors into their single forced product. This can only shrink signed support, since using that product requires choosing the same exponent on all its factors. On M if no negative sign has yet been listed, first reserve one arbitrary negative occurrence then compress the rest. Prune when every such completion reaches the target. No surviving prefix has length ten on N or seven on M, with the finer bounds in external_111.log. This tests residue lists, not a sample of primes. Direct residue enumeration independently checked the N bounds.

At c=17 and b=1, p=2036749065920372583754241565166535209 gives nine distinct primitive factors, 69 of 72 residues for H and no 83. M also misses. For p=4092730444248730701385486644569635316180809 ten give all 72 and the legal step (119,2084717744709505057199) → (111,2084717744709505057191) with r=2. The replay checks primality certificates, a separate divisor calculation and the exact fractions.

**Two transfers after a miss.** Suppose N₁₁₁=ur, u=2·5^b, r prime >111(111²+1)u², and f=111 misses. By “A stronger obstruction to keeping the exceptional factor” some exit denominator contains r exactly when

    t|u²,   111|(ur+t)²,   111+4t | (u²r/t + 2u)

for some positive t. Squarefreeness gives t≡2 mod 3 and c≡−4t mod 37. The last test is p≡111 mod f for f=111+4t, since gcd(f,ut)=1. Removing the automatic signed hits leaves (b,c,t)=(1,29,2),(2,29,2),(4,20,781250),(1,17,5),(5,15,7812500). The first two force p≡6 mod 7 and the third forces p≡1 mod 11, impossible here. Exactly two cases survive, each subject to the last congruence.

    (1,17,5)         f=131         example p=46640097529
    (5,15,7812500)   f=31250111    example p=428910497703363924889

Put Y=111t, H=((p+f)/4)²/Y, Q=(4H+1)/f. These positive formulas only need the congruences and u|N₁₁₁. Indeed N_f=N₁₁₁+t is a multiple of 111 and t|N_f². Mod f, 4N_f²+111t≡(p²−111²)/4≡0 and gcd(f,111t)=1. Both examples take the legal step with r_step=3. By contrast if M₁₁₁=u s with s prime, all factors have positive sign. Above the threshold in “Exact complement to the preceding large-prime result” no exit can retain s since u has no divisor 3 mod 4. For p=13613298169 both stripped primes are excluded from every denominator, yet (55,3) works. This is why retention alone cannot close the proof.

### 09:52 Pacific. Joint residues, a sharp block lemma, and a moving-label bound

**The same-shift test at 259.** Take p≡4 mod 7, c=23. In G=C6 × C36 use logs (v,u) base 3 mod 7 and 2 mod 37. W=N₂₅₉ has logs (0,13). The desired H has logs (5,16), so the signed target H/W is (5,3). Assume the prime occurrences generate G and at least 41 are primitive mod 37. For such occurrences call α=v/u mod 6 the slope and choose a most frequent α. Project all factors to δ=v−αu mod 6. Then f=259 misses **exactly if** α=1 or 5 and just one occurrence has nonzero δ. It must have δ=−α. The threshold 41 is sufficient, with no claim of optimality.

Indeed the projected total is −α and the projected target is 5−3α. If α is even, 5 is reached by a unit or a 2 and 3 up to signs, since the projected factors generate C6. For odd α the target is 2. A ±2 suffices, as do two units or one unit and a 3. Failure under generation thus means a single nonzero term, a unit. This proves necessity of the projection and uses at most two off-line occurrences on a success.

**Lifting.** Reserve these at most two and three primitive occurrences of slope α. The latter suffice for arbitrary u mod 6 along the line by their signed choices. This leaves at least 36 primitive occurrences. Partition 36 of them into three blocks of twelve. Every such block has a signed sum generating K={(0,6j)}. Three such steps cover K, completing the lift. Unused factors take exponent zero.

Here is the finite proof of the block assertion. Flip signs to make each u≡1 mod 6. For a chosen first term (v₀,u₀) use the automorphism u′=u/u₀ mod 36, v′=v−v₀u′ mod 6 preserving the generator pair (0,±6). Start with (0,1), sort the remaining terms among 36 possibilities with repetitions, and recursively adjoin both signed translates and the old support. Prune on reaching a generator. There are 444 surviving normalized lists at eleven and zero at twelve. Five copies of (0,1), one (0,13), five (1,1) show eleven can fail. A separate implementation using different representatives found 166 distinct supports at eleven and none at twelve. Earlier pigeonhole bounds of 103 and 56 were sufficient. The sharper block argument was independently reviewed. This uses the actual joint product, since full projections by themselves need not intersect at the target.

**Simultaneous obstruction.** Set A=8179^n with n≡13 mod 36, n≥49, p=4As−259. Require s prime, s≡5 mod 7 and 1 mod 37. The coordinates of 8179 and s are (1,1) and (5,0). The H residues for W=As cover both projections and generate G but have v−u only 0,5,4 against the required 1. They cover 108 of 216 residues. Moreover when s>259(259²+1)A² it cannot appear in any exit denominator. The large-prime test needs t|A², t≡−As mod 259, impossible since −As has difference 2 and t has difference 0.

The following stronger simultaneous example is **conditional on Dickson**. Prescribe p by the following table, in addition to p=4As−259.

    modulus    16  9  25  49  11  13  17  19  23  29  31  37  419
    residue     9  4   4   4   4   4   9   4   2   7   4  23  −43

For each fixed n these prescribe s by CRT. Take the eight forms

    s, p, (p−1)/24, (p+111)/40, (111p+1)/40, (259p+1)/4, (p+703)/56, (703p+1)/8.

Their slopes on the progression vanish at the prescribed primes and the constants are units. At 8179 the seven p-derived constants are units and s can avoid zero. Elsewhere at most eight residues are excluded at primes greater than eight. The forms are pairwise nonproportional. The replay uses n=49. For general n the p residues and the units at all prescribed primes are unchanged, except the particular nonzero value of s may vary. The 7 and 37 coordinates of s follow from n≡13 mod 36. Thus admissibility is unconditional. Dickson supplies arbitrarily large simultaneous prime values. Then ν=37 by reciprocity. On the two sides of 111 the squared divisor supports have 23 and 21 elements missing 83. On 259 they have 108 and 3 missing 194. On 703 they have 27 and 9 missing 527. This exhausts prime companions m≡3 mod 4 with m−1|36 for q=37m. The progression deliberately has the unrelated exit (43,39), H=419. No failure of the conjecture follows. Independent review confirmed the local conditions and the supports.

**A bound with neither label fixed.** Let d be any missed first label. At any exit suppose H=t²C/g with t|N_d and g|t, all positive. In particular one can write gcd(H,N_d²)=t²/g with g squarefree and take C=H/gcd(H,N_d²). If 4t>d then t|N_f and hence f=d+4ta with a≥1. Also dQ=1+4tb with b≥1. Substituting gives

    t(dC−4gab)=g(db+a),       4gab<dC,
    t ≤ g(db+a) ≤ (d+1)gab < d(d+1)C/4.

Thus a large shared part requires a growing additional factor C. At d=259 and t a positive power of 8179, C=37 permits only t=8179. For squarefree g=1 or 8179 neither 9900614069 nor 1210493 has a divisor f≡259 mod 4t. The replay also checks a positive identity control. This does not exclude other C or transfers with small t.

**Decision and next implication.** The independent checks support leaving fixed companion lists and single retained primes as sufficient tests. No dissent remains on the corrected bounds. Seek an actual exit by allowing the additional factor to vary. For a missed d put t|N_d, g|t squarefree, U=N_d/t, f=d+4ta. With 4t>d the exact remaining conditions are

    a≥1,   C | g(U+a)²,   4t²C ≡ −g mod f.

Indeed N_f=t(U+a) and gcd(f,g)=1, so these conditions are sufficient as well. For each a the residue of C is −4ga²/d² mod f when gcd(a,d)=1. First test whether choosing a=1 and allowing every t,g and both orientations suffices on the saved d=111 and 259 simultaneous misses. Check only inputs actually missing that d, and stop the restriction at a certified failure. Compare to the unrestricted exit there. If it fails, derive the divisor-pair constraints on C and g(U+a)²/C jointly for variable a before extending a search. Do not impose retention on all exits. The unresolved implication remains a guaranteed successful exit for each p. There is no full theorem to send to Lean yet.

Replay from this directory with assertions enabled.

    set -o pipefail
    for t in external_row external_fibers external_first external_111 external_111_transfer external_support external_259 external_kernel; do
        nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
    done

**09:54 stopping test and revised next lemma.** At p=13613298169 both first labels d=111,259 miss. For a=1 and 4t>d there are four t at 111 and three at 259. Every one fails even allowing all H divisible by t. This checks either possible first denominator by testing the condition on the orientation carrying t. The cutoff matters. At t=5,d=111 the formula works with f=131 and H=4051576875, and the unrestricted (55,3) works as before. At d=111 every large t contains the already excluded prime 340332457, so no a can repair the large-t rule there. Replay with nice -n 10 python3 external_move.py | cmp - external_move.log.

For variable a eliminate g entirely when allowing all H divisible by t. Write H=th, so Y=t(U+a)²/h. Since f=d+4ta and dQ=1+4tb,

    dh=a+bf,   hY=t(U+a)²,   4Y≡−p² mod f,   d(F−d)≡4Y mod 4t

where F is the swapped first label. The last relation follows from fF=p²+4Y and p≡−d mod 4t. For fixed t and b with d|1+4tb put Q=(1+4tb)/d. Then h=b+aQ and h|t(QU−b)² since gcd(h,Q)=1. Conversely **every** such divisor h>b congruent to b mod Q gives a=(h−b)/Q and an exit. This is an exact reindexing, not a growth estimate. Include a negative if f is positive and smaller than d when 4t≤d.

Next test whether the shared t>1 is itself impossible for d=259 on this same input, allowing arbitrary a and b. In particular decide t=5281,644447 and their product. Use Q and the smaller first label bounds from duality.md, preserving the possibility that only the larger label carries t. A shared factor t divides M and N on that orientation, so an exclusion from denominators suffices. Stop on the first actual shared exit or full exclusion. In either case keep the small-t and nonretaining exits separate. The gap is still pointwise existence, not construction of a path after finding a hit.

The first three positive b in each of the three progressions miss. This is only a smoke check. Resume with a finite elimination bound, not a longer prefix.

### 10:06 Pacific. All offsets fail on the saved 259 row

**Unconditional exclusion.** At p=13613298169 neither prime of N₂₅₉=5281·644447 divides **any of the three denominators** of a successful pair in this family. Thus t=5281,644447 and their product all fail for unrestricted offsets, including the larger orientation. This is a stopping result about transferring from that row. The exit (55,3) with H=41 is unchanged.

Orient f<p. With g=gcd(N,H) write A=H/g, C=N/g, D=g/A and B=M/g. These are positive integers by H|N² and M=QN−H. Then

    N=ACD,  H=A²D,  M=ABD,  N′=BCD,  A+B=CQ,  fB=pA+C.

If a prime r in question divides a denominator, it divides N or M, since N′H=NM and r≠p. For N=rj test every divisor H|N², p/4<N<p/2. In the remaining case r|B and C≡259A mod r. Enumerate AC≤p/2 by splitting at floor(√(p/2)), first A small and then C small with A larger than the cutoff. For each pair enumerate p/4<ACD<p/2 and test f=4ACD−p dividing 4A²D+1, then r|M. This includes all swapped possibilities. No bound from a short prefix is used.

    prime    H divisors at r|N     pairs in second case     triples    hits
    5281         160205375               29379788          183971789     0
    644447          654345                 240975           22510730     0

Independent checks used f(B/r)=(pA+C)/r and the two complementary divisor progressions mod 4AC, or the inequalities B≥A and B≥CQ₀−A with Q₀ the least positive residue of −1/p mod 4r when r|M. The two prime exclusions agree. Positive controls include p=1672609 where 37 is shared only after the swap, and p=73 where 2 occurs in N without dividing M at (7,3). The C++ replay uses signed 128-bit products and checks overflow on the saved inputs. An early test at 73 incorrectly expected 11 to require a swap. There is also a smaller hit at (15,3), so the control now explicitly exercises the B case for 11.

**A direct bound for composite transfers.** At any missed d let N_d=ut and suppose t divides both M and the larger N′. Since gcd(A,C)=1, gcd(M,N′)=BD. Split t=t₀t₁ with t₀|D and t₁|B, with no squarefreeness needed. Write D=t₀D₀, B=t₁j. Then

    C=dA−kt₁,   ACD₀<2ut₁,   f=d+4t₀(ACD₀−ut₁),   fj=4ut₀A−k.

Indeed fB=pA+C. If k=0 then A=1, C=d and f|N_d. Since f≡−p mod d, H₀=N_d/f gives 4H₀≡−1 mod d, impossible. If k>0 then k<2du, CD₀<2du/k and C≡−kt₁ mod d. If k<0 then |k|AD₀<2u and C=dA+|k|t₁. This bounds the candidate list for each split using only d and u, even when the prime factors of t grow. The branch t|N is separate. The reviewers agreed to drop any necessity of reusing a preselected failed row.

### 10:07 Pacific. A nonsquare prime and an immediately preceding miss

**Theorem.** Let p≡1 mod 24 be prime. Existence of an exit is equivalent to existence of a positive first label d≡3 mod 4 with **no success at any Q**, and a prime t with (t/p)=−1 dividing N_d, such that for f=d+4t some Q gives a hit with t|H. One may take t<p/2. This proves the offset a=1 is sufficient if the failed row can vary. The labels d and f need not be small. It does not say t has odd valuation in the final H.

**Interpretation.** The increase from d to f is an arithmetic relation, never a legal move. Once t,f,Q are found the legal start is (f+4t,Q+4t), stopping if already solved or subtracting 4t(1,1). The fixed-start result in duality.md still applies to the smaller orientation. The proof below assumes existence in its nontrivial direction. It must not be used to assert existence.

**Extremal step.** Let f be the least successful first label and use the largest Q there. The swap gives f<p and larger first label

    F=p²/f+(p+f)²/[f(fQ−1)].

Every pair has one label on each side of p by ff′=p²+4Y and the swap bound. A prime t dividing H to odd order with (t/p)=−1 exists since (H/p)=−1. In particular t|N, t<p/2 and t|H′ since H′=M²/H. If f>4t use d=f−4t. So assume f<4t. Then f+4≤p, since f=p−2 would give N=(p−1)/2 divisible by 12 and N/t<3, impossible as t≥5.

Every large label paired with a small label ≥f+4 is at most

    L=p²/(f+4)+(p+f+4)²/[(f+4)(3f+11)].

This uses Q≥3 and monotonicity of (1+p/s)²/(3−1/s). Also F is the least large label paired with f. Put G=p²/f−L. If G>4t then F−4t lies strictly above L and below F, so it misses. Here L>p. Otherwise

    4t≥G>(8/3)p²/[f(f+4)].

The strict lower bound uses p+f+4≤2p. We must have t²∤N. Otherwise N≥t² gives f<3√p and 4t<4(p+f)/f. But 3(p+f)(f+4)<2p² for f<3√p and p≥73, contradicting the bound.

**Reduced data.** Write N=tk, H=tv, u=Qk−v, M=tu, J=ku/v and x=p/f. Then v|k² since t∤k, Q>v, k<x+1, p=(fu−k)/v, and

    J=N′/t=k(x+k/(fv)),   F=4tJ−p.

The actual Q at a new label need not equal the old Q.

**Large x.** If x≥8, f≤7 is impossible since (8/3)x²>(f+4)(x+1) would give G>p+f≥4t. For f≥11,

    G/x² = [4−(1+(1+4/f)/x)²/(3+11/f)]/(1+4/f) > 5/2.

Consequently t>5x²/8 and J<(x+1)(x+(x+1)/11)<5x²/4<2t. For 2k<j≤J the increasing function j²/(j−k) is bounded by J/(1−1/x)<3t. Thus **every** hit at d_j=4tj−p retains t. If t∤H_j then H_j|j², but 4j²+1<3d_j since d_j=4t(j−k)+f.

Take the least power of two j>2k, so 2j≤8k<J. Both d_j and d₂ⱼ cannot hit. Indeed for m=j or 2j, H_m|t²m² and its negative character force H_m=t times a power of two. Since d_m>2tm, H_m>tm, hence 2tm|H_m. Both Q_m therefore equal −1/p mod 4tj and are <4j, using Q_m≤(4tm²+1)/d_m<2m. They must be the same odd q. But H₂ⱼ/t−H_j/t=qj cannot be a multiple of 2j. Take a missed one and the very next successful index after that miss, which exists at latest at J. Its immediate predecessor misses and the new hit retains t. This proves the assertion without requiring the new Q to be the original one.

**Small x, finite proof.** For x<8 one has k≤8, v|k², Q>v and Qk<9v+k/3. Require fQ=4tv+1 and p=4tk−f≡1 mod 24. These two integrality and residue tests are periodic in t mod 6Q. Retaining all odd classes, including possible multiples of 3, leaves twelve (k,v,Q) triples with J>k. For all twelve, j=J−1>k, h=Qj−u>0 and h∤j². We prove d_j=F−4t misses.

Set T=max(Q, floor(j²/(j−k))). For prime t≤T check directly. For t>T any hit must retain t, since otherwise H_j≤j² and 4j²+1<3d_j. Its second label Q′ obeys Q′≡Q mod 4t, so write Q′=Q+4tw with w≥0. Then

    H_j=t(h+w d_j),    h+w d_j | t j².

If w=0, t must equal h/gcd(h,j²)>1. If w>0 then h+w d_j>j² forces t|h+w d_j and hence t|Qh+w since Q d_j=4th+1. Also 4w(j−k)<j². The replay enumerates those prime divisors and the small candidates. Only (p,t,f,Q)=(73,11,15,3),(73,7,11,23),(97,7,15,15),(601,29,95,11) remain and the corresponding d_j=323,459,603,3691 all miss by exact divisor tests. This closes the finite case.

**Review decision.** An initial claim that Q′<4t followed from H_j≤t²j² was wrong. The w>0 calculation is necessary. An independent reviewer caught this, and two checks agree on the repair. In the second check put h+w d_j=tg with g|j² to obtain t=(Qh+w)/(Qg−4wh). Across 232 possible (g,w) pairs for the twelve patterns, none gives an admissible t>T. Omitting t divisible by 3 gives eleven patterns and the same conclusion. No dissent on the corrected equivalence. The proof gives no lower bound on the number of exits without assuming one.

### 10:19 Pacific. What a small missed row can guarantee

**Two different conclusions.** In the 10:07 equivalence one cannot add d<p. At p=73 the exhaustive list in external_predecessor.log has eight oriented hits. None gives 0<f−4t<p with the row f−4t missed for any prime t|H. But if the offset a may exceed one and t may be a square mod p, the following statement holds. Given any exit, there is a missed first label 0<d<p and an exit (f*,Q*) with f*=d+4ta, a>0, t prime dividing both N_d and H*. As before, this relates rows, without adding a move.

**Proof.** Start with a hit in the smaller orientation and a nonsquare prime t occurring to odd order in H. It persists in H′=M²/H at the larger orientation F>p. Set x=p/(4t)>1/2. If an odd j lies strictly between x and 2x, try d=4tj−p. If it misses, use F. If it hits, N_d=tj is odd, so its H is odd, M even and the swapped H′ even. In this case choose a power of two U strictly between p/4 and p/2. Then d′=4U−p misses since any possible H divides U² and has positive character. Use this d′ and prime 2 to transfer to the swap of the hit at d. In each transfer the two N values are multiples of the chosen prime, so a is integral.

Such an odd j exists if x<1 or x>3/2 (use 3 for 3/2<x<3 and interval length thereafter). Endpoints 1 and 3/2 are impossible. For 1<x<3/2 use j=2, so 2t<d=8t−p<p. Again a miss finishes. Otherwise N_d=2t forces H=t,2t or 4t by its character. The first gives 4t+1=dQ>6t, impossible. The second gives M=2t(Q−1) with H′ even, allowing the dyadic transfer. The last gives Q=(16t+1)/d<8 and Q≡7 mod 8, so Q=7, M=10t and H′=25t. Now use the prime 5 at this swap and the odd-j argument with x=p/20>3/2. This proves the assertion.

**Odd M gives an additional alternative.** For the smaller orientation N=ACD, M=ABD, N′=BCD, A+B=CQ. Odd M forces A,B,D odd and C even. Put z=B−A≥2, even. Then Q=(2A+z)/C<Az since 2A+z≤2Az with equality possible only at A=1,z=2, which gives Q≤2. Thus

    p−f=(4ADz−2)/Q>4D,    F−p=(4BDz+2)/Q>4D.

For any prime t|D the row d=f+4t<p has N_d odd. Either it gives an even-M hit or it misses and transfers to F with a=CzD/t−1>0. If no even-M exit exists, the second label Q+4t≡7 mod 8 also misses everywhere. Then (d,Q+4t) is on two missed rows and makes one legal decreasing move to (f,Q). Again this starts from a given hit.

**Stopping controls.** Even M is equivalent to Q≡7 mod 8, also to at least one of N,N′ odd or D even, by pairwise coprimality of A,B,C and A+B=CQ. At p=193 neither N can be odd at any exit. At p=241 no D can be even. At p=2521 the only even M is 9454, coprime to every odd M among the hits. This rules out a chain of hits preserving at least one prime of M at each change of parity. It says nothing against changing both labels freely. An f≡3 mod 4 dividing p+1 immediately gives Q=(p+1)/f+1≡7 mod 8 and H=N. Without such a divisor, trying f=2ab+1 from a primitive representation p+1=a²+b² gives N=(a+b)²/4, but all these rows miss at 73 and 2521. Stop both restrictions. The gap is existence of any exit. Even M is a sufficient branch whose necessity has not been established.

### 10:22 Pacific. The first split pair can be arbitrarily early

**Candidate computed from p.** Even M permits choosing both labels 7 mod 8, since H H′=M² and an even H forces f≡7 mod 8. Write f=8s−1, Q=8v−1, T=s+v, H=2L, L=8sv−T. For p=24R+1 the exact condition is L|2(3R+s)². Put X=N_f, W=N_Q and

    P=(p²+p(f+Q)+1)/4=4XW−H=2(72R²+pT).

A hit requires L|2(72R²+pT)². For each such divisor require T²−(L+T)/2 to be an integer square and reconstruct positive s,v of sum T and product (L+T)/8. At each unordered pair the stronger mixed test is H|lcm(X,W)². It allows different prime powers to use different orders. Actual success requires H|X² or H|W². There is no new graph move here.

**Restrictions on the harder branch.** If R>43 is prime and ν=37, then R∤M. In the smaller orientation D≥37 and AC<p/74, so A+C≤AC+1<R. R|D would imply D≥37R by (R/p)=1 and (D/p)=−1. Also R|B would imply R|pA+C, impossible. Thus R∤ABD, excluding R from H in either orientation. Now w=gcd(s,v) divides L and therefore 18R² at a hit. This proves w|18.

**Stopping controls.** At p=433 the pair (7,23) passes the P test but fails the mixed test, while (15,15) works. At p=1201 the unique first mixed pair (31,47) fails both orders. At p=8761 the same happens at (55,135) and neither label has any partner in either position. The further restrictions w|18, R∤H and covering every prime power supported on p²−1 in both orders still fail on the actual restricted prime branch. Take

    p=12241814104682046889=24·510075587695085287+1=10·1224181410468204689−1.

All three are prime, ν=37 and p≡13 mod 37. Among the 552 unordered pairs of positive labels 7 mod 8 of sum ≤374 the only mixed one is (135,239). Here w=1, H=8066=2·37·109, gcd(H,p²−1)=2, gcd(H,X²)=74, gcd(H,W²)=218. The two errors are 5254 and 3488. First genuine sum in this parity class is 574, with (119,455). The legal start (127,463) has error 10516 and reaches that pair by prime 2 and slope 1. Independent primality and direct sum checks agreed. This defeats choosing the first mixed pair in the indicated order, without excluding later hits.

**Theorem, varying ν.** For every integer K≥1 there are infinitely many primes p≡1 mod 24 with a mixed pair of sum below ν(p), a genuine exit, and **no** genuine pair of positive labels 3 mod 4 with both labels ≤Kν(p). Consequently no uniform constant times ν bounds the two coordinates of a sufficient start for the decreasing moves. The statement concerns the present family of exits. It does not obstruct a small single label with a large companion.

**Construction.** Write F=255, C₀=14+FK. Choose a prime a>C₀(F+4K)+K with a≡3 mod 7 and a≡1 at every odd prime ≤C₀ other than 7. Choose an arbitrarily large prime r with

    56r≡−1 mod F,    r≡1 mod a,    q=(56r+1)/F>C₀²a⁴,    r>F²+a.

Thus q≡7 mod 8 and q≡5 mod 7, and F+q<r. Let B=(Kr)². Prescribe p≡a² modulo every prime power ≤B supported on a prime other than a,r. At a set p≡1 mod a, and at r set p≡−F mod r. Finally choose a prime u>B with u≡−1 mod 7 and prescribe p≡−7 mod u. Each simultaneous progression is a unit class by the Chinese remainder theorem. Dirichlet's theorem supplies a,r,u and infinitely many p>u. In particular p≡1 mod 24. By quadratic reciprocity, every prime through B other than r is a square mod p, and using Jacobi symbols for F,

    (r/p)=(−F/r)=(r/F)=(−56/F)=(F/7)=−1.

Hence ν(p)=r. At (F,q) one has H=14r. Both N values are even, r divides only N_F and 7 divides only N_q. This is a mixed pair failing in both orders. At (7,(8u+1)/7) one has H=2u dividing N_7, a genuine exit with both labels 7 mod 8.

**Exclusion.** Suppose 0<f,Q≤Kr give a genuine exit, allowing both parities of each label 3 mod 4. Then H<B and (H/p)=−1, forcing r|H. Here the square prescriptions up to B matter, since just prescribing the primes below r would leave possible larger factors. As H|N_f² we have f≡F mod r and Q≡q mod r. By positivity and the mod 4 conditions,

    f=F+4rj,    Q=q+4rk,    0≤j,k≤K.
    C=14+Fk,    h=H/r=C+jQ,    Fh=Cf+j.

Modulo a the last expression is C(F+4j)+j, strictly between 0 and a. Modulo r it is CF+j, strictly between 0 and r. Thus h is coprime to ar and p≡a² mod h. Consequently

    h | (f+a²)²,    h | (j−Ca²)².

If j>0, then h≥q>C₀²a⁴≥(j−Ca²)²>0, impossible. If j=0, then h=C≡14 mod 15, never a power of two. Any odd prime ℓ|h must divide F+a². At ℓ≠7 this number is 256 mod ℓ, and at 7 it is 5 mod 7. Both are impossible. This completes the exclusion.

**Review.** Two independent reviewers agreed on the strengthened theorem including both exceptional moduli and the j=0 case. The initial idea of prescribing only primes <r was insufficient. The theorem uses varying ν and does not assume either (p−1)/24 or (p+1)/10 prime. No novelty claim. The construction proves a lower bound on any decreasing start because each coordinate only decreases. It is compatible with the larger fixed start in duality.md.

### 10:24 Pacific. Unbounded delay even with ν fixed at 37

**Stronger corollary using “Exact restriction on H” above.** Fix any K≥1. Choose F≡55 mod 296 with F>298K, and a prime r>F² satisfying 296r≡−1 mod F. Put q=(296r+1)/F. Thus F,q≡7 mod 8, F≡18 and q≡−2 mod 37, and K(F+q)<r. Prescribe for every prime power ≤4r²

* p≡2 on powers of 37,
* p≡1 on every other prime power except those at r,
* p≡−F mod r.

Again use a fresh prime u>4r² congruent to −1 mod 7 and prescribe p≡−7 mod u to ensure a later hit at (7,(8u+1)/7), H=2u. The Chinese remainder theorem and Dirichlet give infinitely many p. Then ν=37 since (2/37)=−1 and every smaller prime is a square mod p.

The pair (F,q) has H=74r. Both N values are even, only N_q is divisible by 37, and only N_F is divisible by r since F²<r. Thus the mixed test passes. Suppose some actual pair has both labels <r. If r∤H then 4H|(p−1)(p−2) by the prescribed powers. This is impossible by (*) since p≡1 mod 5. Otherwise r|N_f, so f≡F mod r, Q≡q mod r, and the size bound forces exactly the failed orientation (F,q). Hence the minimum possible maximum label at a genuine exit exceeds K times the sum at the first mixed pair, even with ν=37. In particular any legal decreasing start that reaches zero must exceed the same threshold in some coordinate. This statement uses p≡1 mod 5, so it does **not** apply to the restricted prime-pair branch p=24R+1 with R prime >43. The varying-ν proof above is independent of (*).

**Decision and next lemma.** Stop expanding the search radius by a constant times the first mixed sum. Preserve the fixed start of duality.md. The open implication is to select a genuine exit from p alone. A concrete next test is whether an obstruction of this type can eliminate *every small single label* when the companion is unrestricted. For these ν=37 progressions separate the deliberately inserted late hit at 7 by omitting its extra congruence. For any fixed cutoff b<min(F,r), write W=N_d or M_d for d≤b, split W=gz into its part supported on primes ≤4r² and the rest, and use the earlier section “What can a bound in the least nonsquare force?” Check exactly the cases H=h z^i, h|g², i=0,1,2, especially d divisible by 37. Stop on the first forced formula and verify its labels, or prove the remaining equations impossible before considering further constraints on z. Do not infer failure for composite z from this reduced list. The point is whether the long delay still allows a guaranteed single small row with a large companion. No gap in the universal existence argument has been closed by assuming such a row. No full theorem is ready for Lean.

**Local replay** from erdos-straus/research-2026-12-15, one process at a time, assertions on. The constructed progressions are proved symbolically. The logs check the finite controls only.

```sh
set -o pipefail
tmp=$(mktemp -d)
nice -n 10 c++ -std=c++17 -O3 -Wno-nullability-completeness -fsanitize=signed-integer-overflow -fno-sanitize-recover=all external_shared.cpp -o "$tmp/shared" || exit 1
nice -n 10 "$tmp/shared" | cmp - external_shared.log || exit 1
for t in external_predecessor external_parity external_mixed; do
    nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
done
```

**Review and first-power check.** Two independent reviewers agreed on the fixed-37 corollary using (*). For the next test choose the large prime r>4b+50 and prescribe sufficiently high local powers (increase beyond 4r² if needed, without changing the primes prescribed). In the small-label discussion above the symbol r there is now 37. The earlier reduction already excludes i=0,2 and i=1 away from multiples of 37. For d=37^j s only odd j need be considered. For L=37, the exact tuple list is empty. With a=min(x,y), B=max(x,y), the earlier bounds give a≤L/2 and m≤2L/(3a). Enumerate z|La+m, B=(La+m)/z, c=(z+L)/(4am), s=(a+B)/m, checking both orders and the prior coprimality conditions. The L=13 control recovers d=143. Replay with `nice -n 10 python3 external_37.py | cmp - external_37.log`.

**Resume at L=37³.** Avoid factoring a long list by using E=cm≤2L/(4a−1/a), z=4Ea−L>0, m|E, z|La+m. First verify this version against 13 and 37. Stop at one forced tuple with a checked exit. Otherwise seek an all-odd-powers exclusion in the conic equations before increasing L further. Even such an exclusion only addresses the unsplit cofactor tests. A composite z in W=gz can supply other exits (the z of this factorization is unrelated to the divisor index above).

### 10:30 Pacific. A forced split through 37³¹ and an all-power conic bound

**Result.** Resume on the progression of the fixed-37 corollary with the large exceptional prime r above 4b+50, F>b, b=37³¹. Omit the separate congruence for a hit at 7. Increase local powers as in “What can a bound in the least nonsquare force?” if needed, and take p>b². Then on **either** side of every d≤b, any exit must split the residual factor z of W=gz. More precisely its H|W² cannot equal h z^i with h|g² and i=0,1,2. This does not say z is prime. Here r, the large exceptional prime, divides neither earlier W because 0<F−d<r and 0<Fd−1<r. One can instead just use the original small-row progression with ν=37. None of these restrictions is a new legal move.

**First stop.** external_37_cubic.py reproduces the tuple at 13 and the absence at 37, then gives no tuple at 37³ by two complete enumerations. One loops through E=cm with L/(4a)<E≤2La/(4a²−1), m|E, a=min(x,y), recovering the larger coordinate from (La+m)/(4Ea−L). The other reuses mixed_levels.py. The rest of this proof avoids scanning higher L. The earlier sparsity count had a transcription error corrected above. The reconstructed label power is L=m(4cxy−1)/(x+y), including m.

**Exact implication for any odd j.** Write L=37^j and suppose

    4cxy=Ls+1,   x+y=sm,   2x+y=Ln,   gcd(x,y)=gcd(L,s)=1.
    U=mn,   J=cU,   T=4J−3,   Δ=T²−8.

Then gcd(m,n)=1, 37∤m and (c/37)=−1 from 8cx²≡−1 mod 37. In particular c≥2. Multiplication and elimination respectively give

    2x²−Txy+y²=−U,
    8cm²s²−(12J−1)Ls+4cn²L²+1=0.

We prove **J>4096 for every odd j**, using a finite computation over the bounded J only. Local tests with no size restriction on J could not suffice. For example with s=3 take x=1,y=2,m=1,n=4/L,c=(3L+1)/8 away from 37, and x=1,y=L−2,m=(L−1)/3,n=1,c=(3L+1)/(4(L−2)) at 37. These are integral in the respective local rings, since L≡5 mod 8.

1. The second equation has discriminant ΔL²−32cm². For each eligible triple with J≤4096 test whether this is square or zero modulo each odd prime q≤10081 satisfying 37^10080≡1 mod q. The test is periodic in j modulo 5040. Of 51623 triples, 22 remain in 23 odd exponent classes. The smallest remaining J is 132. Enlarging the exponent period by 11,13,17 or 19 alone did not eliminate these triples. Stop that approach.
2. Put u=max(x,y), v=min(x,y), with coefficient A of u² in the conic equal to 1 or 2. Let θ=(T+√Δ)/(2A). Then

       0<θ−u/v=U/[v²(Au/v−(T−√Δ)/2)]<1/(2v²),

   since Au/v≥T−2−U and T>3U+3. Thus u/v is a regular continued fraction convergent by Legendre's criterion. This dimensional restriction is needed in addition to the local tests.
3. Start P=T,Q=2A. Each digit k=floor((P+√Δ)/Q) sends P to kQ−P and then Q to (Δ−P²)/Q with the new P. After digit i (numbered from zero), the convergent column (u_i,v_i) has form value A u_i²−T u_i v_i+(2/A)v_i²=(−1)^{i+1} Q/2. This follows by substituting the continued fraction, or updating form coefficients (a,b,d) to (k²a+kb+d,2ka+b,a). Keep only even indices with Q=2U. In all cases the state including parity repeats from index 1, with no hit at index 0. If B_i is the product of the first i digit matrices [[k,1],[1,0]] and t the period, M=B_{1+t} B_1^{-1} advances every retained column one period by left multiplication. It has determinant 1.
4. For each retained index and exponent class, any real solution must satisfy A u_i+(3−A)v_i≡n·37^j after some number of period advances. Test the complete orbit modulo a prime dividing 37^5040−1 or modulo 37 itself. Each of 134 column and exponent cases fails at one prime. Counts by rejecting prime in test order are 37 (70), 3 (26), 5 (14), 7 (6), 11 (10), 13 (4), 17 (2), 19 (2). An independent integer form recurrence confirmed the same 130 columns before accounting for the double class. The known 13 tuple passes the discriminant and orbit controls. This proves the all-power bound.

**Size argument for J>4096.** Apply the positive rational reflections x↦Ty/2−x, y↦Tx−y only when strictly decreasing the changed coordinate. Positivity follows by Vieta. The steps alternate. The changed coordinate before each step exceeds the unchanged one by a factor >T/(2A) where A is its coefficient. Steps cannot continue forever since after h steps each positive coordinate is ≥1/d, d=2^ceil(h/2), whereas the successive retained coordinates decay by factors >T/4. At the terminal minimum x≤Ty/4 and y≤Tx/2. Thus 2x/y+y/x≤T/2+4/T by convexity and

    cxy≤J/(T/2−4/T)<0.501.

With X=dx,Y=dy and e₀=4cXY−d² we have Ue₀=(X+Y)(2X+Y)>0. If d=1 the bound on cxy is impossible. Otherwise 4≤e₀<1.004d² since e₀ is divisible by 4. Using (X+Y)(2X+Y)≤(XY+1)(2XY+1) gives

    J ≤ (d²+e₀)²/(8e₀)+(d²+e₀)/e₀.

For d≤16 this is at most 2048+64+64+33+1<4096. Hence d≥32 and h≥9.

Reverse the h steps. Let R_i be the new coordinate divided by the unchanged one at reverse step i=1,…,h. Then R_i>T/(2A_i), and for i≥2,

    R_i=T/A_i−1/R_{i−1} > [T/(2A_i)](2−8/T²).

The smaller original coordinate is ≥(R₁⋯R_{h−1})/d. Among those h−1 factors at least floor((h−1)/2) have A_i=1. As L≥2min(x,y) in the original tuple, this gives

    L>(T/4)^{h−1}(2−8/T²)^{h−2}>4096^8·1.99^7>37^19.

Thus j≥21. The earlier inequality L≤6s²+3 gives d_label=Ls>L^{3/2}/3>37³¹. This finishes the claim. The rational reflections are an arithmetic proof only. They are not control moves.

**Review decision.** Both reviewers agreed on the conic proof, the 22 survivors and the elimination. A second verification of the large-J inequalities confirmed the constants. No dissent. The scalar count concerns possible formulas, not samples of primes. No primality conjecture is used in the exclusion itself. Replay in erdos-straus/research-2026-12-15 with assertions enabled and the helper external_37_conic.py present.

```sh
set -o pipefail
for t in external_37 external_37_cubic external_37_cf; do
    nice -n 10 python3 "$t.py" | cmp - "$t.log" || exit 1
done
```

### 10:36 Pacific. Terminal coordinates and the residual factors

**Strengthening without scanning larger L.** The previous conclusion holds with b=37⁶¹. At a terminal minimum with h≤16 one has d=2^ceil(h/2)≤256. Put k=cXY. For each such d, enumerate

    d²/4 < k < 501d²/1000,   c|k with (c/37)=−1,   X|k/c,   Y=k/(cX).
    U=(X+Y)(2X+Y)/(4k−d²).

Keep positive integer U, J=cU>4096 and every coprime splitting U=mn with 37∤m. At d≤32 there are no such triples. At d=64,128,256 there are respectively 72,190,563 distinct triples per d. Each fails the periodic discriminant check for every odd j. Independent enumerations used different divisor routines. Hence h≥17. From the reverse bound L>4096^16·1.99^15>37^39. Thus j≥41 and Ls>37⁶¹. This bound still concerns the unsplit test only. In the earlier discriminant log 641 is the largest prime that eliminated a whole triple. Some primes above 641 also remove exponent classes. The replay label has been corrected. Stop increasing these numerical cutoffs. Replay with `nice -n 10 python3 external_37_center.py | cmp - external_37_center.log`.

**Testing actual splits.** The first two rows with the additional factor 37 on the two sides have

    N₃₅=333A,   M₅₅=518B,    495A−14B=13,   A≡18 mod 35,   B≡3 mod 55.

These identities hold on the progression above and already under p≡1 mod 27720, p≡2 mod 37. The following are exact descriptions of failure. Record the sorted prime residues with multiplicity in each cofactor, removing all 1s. In A only, reduce any positive number of 6s to one for odd counts and two for even counts.

    A misses precisely at (18), (2,9), (3,6), (12,19),
                          (2,3,3), (2,18,18), (3,12,18), (6,6,18).
    B misses precisely at (3), (2,29), (4,42), (6,28),
                          (2,2,42), (2,3,28), (42,42,42).

To verify, let d,g,u be respectively (35,333,18) or (55,518,3). Start the signed products at {h/g mod d : h|g²}. If a divisor of the cofactor is v mod d, the two blocks v and u/v can each contribute their forward or inverse residue or 1. Missing −1 therefore restricts **every** divisor to the lists

    E₃₅={1,2,3,6,9,12,18,19},    E₅₅={1,2,3,4,6,28,29,42}.

Branch on sorted occurrences, retaining all divisor products in E and rejecting signed support containing −1. Every nonidentity element in the lists has some power outside E except 6 mod 35, of order two. For that element the count reduction preserves both support and total. Retain exactly total u. This proves completeness. As a constructive sufficient test, four occurrences outside {1,6} in A or outside {1} in B force an exit. A divisor with residue outside E already suffices at its own row. These criteria do not force the occurrences to exist. At p=3128645521 both miss. The controls 26808621841, 68248580401 and 86008562641 give respectively just the second, just the first, and both. They test the displayed local conditions, not the full large progression. Replay with `nice -n 10 python3 external_37_pair.py | cmp - external_37_pair.log`.

**Consequence for a large remaining prime.** Suppose the unsplit progression holds through b and prescribe p≡1 to sufficiently high powers at primes other than 37 to cover the finite quantities below. For d≤b write W=gr, r prime and sufficiently large for the respective large-prime tests in “A stronger obstruction to keeping the exceptional factor” and “Exact complement to the preceding large-prime result”. Require p sufficiently large relative to all fixed coefficients. The row misses by the unsplit theorem. In either case **no denominator of any exit in this family can contain r**.

* For W=N_d the earlier test would give t|g², f=d+4t and Y=dt=N_f²/H at an exit. Then (Y/p)=−1 forces 37|Y. Since f divides p²+4Y it is coprime to 37, and p≡1 mod f. Thus f|4Y+1. This makes H_new=Y a hit at f, contradicting (*) since 4Y|(p−1)(p−2) and p≡1 mod 5. It suffices to prescribe through d+4g² and 4dg².
* For W=M_d the earlier test requires f|g, f≡−p mod 4d. If 37∤d then p≡1 mod d and H=M_d/f is an unsplit hit at second label d. If 37|d, g=(d+1)/4 divides N_d as p≡1 mod d+1. Then H=N_d/f is an unsplit hit at first label d. Both are impossible.

This is a pointwise implication when the specified large remaining prime is present. Simultaneous primality of all remaining cofactors is a separate conjectural step.

**Arbitrary multiplicities do not solve the split problem.** Fix any finite list of additional prime occurrences for each side of each d≤b. This construction is separate from the previous mixed pair. Write g=g(d,side) for the small part as before. Assign distinct fresh primes ℓ_i to these lists, in any order. Choose ℓ_i≡1 mod every 4d and every earlier ℓ, with

    ℓ_i > max over d and sides of {b²+1, d+4(g·∏_{k<i}ℓ_k)²}.

The primes can be chosen by Dirichlet. At ℓ_i² prescribe p≡−d+ℓ_i for its own N row, or dp≡−1+ℓ_i for its own M row. This gives exactly one occurrence. Other original linear forms are units there because the relevant differences d−d′ or products dd′−1 are nonzero and smaller in absolute value than ℓ_i. The assigned primes have character +1 modulo p. Indeed p is −d or −1/d mod ℓ_i, and (−d/ℓ_i)=1 by ℓ_i≡1 mod 4d. Repeated valuations can also be prescribed by replacing ℓ_i by ℓ_i^e in the growth product and assigned numerator and using modulus ℓ_i^{e+1}.

Put u=g times that row's assigned factors. Enlarge the p≡1 prescriptions, except at 37 and the assigned primes, to cover all f=d+4t, t|u² and all 4dg², retaining p≡2 at 37 to sufficient precision. For each p on this progression the cofactor W/u is integral. The prescribed occurrences, whatever their count, contribute only 1 in the signed divisor test. **Unconditionally**, every hit at these labels must split W/u itself. This follows because treating the whole W/u as one block gives exactly the already excluded unsplit support. This is an obstruction to using factor counts without their residues.

If R=W/u is prime and sufficiently large, it too cannot occur in any exit denominator. On M, strip all assigned factors from a proposed f|u, unchanged mod 4d, and apply the previous contradiction. On N, a transfer would give t|u², f=d+4t, Y=dt. Again 37|Y and 37∤f. No assigned ℓ_i divides f. If ℓ_i|t this follows from ℓ_i∤d. Otherwise remove all later prime powers from t modulo ℓ_i. The remainder t₀ has 0<d+4t₀<ℓ_i. Thus p≡1 mod f, which implies

    f | 4dt+1,     f=d+4t,     f | d²−1.

So t<d², excluding every assigned factor. Now t|g² and (*) applies as before. This excludes the large remaining prime. It does not exclude the assigned primes themselves from unrelated exits.

**Conditional simultaneous instance.** For an actual later hit choose a prime ℓ₀ larger than all the preceding fixed quantities and a first label a>b, a≡3 mod 4, with ℓ₀>ab and 4ℓ₀≡−1 mod a. Choose a first, then ℓ₀ by Dirichlet. Prescribe p≡−a mod ℓ₀, giving H=ℓ₀|N_a. None of the earlier numerators vanish there. For the remaining linear forms p and W/u use a period with enough extra powers at each fixed prime that their slopes vanish there and the stripped constants are units. At all larger unprescribed primes choose the cutoff above the number of linear forms. The forms are pairwise nonproportional. Thus the system is admissible. **Dickson's conjecture** would give arbitrarily large simultaneous primes and hence genuine inputs with a later exit, all earlier rows missed, and all the large remaining primes excluded from every exit denominator, even with the prescribed multiplicities. No simultaneous prime assertion is used in the pointwise implications.

**Review.** Independent reviewers agreed on both prime cases. The growth and residue checks for the extra occurrences were separately confirmed. The caveat on the size threshold matters. For each fixed choice of u impose p sufficiently large that R=W/u satisfies the exact thresholds above. For example the N threshold is R>d(d²+1)u², which can grow as the seventh power of d even before adding occurrences. The fixed-start and legal move definitions remain unchanged.

### 10:49 Pacific. Two prescribed nonsquares, a successful lift and a failed selection rule

**Stopping test.** On the branch p≡1 mod 24 with p≡1 at primes below 37 and p≡2 mod 37², take the first exceptional prime above 37 to be 41 with (41/p)=−1. For t=37,41 try the least positive a≡−p and b≡a⁻¹ mod 4t. At p=50402347886822999427361 these are (35,55) and (147,135). Both sides at **every** one of these labels miss, even allowing a completely free companion. At p=827438495231325978001 the pairs (35,55) and (35,75) also miss on both sides despite the shared row. The first input has a different legal start (72123,54095) using prime 13523 and slope one to (18031,3). This rules out using just these least labels. It does not assume misses at all earlier labels.

**Control correction.** A provisional filter used −1 on N where the required signed target is −p. The error surfaced at p=29126937481067240614801, d=147. Here p≡1 mod 7 but p≡43 mod 147. The residue 104 is reachable, 146 is not, and H=298551109180939216303217 works. It is retained as a positive control. The two final examples check both the corrected signed test and every divisor of W². An attempted update from a nonsquare prime t to any nonsquare prime dividing N_t if t≡3 mod 4, or N_{3t} otherwise, already cycles at 2521 through 11,211,683,89,17,643,113,11. Each row has only one such successor and both sides miss. This is only a planning observation.

**Exact finite formulas.** Keep p≡1 mod 24, p≡2 mod 37 and p≡17 mod 41. Then 37 and 41 are both nonsquares. Set

    H=L D v²,   L=37^i 41^j,    D squarefree,   4Dv | p−1.

Both labels must be −1 mod 4Dv, since Dv|N and fQ=4H+1. Write them in either order as 4Dva−1,4Dvb−1, a≤b. The exact conditions are

    T=4Dab−L>0,   vT=a+b,   f≡−p mod 37^ceil(i/2) 41^ceil(j/2).

Conversely these conditions imply H|N_f². The character of H forces i+j odd. If i,j≤3 the entire list consists of the five rows below. The condition in the middle column is additional to the baseline. An integer m there means p≡1 mod m.

    p mod 1369     m       f          Q       i  j     D   v
        631       529    6699255     16927    3  0     2  529
        668        96      25343      1535    3  0     3    8
        890        96        479     40607    3  0     6    4
        224         7      25787        55    3  0     7    1
        261         1     174971     17519    3  2     1    3

For any qualifying input the start (f+148,Q+148) is computed directly from these residue conditions. Stop if solved or use prime 37 and slope one. In particular the fifth row needs no condition modulo 41². At p=498577 the error goes from 522197428 to zero at (174971,17519), giving denominators (168387,479816,1088713984557432). This is a genuine constructive result on the indicated congruences, not a selection from assumed exits.

**Completeness.** Since T≤a+b≤ab+1, 3Dab≤L+1. For fixed D,a take L/(4Da)<b≤(L+a)/(4Da−1). For larger D, loop over ab≤(L+1)/(3D_min) and use D=floor(L/(4ab))+1, unique since (a+b)/(4ab)<1. A second enumeration of the eight cases i,j≤3 agrees. Through total exponent i+j≤5, allowing individual powers 4 and 5 too, the exact log contains 47 rows. The additional rows consist of 20 at (5,0) and 22 at (0,5). There is still just one mixed row. No row on this total-exponent list fits p≡2 mod 37³ and p≡17 mod 41³, nor the eight-miss input above. Here 0 mod 1 in the log means no constraint. The finite test does not address unbounded exponents.

    nice -n 10 python3 external_37_escape.py | cmp - external_37_escape.log
    nice -n 10 python3 external_37_two.py | cmp - external_37_two.log

### 10:50 Pacific. Removing the height cap in both orientations

**Theorem.** Let S consist of k fixed distinct primes, all sufficiently large in terms of k. There are infinitely many primes p≡1 mod 24 such that S is exactly the first k *prime* quadratic nonsquares of p, an exit exists, yet no exit in either orientation has

    H=L D v²,    L supported on S,    D squarefree,    4Dv | p−1.

All exponents in L and all factors in D,v are unrestricted. Equivalently, for every genuine H the condition 4∏_{ℓ outside S} ℓ^ceil(v_ℓ(H)/2) | p−1 fails. This forbids using just the first k prime nonsquares together with the indicated factors of p−1. It does not exclude any particular last move prime by itself. The minimum element of S grows here. The argument makes no such assertion about the fixed pair 37,41.

**Proof.** Choose p≡1 mod 24 and p≡1 at every prime up to max S outside S. At each r in S allow **all** nonsquare residue classes. Quadratic reciprocity gives the claimed order among prime nonsquares. Guarantee an exit independently by taking a fresh prime u>max S with u≡−1 mod 7 and requiring p≡−7 mod u. This gives (7,(8u+1)/7) with H=2u|N_7. These conditions define a fixed union of reduced classes of positive prime density by CRT and the prime number theorem in arithmetic progressions. Take S and u fixed first, then let the prime bound X tend to infinity.

Put L=∏r^e and w=∏r^ceil(e/2), including only positive exponents. Since r∤p−1, gcd(w,Dv)=1. Just as in the finite test the two labels are 4Dva−1,4Dvb−1 in either order and

    T=4Dab−L,   vT=a+b,   w | p+f,   Dvw | N_f.

Assume a≤b. No tuple has L=1 since 3Dab≤L+1. We first count possible oriented labels for fixed L independently of p. This uses the F1 counting argument in duality.md near line 1946, applied here to an auxiliary integer L which need not be prime. The identity

    T² (Da)(Dv)(av) = (Da(a+b))² ≤ [2(L+1)/3]²

implies at least one of T,Da,Dv,av is O(L^(2/5)). Each fixed value costs O_ε(L^ε) possible tuples by the divisor bound, including splitting the chosen product. Indeed the four respective tests are

    4Dab = T+L,
    T(4Dav−1) = 4Da²+L,
    (4Dva−1)(4Dvb−1) = 1+4DLv²,
    b(4Dav−1) = Lv+a.

They determine the remaining variables by divisors and substitution. All targets are polynomial in L. Thus the number of rows is O_ε(L^(2/5+ε)), allowing variable squarefree D and both orders.

**Small L.** For a fixed row the extra congruence p≡−f mod w keeps at most the fraction

    ∏_{e>0} 2/φ(r^ceil(e/2))

of the original prime classes, now counted at the refined modulus. This averages over all allowed nonsquare classes. It need not hold for a single preselected class. The sum of these fractions over all possible rows and L is at most

    C_ε [ ∏_{r∈S} (1 + (2r/(r−1)) ∑_{e≥1} r^((2/5+ε)e−ceil(e/2))) − 1 ].

For fixed 0<ε<1/10 this tends to zero as min S grows for fixed k. The inner sum is O_ε(r^(−1/5+2ε)) by separating even and odd exponents. For L≤X^(1/2), w≤L and the refined modulus is at most a fixed constant times X^(1/2). Brun–Titchmarsh, as used in duality.md, bounds the relative prime count by a constant times the same fraction uniformly for large X. Therefore the convergent sum bounds the tail uniformly. For any finite initial segment use the prime number theorem in fixed progressions, then let that segment grow. This gives the displayed upper bound on the limiting upper relative density for the small range.

**All larger L, including a large first label.** The swap in duality.md gives fF=p²+4Y with Y invariant and a smaller label below p. Thus Y<p²/4, and since F≥3, f<2p²/3 in either orientation. In particular N_f<X² for p≤X. Hence L≤H≤N_f²<X⁴. There are O_S((log X)^k) possibilities for L. For X^(1/2)<L≤X^(20/9), the trivial integer count per congruence is ≤X/√L+1. Multiplying by the row count gives

    X^(19/20+o(1)) + X^(8/9+o(1))

as an upper bound per L, in the usual O notation using the subpolynomial divisor bound. For L>X^(20/9), use instead

    Dv ≤ N_f/w < X²/√L < X^(8/9).

There are X^(8/9+o(1)) candidate pairs D,v. For each, factor 1+4LDv² to count the possible labels, again X^o(1) choices. Since w>X each such label supplies at most one p≤X. The combined larger ranges are o(X/log X). This step is needed because the small-orientation estimate H<p² alone would not address the swapped label.

For sufficiently large min S the limiting upper relative density of covered inputs is strictly below one. The other inputs still have the independently prescribed exit. This proves the theorem without assuming Dickson. The known later hit is for a counterexample to the restricted selection rule only. It is not the initial condition for general p.

**Decision and scope.** Two independent reviewers confirmed the row count, the need to average classes and the large-orientation repair. No dissent. The fixed-k argument even allows the number of selected primes in each fixed experiment to grow along a sequence with ∑_{r∈S}r^(−1/5+2ε) tending to zero. Each set and its progression must still be fixed before taking X to infinity. No conclusion about the original universal existence question follows from this density estimate.

### 10:52 Pacific. A stronger obstruction allowing either p−1 or p+1

In the preceding theorem the progression can ensure that **at every exit in either orientation** the odd number

    m = ∏_{ℓ odd outside S} ℓ^ceil(v_ℓ(H)/2)

divides neither p−1 nor p+1. This allows arbitrary powers of 2 without charging them to p−1. It still tests one sign at a time. A product splitting between the two signs needs a different argument.

Write H=L Dv², L now supported on S together with 2, m=Dv odd. If m divides p−1 take σ=−1, otherwise for m dividing p+1 take σ=+1. The labels are 2ma+σ,2mb+σ with 1≤a≤b. Then

    T=|Dab−L|,     2vT=a+b,      Dab=L−σT.

For σ=−1 both a,b are even so T≤ab/2 and Dab≤2L. For σ=+1 one has Dab<L. The same count follows since T²(Da)(Dv)(av)=(Da(a+b)/2)²≤4L². For fixed T factor L−σT>0, for fixed Da use T(2Dav+σ)=L+Da², for fixed Dv factor 4LDv²+1, and for av use b(2Dav+σ)=2Lv−σa. All targets are positive for a solution.

At exponent e of 2 the extra congruence p≡−f mod 2^(2+ceil(e/2)) costs at most min(1,2·2^−ceil(e/2)) since the only precondition at 2 is p≡1 mod 8. Thus rows containing some selected prime still cost a vanishing density, multiplying the old bound by a convergent geometric sum and an absolute factor. For L=2^e with no selected prime, m|p−1 is impossible by the negative character of H. For m|p+1 one has m=Dv≤Dab<L. Fix E large enough to make the density tail e>E small by the same geometric series, then choose min S>2^E. For e≤E every odd prime of m would have p≡1 and −1 simultaneously. Thus m=1, again impossible by character. The earlier large-L estimates apply with 2 included in w. Two independent reviewers confirmed the argument and the restriction to a single sign at a time.

### 10:54 Pacific. Continue here — split the signs independently

Next lemma to test, not claimed yet. Strengthen the last exclusion to m ∤ p²−1. First work at f<p. Under the contrary assumption f≡Q≡−p mod 4m. Put x=min(f,Q), n=|Q−f|/(4m). Then

    (x+2mn)² − 4D(Dn²+L)v² = 1.

For M≤m<2M try to bound the number of rows by (LM)^ε min(M,L M^(2/3)), up to a constant. The trivial bound factors 4LDv²+1. For n>0, 4m|x²−1 and nx≤Lv give Dn≤O(L√M), so count pairs then use geometric growth in each Pell equation (square coefficient impossible). For n=0 use Pell for D≤M^(2/3), otherwise x≪√L M^(2/3) and m|x²−1. Average over all nonzero square classes below R=max S outside S rather than prescribing p=1 there. The conditional cost should be ≪(mL)^ε/(m√L), allowing 2^ω(m) losses. The separate prescribed exit uses u>R with p≡−7 mod u so u cannot divide m for u>7. For pure powers of two the negative character forces an outside prime above R. Split the large mL tail at M=L^4 and use mw≤N_f for the smaller orientation. Stop if conditioning or the row count fails.

**Promising repair for the swapped orientation, check first.** Write N_f=mwa, C=w²/L, Y=N_f²/H=C D a². The swap identity fF=p²+4Y and f≡−p mod D imply D|p+F since D|p²−1. Thus D|F²−1, nonzero as F≥3. When mw>X, f≥3mw and F<2X²/(3mw). Near M≈w≈X this forces D and a small, hence Y small. In fact m|pF+1+4Y implies m|(1+4Y)²−F², nonzero by F≡3 mod 4. This should remove the boundary range. For m> X and mw>X use Q≥3m to get Dn≪√L and D≪√L from fQ=4Lm²/D+1, then the Pell count. Check the transition m just below X separately, where Q≥3m is unavailable. Do not assume the mixed divisibility transfers under swapping. No implication for arbitrary starts until a successful exit is forced for each p.

**Correction before resuming.** Discard Dn≪√L above, since the larger label can have size mw. Instead write Q=4mb−p. When Q≥m, abD≪L/w≤√L, count triples then use the displayed Pell equation with n=|wa−b|. For M≥X^(1−δ) and Q<m, first discard Q<X^(1−2δ) by counting Q and m|Q²−1, then D,v and f by divisors, with ≤1 input per label when mw>X. Otherwise mb=(Q+p)/4≪X^(2δ) Q, hence abD≪X^(2δ)√L. For M<X^(1−δ) use trivial row count when mw>X. Choose δ sufficiently small relative to the width of the boundary range. Verify all inequalities before promoting.

### 10:56 Pacific. Mixed signs fail even with arbitrary heights

**Theorem.** Fix k≥1 and a finite set B of extra primes containing 2. Choose k primes S with min S sufficiently large in terms of k and B, greater than max B. For infinitely many primes p≡1 mod 24, S is the set of the first k prime nonsquares, a family 2 exit exists, and **every** exit (f,Q), including every swapped orientation, satisfies

    m = ∏_{ℓ outside B∪S} ℓ^ceil(v_ℓ(H)/2)  ∤  p²−1.

Thus even choosing the sign separately at each outside prime power fails. It also follows that the uncovered part m/gcd(m,p²−1) for B={2} can be forced above any prescribed constant by first including all primes up to that constant in B. This does not say the missing factor occurs to odd order in H, or that its underlying prime fails to divide p²−1. The latter might occur to insufficient multiplicity. The theorem concerns a restriction on the entire endpoint H, not a restriction on a last move prime.

**Inputs.** Set R=max S. Choose a fixed prime u>R, u≡−1 mod 7. In the reduced classes modulo P=8u∏_{3≤ℓ≤R prime}ℓ, prescribe 1 mod 8, −7 mod u and allow every nonsquare class at S and every nonzero square class at all other odd primes ≤R. This includes 1 mod 3. By reciprocity and the prime number theorem in fixed progressions the family has the required nonsquares and positive relative prime density. At f=7, Q=(8u+1)/7≡7 mod 8 we have H=2u|N_f. This exit serves only to demonstrate the failure of the restriction. It does not supply a start for arbitrary p.

Suppose m|p²−1. Write

    H=L D v²,   L the full (B∪S)-part,   D squarefree,   m=Dv,
    w=∏_{ℓ|L} ℓ^ceil(v_ℓ(L)/2),   N_f=mwa,   C=w²/L,   Y=N_f²/H=C D a².

Here D is the outside squarefree part, not necessarily the canonical gcd parameter. The swap and character identities in duality.md under “Strict descent from a fixed start” give

    fF=p²+4Y<2p²,    F≡3 mod 4,    (H/p)=−1.

In particular for p≤X, mw≤N_f<X² and L<X⁴. Since fQ=1+4H and 4m|p²−1, we have f≡Q≡−p mod 4m. Also p≡−f mod 4mw. No factor u divides m since p²−1≡48 mod u.

**Rows for fixed L and dyadic U≤m<2U.** Independently of p the count of possible (D,v,f,Q) is

    ≪ε (LU)^ε min(U, L U^(2/3)).

The first bound follows by taking D|m and factoring fQ=1+4Lm²/D. For the second, let x=min(f,Q), n=|f−Q|/(4m). Then 4m|x²−1, x≥√(4m+1), and

    (x+2mn)² − 4D(Dn²+L)v² = 1.

For fixed D,n this gives O(log(2LU)) possibilities. A square coefficient gives none. In the nonsquare case the ratio of two distinct ordered positive norm-one units is again an integral norm-one unit greater than one, hence at least two. The larger real embedding is polynomially bounded by the product fQ up to an absolute factor. For n>0 we have nx≤Lv and Dn≤Lm/x≪L√U. Count pairs by divisors. For n=0 first take D≤U^(2/3) and apply the same unit bound. Otherwise x²=1+4Lm²/D gives x≪√L U^(2/3), and m|x²−1, D|m finish by divisors.

**Counting mw≤X.** For LU≤√X the refined modulus lcm(P,4mw)≤8P√X allows Brun–Titchmarsh, comparing with the prime number theorem at fixed P. The relative upper bound for one row is an absolute constant times the retained fraction of reduced classes, at most

    (2/w₂) ∏_{ℓ^j∥mw, ℓ odd} 2/φ(ℓ^j)  ≪ε (LU)^ε/(U√L),

where w₂ is the 2-part of w. At 2 this bound may exceed one. All constants in this fraction estimate are independent of S. After multiplication by the row count, the saving before epsilon losses is

    min(L^−1/2, L^1/2 U^−1/3) ≤ (LU)^−1/8

by weights 5/8 and 3/8. Retain exponent 1/10. Negative character forces a prime ≥min S in L or m, so LU≥min S/2. Summation costs ≪_{k,B}(min S)^−1/20 since ∑(LU)^−1/20 is bounded by the dyadic geometric series times the finite Euler product over B∪S. For LU>√X but mw≤X count integers per row by 1+X/(4mw)≪X/(U√L). The same summation gives O_{k,B}(X^(39/40)) inputs, negligible for fixed P. These counts require no height restriction on the first label.

**Counting mw>X.** Here f=4mwa−p≥3mwa, and each row gives at most one p. For mw≥X^(5/4), Fa<2X²/(3mw)≪X^(3/4). Count F,a by divisors. The swap gives

    D | p+F,   D | F²−1,   m | pF+1+4Y,   m | (1+4Y)²−F².

Indeed D|Y and p is a unit modulo m. The two divisor targets are nonzero since F≥3 and F≡3 mod 4. Thus for fixed L,F,a choose D, then Y=C D a² is determined, then choose m, v=m/D, and factor fQ. All targets have polynomial size in X. This gives X^(3/4+o(1)) possibilities per L.

For X<mw<X^(5/4), rows with m≤X^(3/4) or Q≤X^(3/4) cost the same by m|Q²−1 followed by divisors. Otherwise w<X^(1/2). Put Q=4mb−p. Then mb≪X^(1/4)Q, mwa≤f/3, and

    abD ≪ X^(1/4) fQD/(m²w) ≪ X^(1/4)L/w ≤ X^(3/4) times an absolute constant.

Count triples a,b,D by divisors. Now n=|wa−b| is fixed, so the unit bound finishes the count. This replaces the invalid earlier estimate on Dn. The number of supported L<X⁴ is a fixed power of log X at most. Thus mw>X contributes o(X/log X).

Take S sufficiently large and then X→∞ with P fixed. The union of all the bad rows has relative upper density less than one among the prescribed inputs. This proves the assertion.

**Decision.** Three independent checks supported the proof on their respective ranges, including an end-to-end check. No dissent. A separate check confirmed the shortened large-range count by Fa and the allowance for B. Stop using either neighbor or their product as the sole outside source. No move was relaxed. The missing implication is still pointwise existence, not the ability to reach an exit once one exists.

### 10:58 Pacific. The obstruction requires a genuinely new prime

**Strengthening.** On infinitely many inputs as above, every exit has a prime factor of H outside B∪S that **does not divide** p²−1. Arbitrarily high powers of the primes of p²−1 are allowed. In the preceding proof replace the bad condition by m₀=rad(m)|p²−1. No changes to the progression. The following gives all modifications.

For nonzero A, the count of m≤T supported on its primes is ≪ε(T|A|)^ε. Indeed it is at most T^ε∏_{ℓ|A}(1−ℓ^−ε)^−1 and the factors are ≤ℓ^ε for ℓ≥2^(1/ε).

Put z=m/m₀. Since D is squarefree and divides m, z|v. When z>U^(1/20) the largest square divisor h² of m is at least z. Sum 2U/h² for h>U^(1/40) to get O(U^(39/40)) choices of m, then use divisors. Otherwise put v₀=v/z and n=|Q−f|/(4m₀). Now

    (x+2m₀n)²−4D(Dn²+Lz²)v₀²=1.

For n>0 use x≥√(4m₀+1), nx≤Lvz and Dn≪L z^(3/2)√U. Counting pairs D,n, then units and summing over z≤U^(1/20) costs ≪ε (LU)^ε L U^(5/8). For n=0 retain the original Pell equation with D,v, and for D>U^(2/3) use the support bound with A=x²−1. Hence the combined row count is

    ≪ε (LU)^ε min(U,L U^(39/40)).

The congruence on p still uses all of 4mw. After division by U√L, take weights 2/3 and 1/3 on the two bounds to save at least (LU)^−1/120. Retain exponent 1/150 after losses. For LU≤√X sum as before using half the saving for the tail at min S/2. For LU>√X and mw≤X^(1+δ), count integers per row by O(X^(1+δ)/(U√L)). Summing with half the saving gives O_{B,k}(X^(1+δ−1/600)). Choose δ=1/1200. This also handles the transition above X without the triple count.

Finally for mw>X^(1+δ), count Fa≪X^(1−δ). The divisor step D|F²−1 is unchanged since D|m₀. Use the support bound on A=(1+4Y)²−F², which is nonzero and divisible by m₀, to recover m in X^o(1) choices. Thus this range costs X^(1−δ+o(1)) in total. The positive relative density conclusion follows. Two independent reviewers agreed on the radical argument with a separate middle count. The uniform integer bound above subsumes that count. No dissent.

**Pointwise consequence for the choice of factors.** At such inputs a prime outside B∪S with p²≢1 modulo that prime must divide both N and M at each exit. It may occur in the square part of H. Do not infer it has negative character or that any prescribed one can be retained. Stop extending the list of excluded powers unless it produces a positive exit mechanism.

### 11:03 Pacific. An explicit start for inputs beyond the radical obstruction

**Rule using p alone.** For each odd prime r|p+1 with 8r³<p set

    f₀=2r+1,   u=(f₀²+1)/2=2r²+2r+1,   Q₀=2u−f₀.

Test u|p+f₀. When this succeeds, start at (f₀+4r,Q₀+4r). Stop if solved, otherwise subtract 4r(1,1). No new move is needed. Indeed 4,r,u are pairwise coprime, each divides p+f₀, both labels are 3 mod 4 and

    f₀Q₀−1=(f₀−1)(f₀²+1)=4ru,    H₀=ru|N_f₀.

Thus r divides N,M at both states and the second state has zero error. The cutoff is automatic since p≥4ru−f₀>8r³. Each prime dividing u has p of order exactly four modulo that prime. Moreover H₀|p⁴−1. For r≡1 mod 4, u≡5 mod 8, and one prime 5 mod 8 occurs to odd order in u. Indeed all these primes are 1 mod 4. At a prime 5 mod 8 the order-four element p is a nonsquare, so reciprocity gives a negative prime factor to odd order in this particular H₀.

**Theorem.** The radical obstruction in the preceding section can be imposed simultaneously with success of this rule for infinitely many p. This proves a strict gain over the restricted set of endpoints. It does not compare to all other ways to solve those inputs.

Keep B,S,R fixed as above, taking min S large enough that the old upper bound is below 1/3. Replace the previous auxiliary prime and its prescribed exit. Take r∈[Z,2Z] prime, r≡1 mod 4 and r≡−1 at every odd prime ≤R. Define u as in the rule and impose p≡−f₀ mod 4ru in addition to the original small residue conditions. These classes are compatible since u≡1 at every odd prime ≤R and at r. Both r and the prime factors of u exceed R. The condition modulo 4 is automatic. For a competing bad row rad(m)|p²−1, gcd(m,u)=1. Thus when counting relative to this new family the extra congruences cost nothing except possibly a factor ≤r when r|m.

Take X→∞ at each fixed Z first. The integer-count tails above remain negligible. For the small classes average the relative upper bounds equally over these r, of which there are ≫_R Z/log Z by the prime number theorem in progressions. Per row the extra factor above the original estimate averages at most

    O_R(log Z · ω(m)) 1_{m≥Z} ≪_R U^(1/600) 1_{2U≥Z},

where ω counts distinct prime factors. Summing against the bound (LU)^−1/150 costs O_{R,k,B}(Z^−1/400) by the same geometric series. Consequently for sufficiently large Z there is a fixed r with relative upper density of competing rows below one. This argument averages the relative bounds, not the raw counts of p. Two independent reviews agree. The earlier transition bound with δ=1/1200 was also checked independently.

**Exact controls and stopping test.** At p=182366209, ν=19 and r=29 give u=1741. The start (175,3539) has error 34597 and reaches (59,3423) with H=50489. The verified denominators are 45591567, 140922074666856 and 28460049303886452568. No competing H uses just primes of (p²−1)·19. To check, enumerate t=∏ℓ^ceil(v_ℓ(H)/2)≤N_f<p² on this support and squarefree g|t with H=t²/g. The only nonsquare in the support is 19, forcing 19|g. At least one label is below 4t and must equal −p or −1/p reduced modulo 4t. Test both against 4H+1. Independent verification instead wrote the two residues as a,b, computed c=(ab−1)/(4t), and checked whether t/g−c≥0 was divisible by a or b. This exhausts both orientations since the smaller label cannot lift. Both counts gave 1668826 eligible t and no hits. The independent count included 64711118 pairs t,g. The positive control p=605809 gives the same legal rule and three competing hits, including (71,31).

**Do not assume the disjunction is exhaustive.** Even allowing any odd prime from p²+1 to be shared anywhere fails at p=26041. Here (p²+1)/2=339066841 is prime, exceeding every possible N_f by the swap bound. Of 18121 eligible t on the support of (p²−1)·13, none gives an exit. The separate full enumeration by H|N² at f<p and swapping gives 54 orientations, all outside both tests. An unrestricted example is (3,23) with H=17 and denominators 6511,57348888,3899275176. Already p=73 has no r for the rule although (7,3) works. Stop any requirement to use the fourth powers. No universal proof or final Lean check.

    nice -n 10 python3 order_four_exit.py | cmp - order_four_exit.log

### 11:13 Pacific. Removing the prescribed order and testing the next labels

**Test from the preceding rule.** Free H entirely but ask for a label q on either side with q−1|p+1 or q+1|p−1. At p=8697750889 the ten possible labels are exhausted in order_four_transfer.log. Both N and M tests fail for all ten. This is stronger than failure of the explicit order-four formula. The unrestricted legal starts (671,47) and (115,8812379) use 2 and 17 respectively, with slope 1, giving (663,39) and (47,8812311). The latter uses the fact that p≡4 mod 17. Thus at the order-four prime 17 the least inverse labels −p,−1/p modulo 68 are 47,55. An exit at 47 need not be supported on prescribed orders. Stop requiring that a label come from a divisor of p±1.

**A pointwise result at that pair.** Let p≡1 mod 24, p≡4 mod 17 and (p/47)=−1. There is always a three-term decomposition here. Some cases below give an exit for the original controller and the rest use F1. Keep the distinction.

Write N=N₄₇=102U. Divisors of 102² represent exactly the nonzero squares modulo 47 except 25,27. A family 2 miss requires H=Uj to miss 35=−1/4 mod 47 for every j|102². Since U is a nonsquare, this forces

    U≡39,10 mod 47,     p≡26,38 mod 47, respectively.

In fact all prime occurrences of U are 1 mod 47 apart from exactly one with the indicated residue. One nonsquare occurrence x exists and using it alone forces x≡39 or 10. For either x the sole unit v with every h x^i v^j missing 35, h|102², 0≤i,j≤2, is 1, by checking 46 residues. Conversely these two profiles miss. In particular p≡9 mod 16, p≢7 mod 9 and p≢2 mod 7. At p≡26 mod 47 and p≡4 mod 7 the pair (1431,103) now wins since H=2⁴·7²·47 and 16·7·47 divides p+1431. At p=15011497 the legal start (1619,291) has error 91697 and prime 47, slope 1 reaches this pair. The apparent reverse branch p≡38 mod 47, 2 mod 7 is already excluded by the N₄₇ miss. The further sufficient Q=479 in the case p≡26 mod 47, 1 mod 5, 4 mod 9 follows from 9·470|M₄₇₉, since 479=9+470. Use H=9M₄₇₉/470.

For either missing residue take j=17 or 578 respectively. Then j|N² and 47|N+j, giving the exact F1 denominators

    N,    p(N+j)/47,    p(N+N²/j)/47.

The third is integral since j is a unit at 47. This proves the decomposition claim throughout the stated class. It would be circular to infer that the original family 2 path also has a successful exit.

**Limits on converting F1.** In the special case U prime larger than 1080663480, apply the large-prime theorem of 03:46 at d=47,u=102. The possible j|102² with 47|N+j are 17,10404 when p≡26, and 578 when p≡38. The third condition there is exactly p≡47 modulo 47+4j since gcd(47+4j,4j·102)=1. The possible moduli are 115,41663,2359 respectively. If earlier N₃ and N₇ miss, the first is impossible since it forces p≡2 mod 5, and the last forces p≡5 mod 7. Indeed a factor 5 of N₃ gives a hit, and for p≡5 mod 7, N₇ has negative character at 7 while the forced factor 2 supplies all squares. Thus only 41663 remains for retention. This restriction is on reusing U in any denominator. The other factors are free.

**Nearby inverse labels can also fail.** At 47 the forced residue pair gives the same two next least labels 103,115 in opposite orders modulo 188. Both sides at all four labels 47,55,103,115 fail for each of p=92569,15977641. These controls need not miss at earlier labels. For the combined test with 3,7,11,23 added there is the following conditional obstruction. Put

    p≡169119117082321561 mod 244159266511480320.

For each of the sixteen linear forms W=N_q or M_q in this progression divide by the gcd of its constant and slope. The replay records this content and the remaining cofactor residue mod q, fixed along the progression. If the cofactor is prime, every possible divisor of W² misses −1/4 since all products of a divisor of the squared content and powers 0,1,2 of the cofactor miss. Each divided form is a unit at every prime of the period. Include p itself. The 17 forms are pairwise nonproportional, and outside the period there are fewer forms than residues since the period contains every prime through 17. A separate hit may be prescribed by p≡−19 mod 3187, giving (19,671) with H=3187. This new prime is coprime to the period and no form vanishes there. Thus Dickson's conjecture would give infinitely many such inputs. The compatibility check is unconditional, the simultaneous primality is not. Independent checks support the distinction and the two residue exceptions.

    nice -n 10 python3 order_four_transfer.py | cmp - order_four_transfer.log

### 11:22 Pacific. A smaller pointwise search by allowing both signs

**Why change the test.** At q=47 write n=(p+q)/4. For every F1 witness j|n² with q|n+j, try the next label q+4j with either N or M unrestricted. At 92569 the complete j list is 17,10404,51529,31535748. At 15977641 it is 578,27604510578. None of these labels works in either position. No uniform implication follows from this one successful F1 shift.

**New sufficient condition, open as an existence assertion.** Take a,j,k positive, ε,δ in {−1,1}, and require

    f=εa+4δj>0,     εa≡3 mod 4,      p+f=4ajk.                (I)

The signs describe an auxiliary identity. Both labels at a state are positive and the move rule is unchanged. With signs ++ this is exactly the F1 offset j at q=a with j|N_a instead of j|N_a². Opposite signs also allow labels not coming from a positive F1 offset. For each candidate the remaining exact test is

    H|(ajk)²,      aH≡εδ j mod f.                            (II)

Indeed gcd(f,ajk)=1 since p is prime and f<p as proved below. The last congruence is 4H≡−1 mod f multiplied by a unit. Put Q=(4H+1)/f. If any row passes, H>1 and the least prime r|H gives the legal one-step start (f+4r,Q+4r) as before. The argument does not know a winning row in advance. The gap is whether all rows could fail.

**Bound and independent enumeration.** Every candidate has f<2ajk, hence f<p and ajk<p/2. With −+ we have ak≥2 since otherwise p=1. With +− the claim follows from f<a. With ++, f/(4ajk)=1/(4jk)+1/(ak)<1/2 except a=3,j=k=1 forcing p=5. Thus one of a,j,k is below (p/2)^(1/3). For each possible small coordinate use the respective factorization

    (p+εa)/4 = j(ak−δ),    p+4δj = a(4jk−ε),
    kp+εδ = (ak−δ)(4jk−ε).

All factors on the right are positive. This gives O_η(p^(1/3+η)) candidate and divisor rows for any η>0 by the divisor bound. This is not a factoring time bound. The independent enumeration writes f=x+y with x=εa and y=4δj. Then |xy|=p+f, up to the factor k, more precisely k|xy|=p+f. Hence (|x|−1)(|y|−1)≤p+1. Try the smaller absolute value through 1+√(p+1), and recover the other by divisors of p plus the chosen signed term.

There is a third check. With V=aj|N_f and s=εδ, the discriminant f²−16sV is a square. Conversely if this is a square T², then (f+T)/2,(f−T)/2 have sum f and product 4sV. One is odd and the other is divisible by 4. Their signed decomposition gives exactly (I). The three enumerations agree on the specified small controls. Importantly the discriminant uses a divisor of N_f, not a prescribed value of Y.

**What signs buy.** For every row (aj/p)=(aj/f)=−εδ by quadratic reciprocity at primes of N_f and 4aj≡−εδ a² mod f. For the factor 2, even N_f implies f≡7 mod 8. Thus ++ forces a negative prime factor, but at p=241 the ++ row (35,1,2) has f=39, N=70 and fails all divisors. At 193 only −+ can win. At 297049 all 13 candidates of sign −+ fail. Both (εa,δj,k)=(19,23,170) and (115,−1,646) give f=111 and Q=63. At 2521 exactly one of the 29 candidate rows wins. It has (εa,δj,k)=(−1,6,106), f=23, Q=83 and H=477=3²·53. Treating a and j as indivisible blocks misses every row even allowing all divisors of k². Stop that shortcut.

**No automatic transformation of an arbitrary exit.** At p=97 the hit (39,7) with N=34 and its swap (243,7) with N′=85 both fail (I). The larger orientation is impossible in general by f<p. If N is prime then H=N by negative character. In (I) either a=1 with j=1 giving f=3 and 3∤4N+1, or a=1 with j=N forcing p=1, or a=N with j=1. In the latter case f=N±4 and f|4N+1 forces f|15 or f|17 respectively. Since N>p/4≥73/4 neither works. An actual example is p=937, f=67,Q=15,N=251. Two independent reviews verified the size bound and the failure of a transfer from individual hits. No alternative move set has been used.

    nice -n 10 python3 signed_split.py | cmp - signed_split.log

### 11:25 Pacific. Resume here — simultaneous square and divisor condition

Keep (I) and (II). Put V=aj and D the squarefree part of H. Test first the stronger sufficient condition D|k. Together with (II) this is equivalent to

    H=z² h,   z|V,   h|k²,   4z² h ≡−1 mod f.

For each prime put its exponent in z equal to the lesser of its exponent in V and half its exponent in H rounded down. The remainder fits in k² since H|(Vk)² and a lone odd exponent must be covered by k. Conversely all odd exponents must use k. The move rule is unchanged.

Fixed-k retention fails. At 193 the hit f=15 with V=4,k=13,H=26 fails the restriction. The complete restricted list in signed_split.log contains only f=7,k=25. At 2521 the unique winner among 29 splits has V=6,k=106,z=3,h=53. At 85369 no restricted hit has D prime. At 297049 no restricted hit has f prime. Keep composite labels, free k and the full factorization of V. The longer big.check screen was stopped without a complete count and supplies no evidence. Do not extend that census.

Next pointwise lemma to test. On simultaneous failure of these intersections for every candidate, exploit the two products kp−1 and kp+1. If A=ak−δ and B=4jk−ε then AB=kp+εδ and kf=εA+δB+2εδ. The factors must recover integral a,j in the right classes and f>0. Opposite signs give kf=|A−B|−2 and ++ gives kf=A+B+2. Can failure in both products force a successful divisor h,z at another k, or a strictly smaller failing configuration with a proved terminal case? Stop the D|k proposal on one certified p with every such intersection empty, comparing full (II) on that same p. If even full (II) is empty discard the signed restriction. No universal proof or final Lean verification yet.

### 11:34 Pacific. The squarefree restriction fails globally, and a cutoff in all three coordinates

**Decision on the 11:25 stopping test.** Drop D|k. At p=94441, all 2795 choices (row,z,h) across the 40 signed rows fail. Among the 3972 unrestricted (row,H) tests exactly one works,

    (εa,δj,k,f,H,Q,D)=(−1,30,788,119,63040,2119,985).

Here D=5·197 does not divide 788. The legal step using r=2 is (127,2127) to (119,2119), with errors 49332 and 0. There is also a simpler unrestricted path (71,75) to (27,31) with r=11. Independent enumerations used the square discriminant, the two signed factors, and the three ways of choosing the smallest coordinate. The positive control at 2521 retains the restricted hit. Reviewers agree D|k is sufficient and must be dropped as a necessary hypothesis. No dissent on that point.

**Finite check for full (I),(II).** For every prime p≡1 mod 24 below 10⁹ a signed row passes. The residue filters have short proofs. At p≡2 mod 5 take x=−1,j=1,k=(p+3)/4 and H=5. At p≡3 mod 5 take x=−1,j=2,k=(p+7)/8 and H=5. For p≡3,5,6 mod 7 use this latter row with H=4k,k,2k respectively. Here x=εa and δ=+1. The other 1587581 primes were checked in increasing order of min(a,j,k) with explicit integer assertions. In the loop n≤793, np±1<7.94·10¹¹, the products defining a row are bounded by the source factorizations, and 4H+1≤4N²+1<p²+1. Trial division by primes below 10⁶ suffices. No early time cutoff in the retained checker.

At p=908472889 there are 108 rows and 8 winning rows, only one with min(a,j,k)≤29, namely (−29,1955,4006) with H=7563113. The step (7859,3951) to (7791,3883) uses r=17 and reduces error 6733139 to zero. Thus 29 is the exact worst minimum in the stated range. Do not extend the range to infer a bound.

    nice -n 10 python3 signed_exit_audit.py | cmp - signed_exit_audit.log
    nice -n 10 env -u CPATH -u CPLUS_INCLUDE_PATH -u C_INCLUDE_PATH /usr/bin/clang++ -isysroot "$(xcrun --show-sdk-path)" -std=c++17 -O3 -Wall -Wextra signed_cutoff.cpp -o /tmp/esc-signedlimit-934fd
    nice -n 10 /tmp/esc-signedlimit-934fd | cmp - signed_cutoff.log

**Unconditional restriction on k.** For p in [X,2X], the number of primes admitting a signed hit with k≤K is at most

    X^(5/6+o(1)) K^(1/6),     1≤K≤X.

Write H=h times a divisor of (aj)² with h|k². Assign each prime occurrence in a,j a contribution 0,1 or 2 to the exponent in this divisor. This gives six group products. A largest one U is at least (X/(4k))^(1/6). The other five have product O((X/k)^(5/6)). Given their values, signs, group index and h, write f=C U+B and H=h' U^i. The exit requires

    f | C^i+4h'(−B)^i.

This integer is nonzero for i=0,2. For i=1 equality requires equal signs, hence ++. If U belongs to a then C is odd. If U belongs to j then C=4j/U and B=a, so a divides j, impossible since gcd(a,j)=1 and a≥3. The gcd follows from p prime and a,j<p. The determinant has size polynomial in X. Each divisor f gives at most one U. Counting the five remaining factors by their product and applying the divisor bound to that product, k² and the determinant gives O((X/k)^(5/6) X^o(1)) choices. Sum over k. In particular for any fixed δ>0 almost all primes in the progression have no signed hit with k≤p^(1−δ). This is an upper bound for a restricted count. It supplies no hit at larger k.

**Conditional obstruction for all three coordinates.** For every fixed integer B≥1, Dickson's conjecture implies infinitely many primes p≡1 mod 24 with an ordinary one-move exit but no signed hit with min(a,j,k)≤B. In particular a rule based on trying a fixed number of initial k on both products kp±1 cannot prove the signed assertion in this way.

Use local square values P₂=9/25 and P_ℓ=1/L at every odd prime ℓ, where L=4^m>B. These are units and agree with 1 mod 24 at 2 and 3. For each linear form T used below let C(T)=∏ℓ^v_ℓ(T(P_ℓ)). This is finite for T=p, kp±1 (1≤k≤B) and p+z (any integer z). Indeed k±L, 9k±25, 1+Lz and 9+25z do not vanish. The earlier L=4 choice would fail for 4p−1.

Write x=εa, y=4δj. Require each T(p)/C(T) prime for one finite list, built as follows.

1. Include p and all kp±1 for k≤B. Since (ak−δ)(4jk−ε)=kp+εδ, one of those two positive factors divides C(kp+εδ) when the cofactor is prime. Thus |x| or |y| is at most T₀=max(4B,1+max C(kp±1)). This bound also covers a≤B or j≤B directly.
2. Add p+z for 0<|z|≤T₀. If z is the small coordinate, the other divides p+z because |xy| divides p+x+y. Its absolute value divides C(p+z) or equals cR with c|C(p+z), R=(p+z)/C(p+z) prime.
3. In the fixed case add p+f for all resulting positive labels f≡3 mod 4. Include all prime factors of these f when prescribing local residues.

Choose a progression agreeing with P at every prime through the number of forms, every prime of their contents, every prime of the fixed labels and at 2,3. Take enough powers to fix every valuation and the class modulo 24. Thus the divided forms are units at each prime of the period. Elsewhere each form forbids at most one class, and there are fewer forms than classes. Proportional primitive forms coincide and can be removed. To force an ordinary exit, take g≡3 mod 4 larger than all absolute roots and positive offsets in this finite list. Choose a fresh prime r≡−1/4 mod g larger than the period primes and all |T(−g)|, using Dirichlet. Add p≡−g mod r. Every normalized form stays a unit at r. Now H=r divides N_g and Q=(4r+1)/g gives the legal predecessor (g+4r,Q+4r), stopping if already solved. Dickson is used only for simultaneous primality on the final progression.

For a fixed label f, (p/f)=1 by the prescribed local squares. For every odd prime ℓ dividing the content of N_f, reciprocity gives (ℓ/f)=(−f/ℓ)=1. A factor 2 requires f≡7 mod 8 and also has symbol +1. As (N_f/f)=1, the single remaining prime has symbol +1 too. This rules out 4H≡−1 mod f even for composite f. For a variable coordinate cR, k is fixed by 4ajk=p+f with p=C(p+z)R−z. The same determinant as above, with U=R, is fixed and nonzero since H=h'R^i with finitely many h'. Thus f growing with R is impossible for all sufficiently large p. This finishes the conditional claim. Independent reviews support the single progression construction, including the fresh prime and the nonzero determinant.

The numerical witnesses, the unconditional count, and the conditional obstruction have different quantifiers. No universal proof or final Lean verification follows.

### 11:45 Pacific. A positive exit rule when the local square pattern first breaks

**Scope.** This is a restricted class of inputs to the original controller. Take q prime, 5≤q≤43, L=lcm(24,1,…,q−1), D=qL (D now denotes a period). Require p≡9/25 at the 2-part of L and p≡1/4 at the odd part of L. Let c=p mod q be a nonsquare. These local conditions imply that q is the least prime nonsquare, but the converse does not hold. A useful feature is that they are the same local square choices as in the obstruction, now using L there equal to 4 away from 2. The letter L here is the least common multiple.

**Result.** For 131 of these 132 classes, including all through 41, a formula produces an ordinary exit for every prime in the class. The one remaining class has a three-fraction identity of family 1 throughout. The label 215 also produces an ordinary exit there outside the exact exceptions below. The result gives no existence assertion about all primes.

Each line of signed_escape.log specifies a construction and a test prime. For F(f,C,h) take N=(p+f)/4 and H=hN/C. For Y(f,C,h) take H=N²/h. For H(f,C,h) take H=h. Each uses C|N, h|C² and f|4H+1, and then Q=(4H+1)/f. For Q(Q,T,a) use M=(pQ+1)/4, T|M, a|T and Q|a+T/a. Take H=a²M/T, f=(4H+1)/Q. Here 4M≡1 mod Q, so 4H+1≡0 mod Q. Now H|M² implies H|N². All these congruences hold on the entire stated progression. In each case the least prime r|H gives the start (f+4r,Q+4r). Stop immediately if solved, otherwise subtract 4r(1,1). No choice of successful state is assumed in generating the rules.

**Why all four types matter.** For a fixed period D apply the polynomial classification of 09:22. For fixed f in F or Y it suffices to take f|D/4 odd and C=gcd(N,D/4), automatically coprime to f, and h|C². Necessarily q|f or q|C by the sign of H. The tests are f|ph+C or f|p²+4h. Omitting the second placement of q would lose the only rule up to swapping at q=29,c=2. There p≡2214893899969 mod 2329089562800 gives Y(143,348,1392). Thus 348|N and 143|p²+4·1392, so H=N²/1392 works. A separate enumeration without sign pruning confirmed uniqueness among these types for that period.

For Q take T|D/4 with q|T since q is the only nonsquare prime of the period. Q≡−1/p mod 4T and Q≤a+T/a≤T+1, so its least representative suffices. For fixed H take T=t(H)|D/4 where t(H) is the least integer whose square is divisible by H. Then T=qt and H=T²/(qg) with g|t, using the negative sign and q occurring just once in D. Since fQ=4H+1, at least one of f,Q is <4T, hence equals the least positive representative of −p or −1/p modulo 4T. Testing these two divisors is enough. The code permits additional g beyond the squarefree ones and checks every resulting formula directly.

**The residual progression.** At q=43,c=5 set

    w=9287809763412198769,     D=9419588158802421600,     p≡w mod D.

There is no single polynomial endpoint formula on this full progression in the sense of 09:22. Two independent checks agree on the scope. One checked 102900 direct (f,h) choices for the F/Y test without the q filter. The conclusion concerns this period. Longer periods and rules depending on factorization remain possible. The checks on the 131 surviving formulas included the exceptional already solved start at p=1489.

Put C=1722=2·3·7·41 and N=N₂₁₅=C U. Here U≡178 mod 215, N≡141 mod 215. There is exactly one j|C² with 215|N+j, namely j=2009=7²·41. Thus N²/j=1476U² and the following denominators always work by direct addition,

    N,     p(N+j)/215,     p(N+N²/j)/215.

This is an F1 identity. It cannot by itself complete the original control argument.

**Exact test for a family 2 exit at f=215.** Count prime occurrences of U with multiplicity and reduce them mod 215. There is NO exit at this f exactly in the following cases.

* For some G in { {1,6,36}, {1,44}, {1,214} }, all occurrences except one belong to G. The remaining residue lies in 178G and the total product is 178.
* All but two occurrences are 1. The two are one of (3,131), (22,184), (46,88), (57,154), (68,186), (72,104), (74,107), (93,136), (126,213).

To verify, let S be the 53 residues of divisors of C² and T={−1/(4h) mod 215 : h in S}. For every occurrence x multiply the current residue set, starting at {1}, by B(x)={1,x,x²}. Meeting T is equivalent to a hit. Grouping occurrences together can only shrink the set. Every divisor v of U therefore has residue in the 28-element list A for which B(v)B(178/v) avoids T, as recorded in signed_escape43.log. Nonidentity members of distinct G cannot coexist since their product is outside A. At least one occurrence is outside the union since 178 lies in none. For two outside occurrences x,y, checking B(x)B(y)B(178/(xy)) leaves exactly the nine pairs displayed and forces xy=178. There cannot be three outside occurrences, since all pair products would be 178 forcing equal residues, absent in that list. Each pair rules out every nonidentity element of the three groups. With just one outside occurrence, every nonidentity member of the chosen G has B(x)=G, and G times the outside block misses T in each of the listed cases. The case with only 1 inside is checked too. This proves both directions. For any other profile one may retain the contributing divisors to construct H, and hence the legal step.

**A real obstruction to reusing U.** If U is prime above 215(215²+1)·1722²=29470741909560, the 03:46 theorem excludes U from every denominator of every family 2 solution on this progression. Indeed the only possible t there is 2009 by squarefreeness of 215. As gcd(1722,215+4t)=1 and gcd(t,215)=1, the last divisibility requires p≡215 mod 8251=37·223. In fact p−215≡35 mod 37. The same exclusion holds for a prime R in U=RV above the corresponding threshold with u=1722V when all factors of V are ±1 mod 215 and 1 mod 37 and the row misses. Then t=t₀v with t₀|1722² and v|V². The residue −1 for v gives no t₀, and +1 requires t₀=2009. Now 37|215+4t but 37∤u, again impossible.

At p=w+56D=536784746656347808369, U=77930421988436093. Recursive Lucas checks certify both primes. The direct test at 215 misses, but (191,439) with r=47 and slope 2 reaches (3,63) with error 16638 dropping to zero. This exit uses H=47 and does not use U in any denominator.

**Stopping test for nearby labels.** For q′=3,7,11,15,23,31,47, both shifted numbers have forced divisors whose squared divisors represent every unit of Jacobi symbol +1 at q′, and only these. Thus a miss on either side is equivalent to all prime factors of that side having symbol +1. In particular a nonsquare p at 47 gives an ordinary exit immediately. At 15 the Jacobi kernel includes nonsquares. The exact forced factors and cardinalities are in signed_escape43.log.

One cannot assume any of those labels works. There are exactly 14 signed pairs (x,y) of (I) with |xy| dividing D, giving labels 3,7,11,15,23,47,55,71. Enumerate odd a dividing D, give x=±a its required sign and take |y|/4 dividing gcd((w+x)/4,D/4), checking x|w+y and positivity. This works because gcd(x,y)=1. Under Dickson's conjecture all 14 rows can fail simultaneously with both ordinary tests at every label through 47 and at 215. Take

    p=769757931648702917502113807261700730835569
      + 1153096223208053962587652086265591814304000 n.

Include p itself, N and M at 3,7,…,47 and 215, and N at 55 and 71. Divide each affine form by its content. The 29 primitive forms have positive slope, are pairwise nonproportional and are units at the primes of the period at n=0. Outside the period every prime exceeds 29. For each shifted form W with content g the primitive cofactor has fixed residue mod the label. If prime, all divisors of W² are covered by testing h|g² times its powers 0,1,2, and every test misses. In particular U is then prime. The same progression forces the ordinary exit (51,55) with H=701, since p≡−51 mod 701. This establishes only conditional simultaneous misses and an unconditional identity on that progression. There is no claim that every p on the progression has these misses.

    nice -n 10 python3 signed_escape.py | cmp - signed_escape.log
    nice -n 10 python3 signed_escape43.py | cmp - signed_escape43.log

### 11:53 Pacific. Breaking the residual class with 97 and two simultaneous exclusions

**A constructive extension.** Keep p≡w mod D from the 43 case. Requiring p≡1/4 mod 97 as well gives

    f=2231=23·97,   C=767550,   C|N_f,   H=722500 N_f/C=850 N_f/903.

This follows from 4·2231+1=8925 and the original congruences, including p≡5 mod 43. Directly 4C|p+2231 and 2231|850p+903. Both conditions are fixed modulo 97D. This is how 97 entered the test.

Free p mod 97. The constructive rules in signed_lift97.log cover 80 of its 96 unit classes. The list uses 47 F, 24 Y, 5 Q and 4 H rules, with the same meanings as above. For f=97t use t|D/32 and solve ph+C≡0 or p²+4h≡0 mod 97 after checking the condition at t. For f=t include the new factor 97 in C if p≡−f mod 97. For Q lifting T=97t and coprime a,b with ab=t, enumerate Q|(97a+b), Q≡−1/w mod 4t. The complementary divisor lies in the class −w(97a+b) mod 4t. For H try H=T²/g with g squarefree dividing T, testing both orientations of the smaller label through √(4H+1). Every stored rule is checked by divisibility on the full period and independent fraction tests. The residual list for these rules is

    2,4,7,9,10,13,25,29,31,41,43,48,50,66,70,81.

Also p must be a square mod 47 on failure. These are necessary restrictions on misses within the stated progression. They do not give a probability for general primes.

**Pointwise growth argument at the same label.** Put V=N₂₂₃₁/767550. Then

    18275 V=41U+12.

The 16 residual values determine V mod 2231 separately. Put B(x)={1,x,x²}, T={−1/(4h) : h|767550²} modulo 2231. If this row misses and v=V mod 2231 then every divisor residue lies in

    X={x : B(x)B(v/x) avoids T}.

Let J consist of x whose entire cyclic group lies in X. The 16 finite tables in signed_profile97.log have |J|≤4, each member satisfying x⁶=1. Also 47 never lies in X. Thus 47|V is an immediate exit, excluding p≡25 mod 47 on simultaneous failure.

Suppose m>0 prime occurrences of V lie outside J. Reserve one such occurrence x and expose the other m−1, each time adjoining to the existing divisor set its translate by that factor. Each step increases the size. Otherwise the set, which contains 1, would contain all powers of the new factor, a contradiction. The resulting m or more residues y belong to X and also satisfy

    B(x)B(y)B(v/(xy)) avoids T.

Indeed x and the selected divisor giving y use disjoint occurrences. Counting y for each possible reserved x gives the last column of the table, at most 189, and at most 8 in classes 9 and 66. This is a sufficient exit test using multiple factors at one shift. The estimate is an upper bound and need not be sharp. A full recursion to classify every multiset was stopped in class 10. No conclusion depends on completing it.

**Why concentration alone is insufficient.** Take p≡4 mod 97 as well. For p on the progression

    8841431494105080655615678411120843430963569
      + 111850333651181234371002252367762405987488000 n

the earlier 29 forms together with the divided N and M at 2231 are admissible. The 31 prime conditions simultaneously imply both misses at 2231, in addition to the earlier ones. This assertion of simultaneous primes still requires Dickson. The separate 51,55 solution stays valid. At 55 only N was required to miss. The earlier checker also verifies the conditional F1 misses through 47. Independent review found that the 215 subgroup test needed the case of nonidentity members cancelling to 1. That assertion was added and passed.

There is an unconditional example at n=3335,

    p=373029704158183521707948127324898744811703443569
    U=54156461114718862036577834977482396168946493
    V=121500131639040949028710874641684171979579.

All three are certified primes. This example tests the two cofactors only. N at 215 and 2231 both miss, and neither U nor V can divide any denominator of any family 2 exit. For U use the earlier 37 obstruction. For V use the 03:46 theorem with d=2231, u=767550. There is no t|u² with d|(uV+t)². Both size thresholds hold. The actual legal step (2855,2859) to (51,55) uses r=701 and reduces error 290214 to 0. The progression imposed this exit. Do not infer it on the general 43 class. Independent reviews checked the progression formulas, occurrence bound and distinction between the conditional and actual examples. Retain neither cofactor as a required part of a solution.

    nice -n 10 python3 signed_lift97.py | cmp - signed_lift97.log
    nice -n 10 python3 signed_profile97.py | cmp - signed_profile97.log

**Resume here.** On the 43 progression, start with p≡4 mod 97 without imposing the 701 congruence. Test whether one can use the already forced negative prime 43 as the squarefree part while allowing the entire square factor to vary. This is only a sufficient route. At p=58071629220621538941169 the value p²+172 is certified prime, so Y=43 fails since f must be a divisor 3 mod 4. The alternate hit (3,303) has H=227. Allow Y=43s² instead. Equivalently seek

    Q=103+172j,    t t′=(pQ+1)/172,    Q|t+t′,    s=(t+t′)/Q.

Indeed −1/p≡103 mod 172, and the labels f=(172t²+1)/Q, Q have N=43st, H=43t², with f integral by t′≡−t mod Q. Conversely use the swapped denominator for t′. The open lemma is that some j≥0 forces a complementary pair with this congruence. A discriminating first test is whether a prime factor of the quotient at j=0 must give such a pair there or at j=1 via the difference p of the two quotients. Stop fixed j on a certified joint miss. Do not assume gcd transports a factor, since successive quotients are coprime. Compare the two-quotient obstruction to the 13 branch before extending any search. A counterexample to the fixed squarefree part should end the restriction, not the full exit problem. No universal existence argument or final Lean verification yet.

**11:54 Pacific. First test resolved.** At the same p=58071629220621538941169 the first two quotients factor as 2·17387726191058193345757 and 3²·31·332785238719490772877. Neither admits the complementary pair. The final two checks in signed_profile97.py certify this.

Stronger pointwise exclusion. If t divides the quotient at Q₀=103 or 275 and works at a larger Q then Q=Q₀+172tl with l≥1 since p is coprime to t. Thus f≤t and

    fQ₀=1+172tk,   k=t−lf,   0<k<Q₀/172,   f|172k²+1.

The last divisibility uses k≡t mod f. No k exists at 103. At 275 one needs k=1, but 173 is prime and has no divisor 3 mod 4. Hence neither initial quotient supplies any factor t that works later. This does not exclude changing t.

**Next lemma.** For general Q₀=103+172j reduce Q modulo 172t before using the relation above. Determine whether the smaller k supplies a different legal pair, or exactly which extra congruence this requires. Check the residue of (172k²+1)/f modulo 172 before treating it as a new Q. Stop that descent if it cannot preserve the required congruence. The reduction is an auxiliary arithmetic operation only.

In fact f is a unit mod 172, so the reduced Q has the same residue automatically. The actual condition is k|st where N_f=43st, equivalently k/gcd(k,t)|s. Test that implication first on a genuine hit with 0<k<t.

## 12:13 Pacific, 15 December. A fixed start for a subcase and the failure of reduction

Keep p≡w mod D and 4 mod 97, with no 701 condition. Put P=97D, a=508525982179940543569, p=a+nP, A=(p+167)/172 and m=(103p+1)/172=103A−100. Here 6|A and gcd(A,m)=2. The preceding descent stops. Although k=t mod f preserves the quadratic congruence, k need not divide st.

**Proved.** On p≡788117970292285620205969 modulo 956387204105370657668848800 the least t across all f for H=43t² is 177. At f=167 the two smaller roots 10 and 157 have remainders 8 and 114 in A. The trial divisor test with gcd compatibility excludes all smaller t. For p=10857092536762546165309969 the success (167,473447) and its swap have no other successful neighbors through changing one label, even with arbitrary squarefree part. A separate solution (183,3) exists. For any successful first label F>p there is at most one partner Q. The swapped label equals p²/F+(p+F)²/[F(FQ−1)], lying strictly between p²/F and p²/F+2 since Q≥3. The labels are spaced by four and the expression is strictly decreasing in Q. These observations do not restrict moves through positive error.

**Unbounded minimum for a fixed menu.** For any bound choose a prime r above it and 4000, r≡10 mod 167. Simultaneously on the first 21 labels f=167+172j and Q=103+172j, 0≤j≤20, the least working t can be made exactly r for infinitely many primes. Start from p*=a+P. At each prime dividing P preserve its valuation in all 42 quotients (p+f)/172 and (pQ+1)/172 by fixing p sufficiently close to p* at that prime. The corresponding smooth parts are listed in signed_arc43.log. No divisor t of any such part has 172t²+1 divisible by the matching label. At each prime below r outside P, forbid zero for p and for all 42 quotients. There are at most 43 forbidden residues and this prime is at least 47. At r require p≡−167. CRT and Dirichlet now apply. Any t<r would be a divisor of a tested smooth part. At r the first label 167 works. This argument does not bound what happens outside this menu.

**Constructive subcase.** Count prime occurrences of A outside ±1 modulo 167. At 56 occurrences a deterministic start (339,103+172A²) and a single move with r=43 give f=167. At 73 we can insist on H=43t². The unrestricted positive slope is computed from a divisor of A² via the residue calculation. Initial error is strictly positive. Each threshold is exact for its respective test on primes p=172A−167>167 with 6|A. The primality certificates for the 55 and 72 examples concern this larger class, with no claim of realizing the extra congruences w and 4. Independent review agreed on both thresholds and certificates. Details, proofs, independent replay and counterexamples are in ../../erdos-straus/initial-conditions-2026-12-15/{paper.tex,verify.py}. The side agent pushed the five files in 413bb7b00d5b21f6b71b858031e1e6c8a1db51aa on the existing research branch, leaving all previous history and main unchanged. The paper makes no novelty or universal claim.

**Pointwise failure of reusing the starting factors.** For n=90, p=82741530608525081111569, both f=167 and Q=103 miss even without a restriction on H. No t supported on the primes of A m works anywhere with H=43t². Choose the orientation with f<p by the swap theorem in duality.md. Then st=(p+f)/172<p/86 and the opposite t'=(pt+s)/f<(p²+p)/(86·167). Enumerate all 95686 smooth t through this latter bound. At least one of f,Q is below 172t since fQ=172t²+1. It therefore equals the least positive representative of −p or −1/p modulo 172t. Neither divides 172t²+1 in any row. This includes arbitrary exponents and both orientations. A solution using other factors has f=1199, t=733316174565062049 and s=656. The legal step with r=43 and slope one and the exact fractions were checked. This step from a predecessor only verifies the exit.

At n=265 both first labels miss again, A/6 is again prime, and neither f=1199 nor 2231 works with H=43t². However s=6 gives f=31666144578071. At n=90 this s fails even allowing any f. Thus abandon both fixed choices. The second example does have a hit at 1199 with a different squarefree part.

    nice -n 10 python3 signed_arc43.py | cmp - signed_arc43.log
    nice -n 10 python3 ../../erdos-straus/initial-conditions-2026-12-15/verify.py

**Next lemma and stopping test.** On the joint miss at f=167 and Q=103 with u=A/6 prime, decide whether s|A+6=6(u+1) always suffices, allowing arbitrary f. Both controls above pass this adaptive test by different s. For each s, seek f|p²+172s² with 172s|p+f. This is equivalent provided gcd(f,172s)=1, automatic since s<p here. Indeed f divides 172t²+1 on putting t=(p+f)/(172s). Do not require t to come from A m. To falsify the lemma first target A+6=cR with R prime, R>4c², and f=1199 missing on the 43 branch. If R|s, in the smaller orientation t<p/(86R)<2c, and f≡1199 mod 172R forces f=1199 since f≤172t²+1 and R>1199. Thus only s|c need testing. Stop on a certified miss across that finite set, using only complete factorizations to exclude a row. If this route fails, remove the s restriction. The required pointwise existence of some exit for every prime remains open. No full Lean theorem yet.

**12:18. Paper scope.** After the user asked which result was checked in Lean, the separate sharp gap note and RowGap.lean were pushed in fe94ef357c7ff333f16ec2f4e4938f02b44eebba on the same branch. Lean 4.37.0-rc2 rechecked RowGap.gap, RowGap.excludes_sum and the new RowGap.sharpness for all positive C,k at D=2. All report only propext, Classical.choice and Quot.sound. The handwritten refinements and the 167 paper are distinct. No aiXiv submission yet. The user was asked which manuscript to submit because the first paper on GitHub and the Lean-verified result differ. Keep this separate from the exit search.

**12:24 Pacific. Stop the s restriction.** At n=277 we have p=253603440221042206513969, A+6=38376·38420851728587969. The cofactor is certified prime and exceeds 4·38376². Both initial labels miss, A/6 is prime and f=1199 misses on the 43 branch. By the previous reduction all that remains under s|A+6 are the 48 divisors of 38376. All fail. The factor file records every prime factor of p²+172s² for each candidate. Replay certifies primality and product before testing all divisors. Yet (f,Q)=(2231,17477725059365533071612763) works with t=15056638149629,s=97926150, and a legal slope-one step reaches it. Do not restrict the provenance of s or t further.

**Control on the squarefree part.** The broader hypothesis p=1032u−167 prime, u>1, always admits H=43t² is false. At p=7057 all f=167 mod 172 below p and t|(p+f)/172 fail, which suffices by swapping. The unrestricted solution (3,7) has H=5. Positive control p=4993 has f=167,t=10. Neither control is in the full w,4 progression. The failure rules out deriving this branch solely from 6|A.

    nice -n 10 python3 signed_mobile43.py | cmp - signed_mobile43.log

**Resume here.** Return to the unrestricted exit question on the w,4 progression. In view of the 7057 control, isolate which hypothesis beyond 6|A could force squarefree part 43. First test the precise implication that 43 being the least prime nonsquare, together with p≡5 mod 172 and 6|A, suffices. Check for cheap disproofs by local prime tests and by the earlier 43-class characterization before enumerating any rows. If these hypotheses already force the entire progression or are incompatible, skip the numerical test. If a genuine counterexample occurs, stop the fixed-squarefree route and return to H|N² without specifying its squarefree part. No universal proof or final Lean check. A paper submission requires resolving which of the two notes the user intended.

## 12:54 Pacific, 15 December. Drop the squarefree restriction and sharpen the 2231 obstruction

**Publication.** Abdullah chose the sharp inequality paper. The remote research branch matches fe94ef3. Lean replay checked gap, sharpness and excludes_sum with only the standard axioms. See row-gap-submission/status.md before any aiXiv action. A timeout is an unknown result.

**Stop the earlier hypothesis.** For the certified prime p=8254801, p=1032·7999−167, p≡4 mod 97 and 43 is the least positive nonsquare. It is outside a mod P since p≡1 mod 5. If H=43t², the swap in duality.md gives an orientation f<p. Necessarily 43t|N, so n=(p+f)/172 is integral and t|n. Across 47993 possible n and 591260 divisors t, no f divides 172t²+1. A positive control at 4993 recovers (167,103), t=10. Without prescribing H, subtract 8(1,1) at (15,143), giving (7,135), H=59·2² and error 96→0. Independent replays agreed. The least nonsquare cannot justify the fixed H shape.

**Pointwise exits.** Return to p≡a=508525982179940543569 mod P=913700051403834895200. At f=47 we have 1512|N. Divisors of 1512² represent exactly the 23 squares among the units mod 47. If p is a nonsquare mod 47 choose h|1512² with ph+1512≡0, then H=hN/1512. For p mod 47 equal to 6 or 7 the constant pairs (511,791) or (9111,285451) work respectively. For 25 take f=2231 and H=N²/19947270. least43cover.py checks the divisibilities on whole progressions and the fractions at two representatives. These formulas cover 26 of the 46 units. They say nothing negative about the other 20.

**Exact finite bound at f=2231.** Set C=767550, V=N/C, v=V mod f=1305. A hit is equivalent to a divisor of V² in T={−(4h)⁻¹ mod f : h|C²}. Write B(x)={1,x,x²}. In a miss every divisor x of V has residue in X={x unit : B(x)B(v/x) avoids T}. Here |T|=937, |X|=210. The residues that generate subgroups inside X form J={1,714,1128,2230}, a union of two subgroups. There are at most nine prime occurrences of V outside J. Indeed, enumerate them in nondecreasing order. For each prefix keep the product of its B sets and multiply that set by B of the remaining product. A hit excludes every extension since B(xy)⊆B(x)B(y). Each outside occurrence strictly increases the ordinary subset product set, since invariance would put all its powers in X. Exhaustive counts by depth are 1,206,2301,2971,1027,164,26,9,4,1. The only length-nine prefix has eight 470s and one 1331. Starting instead with any one nonidentity element of J caps the outside length at three. The two different nontrivial subgroups cannot occur together since the block test then hits 1505 and 1517.

**Stop the joint tightening test.** Equality occurs even with the f=215 miss, outside the 26 covered classes. Take z=2624652912107876119, V=16087⁸·14717·z and p=4CV−2231. Then p mod 47=27. Recursive Lucas checks certify p, z, 16087, 14717 and U=(p+215)/6888 prime. U≡178 mod 215 and 18275V=41U+12. Both exact divisor tests miss. This is a local bound with no assumption of earlier misses. No conjecture on primes is needed.

    nice -n 10 python3 least43.py | cmp - least43.log
    nice -n 10 python3 least43cover.py | cmp - least43cover.log
    nice -n 10 python3 least43profile.py | cmp - least43profile.log

**Resume here.** Do not try to improve nine via just U. Ask if a genuine earlier miss, f=167 or Q=103, rules out the unique length-nine profile. For V=Lz with L=16087⁸·14717 the progression z≡2624652912107876119 mod P/(4C) already fixes V, p and U modulo the required periods. Strip the forced factors from (p+167)/172 and (103p+1)/172. If the remaining two linear forms must trigger a hit even grouped, prove it. Otherwise check joint admissibility with z,p,U, then search only for a certified counterexample to that implication, stopping on the first. No universal existence conclusion. Keep this separate from the Lean inequality paper.

**12:55. Joint admissibility resolved.** With the above z as offset, add jK where K=P/(4C) and j is a multiple of 47·167. For z,p,U,(p+167)/1032,(103p+1)/344 the five forms are primitive, pairwise nonproportional and admissible. At primes 2,3,5,47,167 the constant terms are all units. Else at most five roots are forbidden. The grouped residual residues at 215,167,103 are 178,101,53 and all miss. Thus Dickson would give infinitely many simultaneous misses at these three labels and 2231, with the nine bound attained outside the 26 rules. This implication is conditional. Next seek an unconditional example, allowing composite residuals whenever their entire divisor sets avoid the targets. Stop on the first such proof. Do not redo the admissibility calculation.

    nice -n 10 python3 least43joint.py | cmp - least43joint.log

## 13:06 Pacific, 15 December. Four simultaneous misses and a sharp factor bound

The local notation here is D=2231, C=767550, p≡a mod P as at 12:54 and V=N_D/C≡1305 mod D. The ordinary tests are H|N_f² at first label f, H|M_Q² at second label Q, always with 4H+1=fQ. The original moves and the conditional start are unchanged.

**The exact stopping example.** Put z=696687603919515947923, V=16087⁸·14717·z and p=4CV−D. This certified prime has residue 32 mod 47. It attains the nine bound and misses N₁₆₇, M₁₀₃, N₂₁₅ and N₂₂₃₁ simultaneously. No conjecture on primes is needed. The factors remaining after removing 258, 86 and 1722 in the first three tests are prime, 127 times a prime and prime respectively. The search stopped at shift 2332179 in least43find.py. Replaying the witness needs only least43witness.py, primecert43.py and least43primes.json with the prior helpers. The prime certificate uses recursive multiplicative order or an affine elliptic curve point of prime order q>3√n. Every inversion is checked by a modular inverse so reduction works over any prime divisor r of n. If r≤√n the nonsingular curve has at most 2r+1 points by counting y for each x, impossible. The older slow n−1-only generation was stopped. No reliance on unverified probable primes.

**Adaptive signed transfers also fail.** For positive signed first term x in {167,215,2231}, y must be a nonzero multiple of 4 dividing p+x, x+y positive and x|p+y. At 167 and 215 none qualify. At 2231 all four have (p+x)/y equal to 30·14717·16087³ or 714·14717·16087², times 1 or z. All four N_(x+y) tests fail by splitting the known factors into two groups and intersecting their squared divisor residues against −1/(4h). The dual test at 103, y|103p+1 with 103|py+1, has no row. This does not exclude other x. Independently, (1875,2135) subtracts 4·467(1,1) to reach (7,267), H=467, error 666876→0. This example defeats the implication, not the conjecture.

**Sharp restriction for every exit under a D miss.** Let t=t(H) be least with H|t². Put g=t²/H, squarefree and dividing t. With v=gcd(t,N_D), b=t/v, every exit satisfies b≥43. Equality is possible if and only if V≡45 mod 215. This counts a factor with multiplicity, not a prime absent from N_D.

Proof. Since t|N_f, write f=D+4kv with gcd(k,b)=1. Zero k is excluded by the miss. For k<0 we have v<D/4, and one can enumerate g|bv and every positive f=D+4kv. For k>0 set u=(DQ−1)/(4v), a positive integer since v|H. Then

    b²v=g(u+kQ),   (Db²−4gku)v=g(Du+k),   4gku<Db².

This exhausts all possibilities by bounded enumeration with no bound on p. In particular v≤D(D+1)b²/4 on either side. For b≤43 the C++ calculation finds 14116 candidate tuples before the congruence and squarefree tests. The necessary p≡−f mod 4t is compatible with a mod P for 168, of which 117 have squarefree g. On their joint classes R mod m write w=gcd((R+D)/4,m/4). Since C|w|N_D, N_D/w≡1305/(w/C) mod D. Every divisor h of w² times the 0th, 1st or 2nd power of this cofactor is available. Reject the class if one hits. This leaves precisely

    b=43, v=10750, g=215, k=12, f=518231, Q=7671, w=5C.

Here 43v|N_f iff 5|V and 357(V/5)+12≡0 mod 43, giving exactly V≡45 mod 215. Conversely these conditions give the row, with gcd(t,N_D)=v since 43∤12. In the nine profile 5 cannot divide V, so b≥44 there. Independent checks agreed on the exhaustive bounds and the single survivor. The code widens the final product to 128 bits. For b≤100, v≤D(D+1)b²/4 and k,u≤Db²/4 keep even 4kv and 4uv below 2.78·10¹⁷.

**Sharpness on simultaneous misses.** Take p=387711765038222844855654769. At p mod 47 equal to 4, all four miss using all 5103, 243, 243, 81 divisors of the squares at N₂₂₃₁,N₂₁₅,N₁₆₇,M₁₀₃ respectively. The legal move r=2 from (518239,7679) reaches (518231,7671), H=993837500, error 541302864→0. All primality and fraction checks passed. The earlier example at index 31 only showed sharpness at 2231. Index 1973 here meets the stronger conditions, also independently verified. Neither has nine outside occurrences.

**Review decision.** Independent reviewers agree on the obstruction and sharpness for the single miss. The stronger simultaneous witness addresses the scope concern raised about index 31. Do not increase the b cutoff. Any bounded b fixes a finite menu since t≤D(D+1)b³/4. A pointwise proof must allow further factors. No dissent on discarding compulsory reuse.

    nice -n 10 env -u CPATH -u CPLUS_INCLUDE_PATH -u C_INCLUDE_PATH /usr/bin/clang++ -isysroot "$(xcrun --show-sdk-path)" -std=c++17 -O3 -Wall -Wextra least43retain.cpp -o least43retain
    for file in least43witness least43retain least43new least43gap; do
        nice -n 10 python3 "$file.py" | cmp - "$file.log" || exit 1
    done

### 13:07 Pacific. A sharp identity with the starting factor free

Use fresh notation S,T,d,a,j,k,c here. Take any hit, H′=M²/H. Set S=gcd(H,H′). Then H=S A², H′=S B², gcd(A,B)=1, M=SAB, and Q|A+B by reducing 4M≡1, 4H≡−1 mod Q. Write c=(A+B)/Q, N_f=S A c. In the smaller orientation S<p/2. Define

    T=floor(p/(4S))+1,   d=4ST−p,   a=(dQ−1)/(4S).
    f=d+4Sj,   f′=d+4Sk,   0<a<Q,   j,k≥0.

Indeed d is the least positive class of f and f′ mod 4S. Then A²=a+jQ, B²=a+kQ, Ac=T+j, Bc=T+k. Consequently

    (T+1)²=c²(Q+a)+(j−1)(k−1).

For example add the equations for Ac,Bc to get 2T+j+k=c²Q and use (T+j)²=c²(a+jQ) to obtain T²−jk=c²a. A miss at d forces j,k≥1 and Q+a≤(T+1)². Equality occurs at p=337, d=43, S=19, T=5, Q=23, a=13, j=1, k=12, c=1. The exit (119,23) gives (114,323,653106). Conversely Q+a=(T+1)² gives the exit at d+4S with H=S(T+1)². This argument constrains a hypothetical hit, it does not establish one.

**Exact next lemma.** Given only p, can one force a positive S<p/2 and j∈{0,1} such that, with T and d as above, some A|T+j satisfies

    d+4Sj | 4SA²+1 ?

This would give H=S A²|N_f² and hence the legal exit. It is equivalent to some hit having A²<2Q in the reduced representation above. In the forward direction the generated H and H′ share at least S since for m=T+j, M=S A(Qm/A−A). Passing to the full gcd only decreases f/(4S). The converse uses j=floor(A²/Q), with S<p/2 by the smaller orientation. Free S and Q. No universal conclusion yet. The least successful Q cannot be required. At 157321, 54365809 and 2415658249 the least j there is 236, 330357 and 364 respectively, yet another Q allows j=0 in each case.

**Falsification test and stop.** First check the intermediate claim that the least successful first label f necessarily has such a hit. For an obstruction take S=17,A=19,f=167,Q=147 and p≡7585 mod 7752 so 323|N_f. This forces j=2 at the displayed pair. The smaller trials (11,13,111,67) and (13,157,119,10771) already force earlier hits at 7 and 15. No earlier N_r with r=3,7,…,163 is forced by just the divisors of gcd((7585+r)/4,7752/4)². Even grouping the remaining cofactor leaves possible residues separately at each r, and at 167 only H=6137 needs to remain. The missing check is simultaneous compatibility. Try a CRT construction fixing the residual units jointly and stripping contents as in the 29-form argument at 11:34, first checking the small primes and all earlier N labels only. Stop the least-f shortcut on one certified prime or an admissible prime-tuple obstruction (label the latter conditional). Do not treat disproving this shortcut as disproving the free-Q, free-f lemma. In the absence of a viable lifting argument, avoid a census. Return to the integer identity with j unrestricted. No paid or external actions. No full result to formalize in Lean yet.

### 13:39 Pacific. Stop the least-label shortcut. A sharp factor bound at 167

**Scope.** Same N,M,H,e and positive moves as above. We seek an exit on the original slope-1,2 grid in duality.md under “Original slopes and a seed independent of the target”. An exit suffices by that proof, swapping if necessary. No change of moves. The test class p=7752V−167 has a known ordinary exit (167,147) with H=6137=17·19² for every V≥1. Its role is to test the stronger two-position implication, never to provide an example with no ordinary hit. In all that follows S=gcd(H,N²/H)=gcd(H,M²/H) because M=QN−H and gcd(Q,H)=1. A hit is in the first two positions iff 8S>f.

**Conditional obstruction.** Use a,L from the “double CRT” line of leastpos.log, independently reproducible by leastpos.py. Put p=a+Lz. For each of N_r,M_r at r=3,7,…,167 divide the linear form by its content g, getting u+vz. The replay checks r|v, gcd(u,L)=gcd(u,v)=1, and nonproportionality for the 85 forms including p. Every prime through 85 divides L. For primes dividing L take z=0, and for other primes at most 85 roots are excluded. Thus the tuple is admissible. Under Dickson's conjecture infinitely many z≥0 give simultaneous primes. This is conditional, not a certified prime.

With the cofactor prime each squared divisor is h(u+vz)^i with h|g² and i in {0,1,2}. Testing 4hu^i≡−1 mod r leaves exactly

    N167   g=1938     (h,i)=(6137,0)
    M147   g=155363   (h,i)=(6137,0),(3933137,2).

The second M entry swaps the first since 155363²=6137·3933137. The 167 cofactor is coprime to 19, so S=17, d=31, a in the 13:07 notation is 67, j=2. Thus even simultaneously minimizing both labels does not force a two-position exit under Dickson. This reaches the agreed stop test. Three independent reviewers concurred. Do not search more tuples to decide the same implication.

**Unconditional escape on this progression.** Here p≡1833589 mod 2346204, R=(p+371)/6324 is integral and 371|527p+3. Take f=371, N=1581R, H=527²R and Q=(4H+1)/371. Indeed 3(4H+1)=527(p+371)+3. Now R divides S and 371<4R for p≥a. Start at (439,Q+68), where 17 divides both shifted numbers by the terminal congruences. One legal r=17,t=1 move wins. The starting error is nonzero since 527·439N₀−3·371H₀=−4373369 and H₀>4373369² at a and thereafter. This start was derived from an explicit exit on the progression. It does not construct a universal start.

**Branch reduction with both labels free.** For p=7752V−167 a prime, testing successive lifts by 5,7,3,11,2 leaves only p≡2317681 or 15341041 mod 17907120 as possible two-position misses, equivalently V≡299 or 1979 mod 2310. These are necessary conditions. The 20 certificates in verify17.log are for whole residue classes. In records F,f,n,h or H,f,n,h write N=nz with h|n² and take H=hz or H=h respectively. In F the checked slope of 4hz vanishes mod f, the intercept is −1, and 8z>f already at the first representative. In H, f|4h+1 and 8 gcd(h,n²/h)>f. For Q,Q,n,x take M=nz with x|n, Q|x+n/x and x²<2Q. Then H=x²z, f=(4H+1)/Q, S≥z. The independent verifier checks the congruences and exact fractions at two representatives per rule. A discarded multiple of a lifting prime cannot be p since p≥7585.

At Q=11 put M=51R, R=418V−9≡2 mod 11. M is odd so A²<22 requires A=1 or 3. We need a divisor B of 51R congruent to 10, or of 17R congruent to 8, respectively. Cancelling common factors only decreases A. Thus a miss here is equivalent to every divisor of R lying in {1,2,4,6} modulo 11. In logs to base 2 these are 0,1,2,−1. Two negatives are impossible and a positive sum above 2 first crosses to 3 or 4, impossible. The total is 1 modulo 10, so dropping identity factors, the only lists are (2), (4,6), (2,2,6). Only (2) misses the unrestricted Q=11 test as well. This refines the earlier Q=11 classification for this branch.

**Sharp local theorem.** Let Ω count prime occurrences including repeats. For p=7752V−167 prime, absence of a two-position hit at f=167 implies Ω(V)≤5. At length five a miss occurs exactly when every prime factor is 2 modulo 167.

Proof by finite residue calculation. Set n=1938, so N=nV and 167∤N. For h|n² initialize G(−1/(4h)) to the maximum of gcd(h,n²/h) on each residue modulo 167, zero elsewhere. For a sorted list of prime residues r_i of V consider H=h∏ℓ_i^{e_i} with exponents 0,1,2. Then

    gcd(h,n²/h) ∏_{e_i=1} ℓ_i  |  gcd(H,N²/H).

This divisibility holds with overlapping primes too. Start the table at D(1)=1, other entries absent. For each residue r send D(x) to x and xr² unchanged, and to xr multiplied by the least possible prime weight, using r itself for primes r≤19 and 21 otherwise. Cap at 21, taking the maximum at each residue. If G(y)D(y)≥21 for any y, the corresponding H gives a hit with 8S>167, also for every extension by choosing subsequent exponents zero. The table deliberately underestimates actual weights. Enumerating the remaining nondecreasing words gives counts by lengths 0 through 6

    1, 70, 264, 85, 11, 1, 0.

The only length-five word is five copies of 2. For this word ord₁₆₇(2)=83, 3=2^48, 19=2^(−11), 17^83=−1 modulo 167. A hit must use exactly one factor 17 and, writing H≡17·2^e·3^b·19^d with 0≤e≤12 and b,d in {0,1,2}, must satisfy e≡−22−48b+11d mod 83. The three rows are (61,72,0),(13,24,35),(48,59,70). Only e=0,b=0,d=2 works, leaving H=6137, S=17. Both remaining branches attain equality. Take V=503⁴t with t=100243589 or 6922319. The resulting primes are 49744184041180484568001 and 3435083617444707119761. Recursive Lucas certificates and direct squared-divisor enumeration verify both cases. Three independent reviews agreed, including a replay by enumerating exponent assignments. No dissent. This is a computer-assisted local statement, not a Lean check.

**A second fixed label does not suffice.** Put W=(57V+2)/35, integral on both residual classes, N439=1190W. Then H=83300=17·70² gives Q=759. If a divisor D>1 of W is 1 mod 439, use H=83300D to get S≥17D. Here W is odd and prime to 3, hence D≥5. But the fixed pair of tests at 167 and 439 fails simultaneously on both branches. At p=2007915121 and p=4939799041 each row has only the indicated H with S=17. Alternative exits are (19,87) and (3,17935) respectively. Drop that two-label claim. The residue argument at Q=147 alone cannot bound cofactor multiplicity since identity factors arbitrarily often need not enlarge the divisor support.

**General consequence and gap.** Given an ordinary hit at f with gcd(p,f)=1 choose one maximizing S. Write H=S A², N²/H=S c², gcd(A,c)=1. Form a list of residues of the prime occurrences of c and the inverses of those of A modulo f. For any two distinct subsets of occurrences, their products cannot be mutual inverses. Otherwise multiply H by both products using the actual factors or reciprocals. The result still divides N², is unchanged mod f, and its common factor with its complement is divisible by S times the product of the primes in the symmetric difference. This contradicts maximality. In particular no nonempty subset has product one. The k+1 prefix products, k=Ω(Ac), are distinct and their set intersects its inverse only at roots of unity of order dividing two. Hence

    2(k+1) ≤ φ(f)+2^ω(f),

where ω counts distinct primes and f is odd. For prime f this gives k≤(f−1)/2. Equality forces all list entries identical, since the same bound holds on the full subset-product set and permuting adjacent entries cannot change the prefix set at equality. Their common order must be f−1, since it exceeds k. Thus the full product c/A≡−p is −1 and p≡1 mod f. These are necessary conditions on a successful label only. They do not force one.

**Next lemma and stopping test.** Remove the successful-label hypothesis in the part where it is avoidable. At any prime f≡3 mod 4 with f<p, let P be the subset products of the prime occurrences in N=(p+f)/4. Then a two-position hit is equivalent to two subsets with products multiplying to −1/4 mod f and with the product of actual primes in their symmetric difference >f/8. Indeed split each exponent of H into two bits, maximizing singleton occurrences of each prime to realize gcd(H,N²/H) exactly. Seek a quantitative criterion using the overlap of P and (−1/4)P⁻¹ and the mass of the small symmetric differences. First test whether |P|>(f−1)/2 together with Ω(N)>(f−1)/2 forces a two-position hit, including identity factors. At prime f the ordinary hit follows from the first inequality. A miss forces Ω(S)≤floor(log₂(f/8)) and the maximal-S inequality limits Ω(N/S). Check the narrow remaining interval by proving or refuting that a nearly maximal list must have all but a bounded number of equal entries. Stop at a certified prime counterexample or an exact proof. Even a proof must be paired with an independent way to force a suitable f from p. Do not infer existence from a bound on hypothetical hits. No full theorem for Lean yet.

Local replay from this directory, assertions enabled

    for s in leastpos verify17 position167 joint167; do nice -n 10 python3 "$s.py" | cmp - "$s.log" || break; done

### 13:42 Pacific. A uniform conversion theorem, one factor above the proposed threshold

**Theorem.** Let f<p be prime, f≡3 mod 4, m=(f−1)/2 and N=(p+f)/4. If Ω(N)≥m+2 then every row f admitting an ordinary hit also admits a hit at position 0 or 1. In particular |P|>m for the divisor residue set of N together with Ω(N)≥m+2 suffices without assuming a hit. Indeed P intersects (−1/4)P⁻¹ by cardinality, giving an ordinary hit. The conclusion is existence in that row, not a bound on the position of every hit.

**Proof.** Choose an ordinary hit H maximizing S=gcd(H,N²/H), with H=S A² and N²/H=S c². Suppose S≤f/8. The case f<43 is impossible. Then S≤4, and −1 is nonsquare mod f so 4SA²≡−1 requires S nonsquare. For S=2 we have f≡−p≡7 mod 8, and for S=3 we have f≡−p≡11 mod 12, making S square in each case. For f≥43 write

    k=Ω(Ac)=m−t,   l=Ω(S)≥t+2,   0≤t≤log₂(f/8)−2.

Use the preceding maximality argument for the k oriented occurrences (primes of c and inverse primes of A). In particular exponents 0,1,2 giving product 1 are impossible if any is 1. The full subset-product set has size at most m+1. We will use m−4t>log₂(f/8), which follows at 43 and thereafter by monotonicity of (f−1)/2+8−5log₂(f/8).

1. **Concentration.** Let b be the largest multiplicity of a residue g. Choose disjoint unequal pairs and arrange them adjacently. Each pair gives an extra subset product by reversing that pair at the intermediate prefix. This differs from the original intermediate product and is distinct from all other prefixes and reversals by strict containment of the index sets and absence of nonempty product-one subsets. There are at most t such pairs. The maximum possible is min(floor(k/2),k−b), by pairing the largest class against the rest when it dominates, otherwise sorting and pairing across the two halves. Thus b≥m−2t. We have 2b>m, so g generates the full group of order 2m. Otherwise its order ≤m can be filled using the b copies with at least one singleton.

   Write the other entries as g^d with 2≤d<2m. Set D=2m−2b. Each d<D, since otherwise 2m−d can be filled with g copies and the exceptional entry itself is a singleton. If the sum of all d exceeded m−b, take the first partial sum in the doubled list of exceptional exponents strictly exceeding D. Its value u satisfies D<u<2D<2m. Fill 2m−u using g copies with at least one singleton since it lies strictly between 0 and 2b. Impossible. Hence Σ(d−1)≤t.

2. **The actual primes giving g.** For each prime r|S write r or its inverse as g^j, 1≤j≤m. In H change the exponent contributed by one S occurrence of r from 1 to 0 or 2, choosing the sign cancelled by g^j. Use j units on the b copies of g, with min(j,2b−j) singletons. This preserves the congruence. The new common divisor contains S/r times the product of the actual singleton primes, even for repeated prime labels. By maximality that product is ≤r. If j>b there are at least m−4t singletons, impossible. Thus any j of the b copies have prime product ≤r.

   For r²<f the oriented product X/Y of these j copies has XY≤r and X≡rY or Y≡rX modulo f. Both sides are less than f so there is integer equality. Thus XY=r, j=1, and every copy of g is the actual prime r on the same side. Apply this to the smallest prime s|S, which has s²≤S. Every other prime of S with square below f must equal s. Consequently

       S=s^L r,   L≥t+1,   r≡s^(−j),   s^j≤r,

   with r=1,j=0 or one prime r>√f. For the latter the positive congruence r≡s^j would force r=s^j and is impossible.

3. **The exceptional entries.** Each actual exceptional prime h of exponent d satisfies d≤t+1≤L. Make it a singleton and compensate using d copies of s in S, moving each in the opposite direction to g. Maximality gives h≤s^d. In the same orientation as the g copies this forces h=s^d, impossible. The opposite orientation gives h s^d≡1, so s^(2d)>f. If r>√f this is impossible since s^(2L)=(S/r)²<f. Otherwise L=l≥t+2, and 2d>L implies that two such entries would have Σ(d−1)>L−2≥t. Thus their number e is at most one.

4. **Contradiction.** When the g copies lie in c, the only possible A entry is the exceptional prime, so H≡s^(L−j−2d) with d=0 when absent. When they lie in A, A=s^(m−t−e), so H≡s^(L−j−2(t+e)). In either case the exponent z has |z|≤L+j. But s^|z|≤S≤f/8. For z≥0 this contradicts f|4s^z+1 and for z<0 it contradicts f|4+s^(−z). This proves the conversion.

**Boundary and next test.** The original threshold Ω(N)≥m+1 is unresolved. If Ω(N)=m+1 and k=m, the list is constant, p≡1 mod f and S is a single prime. The small-prime argument need no longer apply to S. A specific test for sharpness is f=2371, N=181^805·131^381, p=4N−f. The residues 181 and 131 are inverse generators, so |P|=m+2. Any signed product attaining −p=−1 must use at least m of the m+1 occurrences, leaving S≤181. Check primality before using this as a counterexample. Stop if composite and do not infer a prime obstruction from this example. The more important missing step is guaranteeing any suitable f from p. High multiplicity alone at a row can coincide with divisor residues in a proper subgroup. Next seek a weaker pointwise conversion using actual product-set growth in place of the count m+2. Test first whether the general maximal-S inverse-product inequality can be applied inside the subgroup generated by the factors of N, including its proper even subgroups. A small subgroup with −1/4 outside its square-divisor support cannot supply an exit. This is still a sufficient route only. No universal claim, external action or full Lean check.

### 13:43 Pacific. Boundary resolved up to a two-prime shape

The test at f=2371 stops. The proposed p is divisible by 599, so it does not furnish a prime counterexample. The arithmetic check is pow(181,805,599)·pow(131,381,599)·4≡2371 mod 599. The three independent reviewers agreed on the conversion proof, including the exceptional-entry count and the prime-power overlaps. No dissent. The following refinement uses their additional exchange arguments.

**Boundary classification.** At Ω(N)=m+1, assuming an ordinary hit, a two-position miss is possible only if N consists of powers of two distinct primes x,y≤f/8 with xy≡1 mod f, both primitive roots, and p≡1 mod f. Conversely if these conditions hold then the row admits an ordinary hit and no two-position hit. This is a characterization, not an assertion such a prime p exists.

Now l=t+1. The same size estimates hold since m>5log₂(f/8)−4 for f≥43. When l≥2 the concentration and small-prime exchange are unchanged. If S=s^l the only new issue is two exceptions. Since 2d>l and Σ(d−1)≤l−1, two require l=2d−1≥3, equal exponents d and t=l−1. Either orientation now forces f|4+s^(l+2). Multiplying by an exceptional prime h≡s^(−d) gives f|4h+s^(d+1), impossible as this is at most 5s^l<f.

For S=s^L r with r>√f and L=l−1=t≥1, exceptions d≤L are still impossible. A single d=L+1 could remain. The congruence r s^j≡1 forces j>L since r s^L=S<f. Use the exceptional occurrence and j−d of the g copies as singletons to compensate removing r from S. There are enough copies since j≤log₂r<b. Thus h s^(j−d)≤r. Since s^d≤s^j≤r, h≡s^d is impossible by primality. Hence h≡s^(−d), and either orientation gives f|4+s^(L+j+2). Multiplying by h gives f|4h+s^(j+1), impossible since s^(j+1)≤sr≤S and h≤r. With no exceptions the earlier exponent argument works.

For l=1, S is a single prime and all m entries have the same generator g. Both orientations must occur since A=1 or A≡−1 makes 4S+1 divisible by f. Write S≡g^±j, 1≤j≤m. Any j actual factors from the list have product at most S by exchange. If j≥2 choose two of opposite orientation among them. Their product is 1 mod f and greater than 1 but at most S, impossible. Thus j=1 and every actual prime is ≤S. Only two values can occur, one in each orientation, and S equals one of them. Their residues are inverse generators. The product of the oriented list is g^m=−1, so p≡1 mod f.

Conversely take N of the stated shape. Regard H/N as a signed product of occurrences of N with exponents −1,0,1. The target is −1/p≡−1, attainable by any m occurrences all oriented to the same generator. At least m are necessary because the logs are ±1 mod 2m. Representing H with maximal zero occurrences realizes S as their product, so S≤max(x,y)≤f/8. This proves the classification.

**Next lemma and stop.** Use G generated by the prime factors of N modulo f. An ordinary hit requires −1/4∈G. For even |G|=2u and u>5log₂(f/8)−4 the entire concentration and conversion proof goes through with u instead of m. Indeed the inverse intersection in G still has at most two elements, proper orders are ≤u, and a generator raised to u still gives −1. The overlap test must explicitly retain −1/4∈G. Seek a useful sufficient condition for the remaining regime u≤5log₂(f/8)−4. At a label with ordinary hit the general prefix bound already gives S≥2^(Ω(N)−u). Improve it using the actual primes in each class. First test a proposed stronger rule: if Ω(N)≥u+2, can the large-u hypothesis be dropped? Look for forced small-order products of small primes, using f|a^(2u)−1 for each prime a|N and f|4^u−1 if −1/4∈G. Stop at the first true prime obstruction or proof. This is a conversion question only. The principal unsolved step remains to force a label with a hit or sufficient overlap from arbitrary p. Do not equate successful conversion with pointwise existence.

### 14:05 Pacific. All subgroup sizes covered. A pointwise test without an assumed hit

**Decision.** Remove the lower bound on subgroup order in the conversion theorem and boundary classification above. All three independent reviews reached the same conclusion, via different counts. No dissent. The proof below uses just divisor counting and prefix products. The original slope-1,2 route from duality.md still applies to actual hits. No relaxed moves.

For p prime 1 mod 24, f<p prime 3 mod 4, N=(p+f)/4, use G generated by the prime factors of N modulo f. An ordinary hit H|N² with f|4H+1 implies −1/4∈G. As this is nonsquare, |G|=2u with u odd, and −1,4,2 all belong to G (−1 is the unique involution, 2 is one of the square roots of 4). For any such row, Ω(N)≥u+2 implies some hit with 8S>f. At Ω(N)=u+1 the only exception is exactly the two inverse primes described at 13:43, now generators of G. In particular, checking −1/4∈G and |P|>u, where P is the divisor residue set of N, supplies the ordinary hit independently.

**Proof of the missing size step.** Take an ordinary hit maximizing S and suppose 8S<f. Use k=u−t and l=Ω(S)≥t+1. The maximality and inverse-product assertions at 13:39 apply inside G. The case l=1 is the constant-list boundary argument, involving no size restriction (at k=u every adjacent swap has to preserve the prefix set). For l≥2 we need only u>4t and, for odd S, u−4t>log₂ r for each prime r|S. Indeed the former gives the dominant generator by step 1 at 13:42, with m replaced by u. When t=0 the constant list already supplies this. The latter makes every exchange with r possible as in step 2, since the cost in actual prime factors of j>b uses at least u−4t singletons. The remainder of that proof and the 13:43 boundary argument use no other size condition.

Write S=2^a R with R odd and b=Ω(R). At least one prime of R is ≥5, since S is nonsquare and any 2 or 3 in S is a square mod f by the small-f argument. Count distinct integers 2^i d<f/2 with i≥0 and d|R. All are distinct modulo sign, so with logs to base 2,

    u ≥ Σ_{d|R} ceil(log(f/(2d))) > τ(R)(a+2+log(R)/2)
      ≥ (b+1)(a+2+log(R)/2).

For a=0 this exceeds 4(l−1)+log S, since l=b and log S≥l log 3. This handles odd S including the exchange for the largest prime.

For a>0 the prime 2 is square modulo f. If u>4t, write 2=g^±j in the dominant generator, 1≤j≤u. As in step 2, remove one 2 from S and offset it with min(j,2B−j) singleton copies of g, where B≥u−2t is the dominant multiplicity. At least one singleton occurs. Each is an actual prime greater than 2 because g is a nonsquare. This contradicts maximality. It suffices therefore to show u>4t. The displayed count already gives u>4(a+b−1) for b≥3, using R≥3^b, or for b=1,2 and a≤3, using R≥5·3^(b−1).

It remains to exclude a≥4 and b≤2. Write N=2^A W, W odd, v=ord_f(2) odd dividing u, and K=(u−1)/2. We first show A<K on such a miss.

* If v<u, then u≥3v. At most (v−1)/2 oriented occurrences of 2 lie outside S. They all lie on the same side by coprimality, and more would fill v units with at least one singleton. Also 2^a≤S<f/8 and f≤2^v−1, so A≤a+(v−1)/2<K.
* If v=u, every odd prime factor y of N is ±2^±j mod f with 0≤j≤K. Thus y≥(f−1)/2^K. For negative exponents use y2^j≥f−1. For positive ones y cannot equal 2^j and y+2^j≥f, giving the bound (if 2^K≥f/2 it is automatic). Form D from all odd occurrences, removing one nonsquare if needed so D is nonsquare. Such an occurrence exists, and D still has one. If A≥K then some H=2^(A+i)D with |i|≤K reaches −1/4, since the squares of G form ⟨2⟩. Its common factor with N²/H is at least

      2^(A−K) D ≥ (f−1)·2^(Ω(N)−2−2K) ≥ f−1,

  impossible for a miss.

Now w=Ω(W)−b≥u+1−A−b is the number of non-2 entries in the oriented list. Take their w+1 prefix products and translate each by 1,2,4,8. They are all distinct. A collision between prefixes would give a nonempty odd segment with product 2^±j, 0≤j≤3. The case j=0 violates maximality directly. For j>0 offset using j copies of 2 in S. The actual product XY of the segment must be ≤2^j. But X≡2^j Y or the reverse, and both sides are below f since 2^(2j)≤64<f. Integer equality contradicts oddness. Translates of the same prefix are distinct too. Thus 4(w+1)≤2u, contradicting A<K and b≤2. This completes the size argument. No assumption of equidistribution is used.

**Falsification tests.** At p=5857, f=31 the proper subgroup has order 10, Ω(N)=7, N=2⁶·23. The legal move (123,187)→(31,95) uses r=23, slope one and reaches H=736. In contrast at p=3143761, f=79, N=2³·5·7²·401, divisor residues occupy 40 of 78 units. Only 30,52 belong to P∩(−1/4)P⁻¹. The unique H=28140175 has S=7 and position 2. This stops the proposal to remove the factor count and rely on more than half the group alone for an early position. There is a different exit at (7,359). The search smallgroup_overlap.py is exploratory, and smallgroup_verify.py checks these specific inputs independently by all squared divisors and Lucas certificates.

**Toward forcing a row.** At any prime f≡7 mod 8 write N=2^A W, v=ord_f(2), now K=(v−1)/2. When A≥K any odd divisor D|W² in −⟨2⟩ immediately gives an exit by H=2^e D, 0≤e≤2A. Such a row cannot be required. For p=2521 both sides at 3 and 7 miss, and 7 is the sole prime of this form below p with A≥K. The true hit (23,83) has A=2<K=5. Requiring f=4C−1 for C|(p−1)/4 is also too strict. At p=297049, (p−1)/4=6·12377, both sides miss on all eight choices. Taking f=15 instead gives H=71. These tests concern label restrictions, not the conjecture.

**Exact partial coverage test.** Suppose −p∈⟨2⟩. This is automatic for nonsquare p mod f if v=(f−1)/2. Put λ=|log₂(−p)|, using the representative in [−K,K] in this cyclic group. Partition divisors of W by coset of ⟨2⟩. The row succeeds exactly when two divisors d,e from the same coset have circular log distance δ satisfying

    λ−A ≤ δ ≤ λ+A.

Indeed H/N ranges through 2^j d/e with |j|≤A and d,e|W. Its target is −1/p. Either sign of δ is available, and the least circular distance to the target exponent over the two signs is |λ−δ|. This test computes an exit, even if it was not known to exist.

On a miss λ>A. If λ+A≥K, all within-coset distances are ≤λ−A−1. When 2(K−A)−1≤K the same conclusion follows, and each coset contains at most λ−A distinct divisor residues. To see this, all relative exponents around a chosen point lie in [−h,h], h=λ−A−1, with 2h≤K, so the extreme separation is at most h. At A=K−1 a miss therefore requires λ=K, equivalently p²≡2 or 2p²≡1 mod f, and the divisor residues of W must project injectively to the quotient. Together these conditions are sufficient for a miss under −p∈⟨2⟩. Both cases occur at f=31 with p=457,4057. At p=2521, f=23, the distance supplied by 3 is 3, with λ=5,A=2, giving Q=83. Check the exact hits rather than inferring success from the group alone.

**Next lemma and stopping test.** When λ+A<K the largest distance by itself can jump across the allowed interval. On a miss all within-coset distances are either ≤h=λ−A−1 or ≥λ+A+1. For λ≤3A+2, prove that the first relation partitions each occupied coset into short arcs and bound its occupancy by

    max over c≥1 of min(c(λ−A), v−c(λ+A)).

Use the triangle inequality for transitivity, then check the gap between consecutive arcs. Determine whether the product structure of actual divisors and invariance under d↦W/d make the bound strictly smaller. Test a strict improvement first on true misses, stopping at equality. More importantly, test a cross-label implication using this exclusion on both N and M at the same prime f. The M target for H/M is −1, so compare opposite cosets there, not the N target. The two odd parts satisfy 2^A fW−2^B W′=(f²−1)/4, B=v₂(M). Seek an implication forcing a nonempty intersection at one of the two sides under verifiable hypotheses on p. Reject any assertion that every nonsquare prime label must work at the first counterexample. The global gap remains forcing some exit from p alone. This is still a partial argument and has not been formalized in Lean.

Local replay with assertions enabled

    for s in smallgroup_verify dyadic_fibers; do nice -n 10 python3 "$s.py" | cmp - "$s.log" || break; done

### 14:06 Pacific. The arc bound is sharp even on a simultaneous miss

Under the preceding assumptions λ+A<K, A<λ≤3A+2 put h=λ−A−1 and g=λ+A+1. Within each coset, distances on a miss are ≤h or ≥g. Closeness at distance ≤h is transitive since 2h<g. Moreover 3h<v since 3λ−3A−3≤2λ−1<v. Thus each equivalence class lies in an arc of length ≤h. Indeed unwrap around any member. A separation between the left and right extremes exceeding h could not wrap to distance ≤h since 3h<v. Consecutive classes have gaps ≥g, including the final circular gap. For one class the remaining gap is ≥v−h≥g. With c classes, counting points and then the unused positions in the gaps gives exactly the upper bound proposed above.

At p=2617, f=71, v=35, A=5, λ=6, W=21, both cosets have occupancy two, namely {1,3} and {7,21}. Here h=0 and g=12, so two is sharp. Both N=672 and M=46452 miss by complete squared-divisor enumeration. Stop the general strict improvement and the implication that simultaneous misses at this kind of label cannot occur. In this example the shared prime 7 is a nonsquare mod 71. It divides p+1, giving H=N₇=656 and Q=375 at f=7. Replayed in dyadic_fibers.py.

**Cross-label fact.** For prime f≡3 mod4, a prime r common to N_f and M_f has r|f²−1. If r is nonsquare mod f it is odd (2 could only occur at f≡7 mod8), and by reciprocity (r/f)=(−f/r). Since f≡±1 mod r, necessarily f≡1 mod r and r≡3 mod4. Thus r|p+1 gives an immediate exit at label r by H=N_r. A shared factor with the same *residue* as r need not be that prime. Without a shared nonsquare the argument cannot conclude. This is consistent with the earlier p+1 test.

**Exact next lemma.** In the same arc range with ord_f(2)=(f−1)/2, impose the necessary no-exit condition that all odd primes dividing p+1 are 1 mod4. Can both rows miss with both cosets of W attaining the bound and at least one negative prime of M? On equality the divisors of W are already packed as tightly as the count allows. If a proper divisor block attains the full two-coset bound, every remaining prime occurrence must stabilize its residue set under multiplication. Explore whether the determinant forces a shared nonsquare or an exit from a different factor under these assumptions. The p=2617 control is excluded by p+1. Try f=71 with the same A and λ first, forcing the square factor 3 and replacing 7 in W by a prime in its residue class only if compatible with all arithmetic conditions. Stop any universal strengthening at one certified prime, give the actual other exit, and do not expand a successful sample. Seek a pointwise transfer using the surviving restrictions. The original universal existence implication remains open. No new publication, paid run, or full Lean check.

**14:07 Pacific. The proposed strengthening fails.** Keeping the same f=71, replace 7 in W by the prime 101963≡7 mod71. This yields p=39153721 prime, p+1=2·19576861 with the odd factor prime and 1 mod4. The two cosets are unchanged and tight. Both rows miss. M=2²·3·11·37·142297, with 11 and 142297 negative. The gcd of N and M is 12. The other exit (7,227) has H=397. The exact replay in dyadic_fibers.py verifies the factorizations, both misses and fractions. Thus equality and even negative factors on both sides do not force an exit at this label or a common negative. Stop that assertion.

**Next step, no additional sample search.** For f=71, A=5 and λ=6 we have v₂(M)=2. The factor 3 divides M with log₂3=16 mod35. Write each prime occurrence of M/12 as ±2^d. A miss requires every signed subproduct with negative sign to have circular log magnitude between 3 and 13, inclusive. Indeed the reserved factors 2²·3 supply log offsets [−2,2] and ±16+[−2,2], covering exactly the other magnitudes. Conversely this condition suffices for the M miss. The residual product is positive with log 15. Determine the largest possible number of nonidentity occurrences in such a list containing negatives, the possible equality lists, and whether each list forces a different label by an actual prime factor or a congruence for p. Prove boundedness or give a repeatable nonidentity class before enumerating. A list of residues alone cannot force the corresponding least representatives as divisors. Compare with the 11 and 23 restrictions above and the common-factor transfer. The two certified controls stop any argument relying just on saturation of N. The task is still to obtain an exit guarantee from p alone, with the same start and legal rule.

### 14:35 Pacific. Sharp joint restrictions at 71 and a strict exit at 135

**Scope.** Keep the original slope-1,2 construction from duality.md under “Original slopes and a seed independent of the target”. Fix the branch f=71, A=v₂(N₇₁)=5, −p=2^±6 mod71, both rows missing, and at least one negative prime in M₇₁. Thus p≡57 mod256 and p≡7 or 61 mod71. In this section positive and negative refer to the sign in ±2^d mod71, where d is taken modulo 35. Multiplicities count. These branch hypotheses do not hold for every p.

**The N row.** Write N₇₁=32W. The factor 3|W has log 16. A negative prime x exists in W. The preceding two-point bound makes the divisor residues exactly {1,3,x,3x}. Every further prime must stabilize this set. A nontrivial stabilizer would have order two (dividing 4 and 70), giving negative residues −1 and −3, incompatible with W≡p/128. Therefore

    V=(p+71)/384=rZ,   r a single prime ≡59 or 7 mod71 for p≡7 or 61 respectively,
    every prime in Z ≡1 mod71.

These supports do miss, by direct calculation. In particular p≡4 or 7 mod9. If both tests at 3 also miss, p≡±1 mod5 by H=5. The negative choice puts 5 in V, impossible, so p≡1 mod5. Also p≡9 mod16 makes both N₂₃/6 and M₂₃/6 even. The earlier two-hole classification at 23 then forbids a nonsquare in either shifted number on simultaneous misses. In particular the earlier double-negative branch at 11 and 23 does not apply here.

**A sharp bound on the M row.** Write X=M₇₁/12=568V−105. Its total residue is 37=2^15. Let m be the number of negative occurrences in X (positive even number), k the number of positive nonidentity occurrences. Then

    k + m/2 ≤ 10.

Proof. A signed selection from X with negative sign must have log in E=±{3,…,13}. This is necessary and sufficient for a miss since 2²·3 contributes precisely the complementary offsets to reach −1. The complement of E meets every class modulo 5 and 7. Thus E contains no coset of a nontrivial subgroup of the additive group modulo 35. In particular nonidentity entries cannot repeat indefinitely. More explicitly, a negative of log order d repeated d times gives negative sign and zero log (d odd). A positive of log order d>1 repeated (d−1)/2 times spans its subgroup by signed choices, forbidden after translating by a negative.

Reserve two negatives. Pair the other negatives arbitrarily. Each pair with logs a,b offers zero and ±(a±b), with a nonzero choice available since both logs are nonzero. Each positive nonidentity entry similarly contributes zero and a nonzero opposite pair. Let C be the sumset of these choices. For a reserved log u we have C±u⊂E. Every intermediate sumset therefore has trivial period. Each added block strictly increases the size, by at least two by symmetry in the odd group. The overlap |E∩(E+j)| for j=1,…,17 is

    20,18,16,14,12,11,10,9,9,9,9,11,13,15,17,19,19.

As 2u≠0, |C|≤20, hence ≤19 by oddness. Thus 1+2(k+(m−2)/2)≤19 as claimed.

At equality there are nine increments. They must be equal up to sign. Otherwise place an unequal pair first. Their sums already contain 0,±x,±y. If both x+y and x−y lie there, x=±2y or y=±2x and the two relations force order 5, filling a forbidden coset. Otherwise there are at least seven sums, exceeding the allowed growth. Hence C is a 19-term symmetric progression with step h. Checking |u|=3,…,13 and |h|=1,…,17 gives only (9,17) for C±u⊂E. Any negative can be reserved, so all negative logs are ±9 and all positive nonidentity logs ±18. Equivalently for g=56=−2⁹ of order 70 the active factors are g,g⁻¹,g²,g⁻², residues 56,52,12,6. If j and l count 56 and 12, then j+2l=5 by total log 15. Conversely every such list misses. Its signed g-exponents fill [−20,20] since m≥2. Including the powers of 2 and 3 extends this to [−34,34], missing exactly −1. There are 24 weighted equality lists. The unique list maximizing k+m has 20 entries, five 56 and fifteen 52. Sharpness here concerns residue lists. Actual simultaneous primes at equality below are conditional.

This counting proof also applies to any analogous odd log group with two reserved negatives where the allowed set E contains no nontrivial coset. Replace 19 by the largest odd integer at most max_{u in E}|(E−u)∩(E+u)|, provided zero is forbidden. This is a restriction on misses and does not force a suitable shift.

**Endpoint obstruction.** At weighted equality the ordinary divisors of M₇₁ have g-exponents in [−21,13], since 2=g⁴, 3=g^(−6). The target −p=g^±24 is absent. Thus no f≡−p mod284 divides 71p+1. The odd divisors of p+71 also fail by the N list above, as do the divisors of 285. This excludes three of the four earlier tests at index 71.

**Unconditional positive transfer.** On the whole input congruences p≡57 mod256, 1 mod5, 7 mod71, set U=(p+135)/4544, so N₁₃₅=1136U. The following formulas use only p. The last column gives H=cU.

    p mod27    U mod135    c
       13         59       4
       16         29       64
       22        104       20164
       25         74       322624

In each row c|1136² and Q=(4cU+1)/135 is integral. Start at (143,Q+8) and subtract 8(1,1). This uses prime 2, shared because both N and H are even at the target and the move preserves this divisibility. It strictly decreases the error to zero. At the start N₀=1136U+2 has valuation one at 2. For c=4 or 20164, Q≡7 mod32 gives 8|H₀. Otherwise Q≡23 mod32, H₀=4D with D odd, and

    1136·135 H₀−143c N₀=C=2272(1+135·143)−286c.

If H₀|N₀² then D|(C/64)². For c=64 the odd part is 3·228359 with 228359 prime ≡1 mod13, so D mod13 is 1,3 or 9, whereas 143|16D+1 requires 4. For c=322624 the odd part is 3·53·67·71, all squares mod11, whereas 143|16D+1 requires 2 mod11. This verifies the nonzero start even for the two rows where 71 is not guaranteed to be shared. For p≡4,7 mod27 the corresponding U classes 14,119 permit no H=hU^i with h|1136² and i∈{0,1,2}.

**Limits of that transfer.** For p≡7 mod71 with w=p mod27 equal to 4 or 7, or p≡61 mod71 with w any of 4,7,13,16,22,25, all 24 weighted equality lists are compatible with simultaneous N and M misses through 135 under Dickson's conjecture. No primality of a tuple is asserted. For each list take L the product with the indicated multiplicities of the fixed primes 71503,72077,71549,71411 representing 6,12,52,56. Prescribe the progression p=a+Pz by the CRT in m71_lift.py. The 70 forms are p, (p+1)/2, V, X/L, and both shifted numbers at each of the 33 labels through 135 other than 71 after division by content. All are positive, primitive and pairwise nonproportional. For primes dividing P choose z=0, and every prime outside P exceeds 70. These facts and all divisor tests replay on 192 progressions. With the forms prime, X/L≡1 mod71, V has the prescribed class, and (p+1)/2 is a prime 1 mod4. For every other row write the shifted number as n(u+vz). The label divides v, and all h(u+vz)^i with h|n² and i=0,1,2 miss. This shows why the local equality cannot on its own justify an early-label transfer.

With the stronger Schinzel hypothesis H the remaining endpoint at index 71 can be excluded too. The script additionally checks B=3^j·5·19 with 1≤j≤3, B|P, B|(a²+284), gcd((a²+284)/B,P)=1. The extra polynomial ((a+Pz)²+284)/B has negative discriminant and is primitive. Primes outside P exceed 72, so the enlarged set is admissible. If the polynomial is prime, a divisor of p²+284 in the class −p modulo 284 would give such a divisor of B, taking the complement if necessary since p is a unit mod284. The finite check excludes this. This last exclusion requires the additional hypothesis.

On every constructed progression, independently of either conjecture, f=139,Q=32103 gives H=1115579 dividing N. Start at (139+4H,32103+4H) and take the slope-one move using this prime H. The initial H₀ is divisible by 53 and N₀ is not, by the progression. This exit is deliberately arranged, not a consequence of the equality list alone.

### 14:36 Pacific. Exact limits on a fixed label over the full progressions

Here the inputs are all sufficiently large primes on each whole reduced progression p≡a mod L, L=256·27·5·71=2453760, with p≡57 mod256, w mod27, 1 mod5, and x mod71. This does not assume the sparse factor patterns at 71. The eight remaining classes mean x=7,w=4 or 7, or x=61 and any of the six w above.

**Unconditional.** On any of the eight remaining classes no single pair of rational functions of p works for every sufficiently large prime. There is no bound on the labels in this statement. On the other four classes the templates above with f=135 work. In fact the only additional templates up to swapping have H=71U² for w=13 and H=18176U² for w=16, both with x=7. There is no fixed pair even on those four.

The polynomial argument under “Why four types exhaust polynomial endpoint formulas” applies on an unbounded set of primes. Integer-valued rational functions there are polynomials by division and decay of the remainder. Swap on an unbounded subsequence to make f<p. Then f is constant or linear and H divides N² as a polynomial. If both labels vary, H would be a positive constant times N², impossible at the real root of linear f. With a fixed label, write the corresponding shifted number as nz, n its content on the progression. For either fixed f or fixed Q this n is the gcd of the intercept with B=L/4. It is also the gcd over all large primes in the progression. At primes dividing L vary the step to attain the minimum valuation, and at primes outside L avoid the one possible root on the units. These choices use Dirichlet on reduced progressions. Hence H=h z^i with integer h|n² and i=0,1,2 (use M² for Q). For fixed Q swap if necessary to remove i=2.

* For constant H try H|B² and all f≡3 mod4 dividing 4H+1 with H|((a+f)/4)².
* For fixed f and i=1,2, f must divide L. Indeed p^i has to be constant modulo f since n,h are units there. At a prime outside L, the unit group has more than two elements. At a prime dividing both L and f, comparison of a and a+L in higher prime powers gives valuation exactly that in L for the difference of either powers. Then check all h|n².
* For Q fixed and i=1, Q|n+h and n|B. All such divisors are included.

The exhaustive scan m71_uniform.py and two independent audits agree, including a cross-check with the older formula enumeration. This excludes a single formula on each full progression, not piecewise rules or formulas on refined progressions.

**Allow arbitrary companions.** For a fixed Q with M=nz the prime-pair hypothesis of Dickson can force p,z both prime. The two linear forms are admissible by the same content argument as below, with gcd(Q,n)=1. Each h z^i has constant residue mod Q, so this would require one of the uniform templates. For a fixed f the residual z may vary mod f, which needs a separate argument.

Fix f and let n=gcd((a+f)/4,B), g=gcd(f,L), z=(p+f)/(4n). Then gcd(f,n)=1. For p>f only units w′ mod f arise, satisfying w′≡a/(4n) mod g. Each such w′ can be realized with z and p prime under Dickson. Indeed z varies with step B/n, whose gcd with f is g. Restrict the step index to one class modulo f/g. At primes dividing f both z and p are fixed units, at primes dividing L but not f the p form is a unit and z is primitive. Else at most two residues are excluded at an odd prime. The forms have positive slopes and are nonproportional. Thus a necessary condition under Dickson, sufficient unconditionally, is that for every w′ some h|n² and i=0,1,2 satisfy 4h(w′)^i≡−1 mod f.

The constant case was eliminated above. For every n|B and odd g|L coprime to n, first count the options h,i passing modulo g, calling this count T. In f=g t, the following product over exact prime powers dividing t must be at most T.

    ∏_{r^e || t, r|L} r^e  ·  ∏_{r^e || t, r∤L} φ(r^e)/2.

Indeed each option has at most one lift of the specified root at an old prime and at most two unit roots at a new prime, by the linear or quadratic congruence. Old primes may occur in t only if their full power in L is already in g. All new primes are ≥7 and ≤2T+1. This is a finite search with no numerical label cutoff. m71_single.py leaves seven to nine candidates per class before checking the actual unit residues. Only 135 survives, and only on the four classes already solved. Two independent reviews reproduced this. The Dickson exclusion is for each separate fixed label. It does not supply simultaneous misses of an arbitrary menu.

**Decision.** Stop requiring one fixed label for a whole remaining class. Three reviews agreed on the main obstruction and the original moves. No dissent. No full argument for arbitrary p or final Lean theorem yet. No paid run or publication.

Local replay from this directory with assertions enabled

    for s in m71_shape m71_transfer m71_lift m71_uniform m71_single; do nice -n 10 python3 "$s.py" | cmp - "$s.log" || break; done

**Next lemma and falsification test.** On the x=7 branch the two remaining progressions have U=(6V+1)/71 with V=rZ from the N₇₁ miss. Prove or refute a bounded-complexity condition for an N₁₃₅ miss without assuming U prime. Write each unit modulo 135 as ±2^j with j mod36. With U≡−2^8 or −2^4 respectively at w=4,7, test each divisor D|U by all H=2^k·71^b·D^i·(U/D)^j with 0≤k≤8, b,i,j∈{0,1,2}. They divide N₁₃₅². Preliminary calculation suggests at most six prime occurrences outside ±1 mod135 on a miss. Check the full exponent range and repeated −1 separately. Prove the bound or stop at the first legal residue-list obstruction. The practical implication to pursue is a different label derived from one of those prime occurrences, allowing its value to grow. In particular M₇₁/12=568V−105 and 6V+1=71U give 3X=284·71U−599. Thus gcd(X,U) divides 599. At weighted equality the prime 599 is 31 mod71, excluded from X, so the gcd is one. Use this determinant rather than assuming shared factors. Do not count other successes as evidence. The universal gap is still a guaranteed exit at some label from p alone.

### 15:09 Pacific, 15 December. Sharp six-factor test at 135

Continue the 14:36 test with x=7, w=4 or 7, simultaneously missing the ordinary rows at 71, N₁₃₅=1136U and U≡−2^h mod135 for h=8 or 4 respectively. The ordinary test always means H|N² with fQ=4H+1. The F1 ratio −1 alone on N is different. No changes to the legal moves or the seed in duality.md under “Original slopes and a seed independent of the target”.

**Exact criterion.** Use signs and exponents ±2^j in the 72 units mod135, −17≤j≤18. Apply all 2^k·71^b·D^i·(U/D)^j from the question to each D|U. The allowed intervals for the exponent of D on a miss, with endpoints included, are

    h=8     + [−1,5]     − [3,9]
    h=4     + [−3,5]     − [−1,7].

Indeed for a divisor of U², the forbidden exponents after adjoining 2^k·71^b are [−16,−8] for + and [−10,−2] or [14,22] for − modulo 36. The 72-unit replay includes every exponent in the question. For the prime occurrences in U let P be the sum of positive exponents, D₀ the sum of absolute values of negative exponents, and m the least absolute exponent of a negative-sign entry. Such an entry exists. Multiplying separately in each exponent direction, the prefix divisors cannot wrap, since each added exponent is also in the displayed range. Thus (P,D₀) is at most (9,1) or (7,3), with P−D₀=h.

Under these interval bounds a miss is equivalent to

    m ≥ max(2D₀−1, 2P−13).

In fact all exponents of U² divisors are between −2D₀ and 2P, avoiding both forbidden copies for +. Both extremes use only even multiplicities. The extreme negative-sign exponents are exactly −2D₀+m and 2P−m, by changing one multiplicity by one with minimal cost. Each must be in [−1,13], since the extreme range is within [−6,18]. This proves both implications. Each nonzero occurrence costs at least one, and the chosen entry costs m, giving at most P+D₀−max(0,m−1)≤6 occurrences outside ±1. For h=8, m≥3 so −1 cannot appear. For h=4 a −1 forces D₀=0 and P=4. Repetition causes no further restriction apart from total sign parity.

**Sharp examples, unconditional.** The residue lists of length six after removing ±1 are exactly two for h=8 and eight for h=4 (u135.log). Both branches have certified prime examples. Take U=137⁵r with r=79777 or 4733437. Then p=4544U−135 equals 17495197890075668281 or 1038048773646616213561. In each, V=(p+71)/384 and X/11=(71p+1)/528 are prime. All three complete divisor-square supports miss. These witnesses are local. They have strict legal exits (791,1051) → (3,263) using 197 and (363,407) → (7,51) using 89, both slope one. Neither establishes a long prefix of misses.

### 15:09 Pacific. Using a large residual divisor as a label factor

Set (R,C₀,d)=(U,4544,135) or (V,384,71) on either progression above. Write R=n r, C=C₀ n so p=Cr−d. No primality of r is required. The following two obstructions allow arbitrary positive multipliers and both orientations. They do not exclude a label computed from r without being divisible by r.

**First label.** If the ordinary N_d row misses and r>4K² with K=8d²(C+1)², then r divides neither f nor its swap j at any exit. In particular this excludes every divisor r≫R^(4/5) with sufficiently large implied constant. Write f=rt, Y=N_f²/H and fj=p²+4Y. Put l=(4Y+d²)/r, a positive integer by this identity. Then

    jt=C²r−2Cd+l,     (lr−d²)(rtQ−1)=((C+t)r−d)²,
    (ltQ−(C+t)²)(rtQ−1)=(dtQ−C−t)².

If t≤4C² then tQ≤2(C+t)² by the middle equation and lr−d²≥r/2 (use the slightly sharper (Cr+tr−d)²≤(C+t)²r² and r>4d² to absorb the +1). The right square divided by tQ is ≤2d²tQ+2(C+t)² < r−1. Thus t(dQ−1)=C. This gives p+d=f(dQ−1), so f|N_d since f is odd, and H₀=N_d/f yields the excluded hit at d.

If t>4C² then l≤1+2(C+t)²/(tQ)≤1+t, so jt=C²r−2Cd+l gives j<r/2. Define λ=(j+d²Q−2d)/r=lQ−2C−t, integral and positive. Thus Q>r/(2d²). The swapped equation (lr−d²)(jQ−1)=(Cr+j−d)² gives lj≤8d²(C+1)²=K. Eliminate Q to get

    (ljλ−C²d²)(lr−d²)=(l(j−d)+Cd²)².

The square divided by l is at most 2l(j²+d²)+2C²d⁴ < 4K²−d², forcing zero. Now j<d, l(d−j)=Cd² and d²H_j=(d−j)N_j. But d∤(d−j)(p+j) for every j=3,7,…,d−4 on both progressions (full residue check). This disposes of the other orientation. These are identities of an assumed exit used to rule out the restricted label, not an existence proof.

**Second label, whole residual.** For each of the two progressions, the number of inputs R≤X admitting any exit with Q=aR for any multiplier a is at most exp(O(√log X)), hence X^o(1). This counts integers even before primality or simultaneous miss conditions. It does not show that the much thinner simultaneous-miss subset has many elements outside this exceptional set.

**Proof, including large proper divisors.** More generally let Q=ar and retain C=C₀n. Orient f<p by swapping. Put b=aY, x=f, y=Cr. The exact equation is

    C(x+y−d)²=4Y(a xy−C).

Here b>p/r=C−d/r by (p+f)²≥4pf, hence b≥C when r>d. Handle b=C separately. For b>C set T=4b/C−2. If T≤4C² the parameter bound below is immediate. Otherwise repeatedly order x≤y and reflect y to z=Tx+2d−y=((x−d)²+4Y)/y. When z<x, replace (x,y) by (z,x). This is only an auxiliary descent on a necessary equation. These exchanges are not graph moves.

At step k denominators divide D=C^k, all entries are positive, and each descent reduces the maximum by a factor >T−1. Thus ((T−1)/C)^k ≤ C₀X and the process stops, with k=O(log(2X)/log T). At the minimum x, both neighbors y,z are ≥x. Evaluating the quadratic at x gives

    (T−2)x²+4dx ≤ d²+4Y.

Hence ax²≪C. The smaller neighbor v is at most 2((x−d)²+4Y)/(Tx+2d)≪C/(ax)≪CD. The constants may depend on C₀,d. If axv=C then x+v=d. Such a pair must be integral. Indeed in reduced common denominator k₀ write x=h/k₀, v=i/k₀, h+i=d k₀. Each prime of k₀ divides neither h nor i. Since T=4Y k₀²/(hi)−2, the recurrence from this pair in either direction preserves nonintegrality at that prime: after scaling by k₀ the two entries are opposite nonzero residues and T≡−2. This contradicts the original integral pair. For integral x,v one has xv Q=p+d, so xv has precisely the 2-part of C₀. For d=71 this is impossible since 128>71. For d=135 the only pair is 64,71, implying Q=U≡1 mod4, also impossible.

Therefore axv−C≥1/D². The conic gives Y≪C³D⁴, and a≪CD². Combining b≪C⁴D⁶ with the bound on k yields

    log b ≪ log C + √(log C · log(2X)).

For fixed n,a,Y count the remaining integer solutions by s=x+y, z=y−x:

    ((b−C)s+Cd)² − b(b−C)z² = C[b d²+4Y(b−C)] = L > 0.

Group the two integer coordinates on the left by their residues modulo L. Within a class the quotient of two positive numbers A+z√(b(b−C)) has integral coefficients and norm one by rationalization. For nonsquare radicand, distinct values are separated by a factor at least two by the integer half-trace. For square radicand use ordinary factorization of L. Thus O(L² log(2XbC)) solutions suffice, and each determines R. For n=1 the count over all b>C and a|b has the asserted bound. For any n≤X^o(1) the same argument summed over n gives X^o(1) inputs in the hyperbolic case.

**Parabolic exception.** For b=C put m=(p−f)/2. Then m²=df−Y. When n=1, for U the only possible odd a|4544 with aU≡3 mod4 is 71, giving Y=64, impossible mod 3. For V, a=1,3 give Y=384,128, impossible mod 71. V need not be constant mod4 across a progression, so both were checked. For variable n the equation (m+d)²=d C₀ R−Y gives at most O(√X) choices per n,a. This yields at most X^(1/2+o(1)) inputs including the parabolic case for n≤X^o(1).

**Review and decision.** Independent checks agreed on the sharp six-factor test and the two different large-label obstructions. Two reviewers confirmed the rational descent, the finite exceptions and the whole-factor count. A temporary extra factor C on Y in a proposed parabolic formula was corrected by direct expansion. No remaining dissent. Stop requiring either whole residual as a label factor. The six-occurrence bound controls residues, not the sizes of the primes. No implication from sparseness to an unrestricted hit is established. No external run, publication or final Lean claim.

Replay from this directory, assertions enabled

    for s in u135 u135_labels; do nice -n 10 python3 "$s.py" | cmp - "$s.log" || break; done

**Next lemma and stopping test.** Resolve b=C on the actual simultaneous misses for proper divisors. This remaining case is a constructive test from p alone. Write B=Y/4 | N_d, Q=N_d/B≡3 mod4 and H_d=(dQ−1)/4. It requires B H_d=g², equivalently 4g²=dN_d−B. Conversely if the square test passes, choose f=p+2d−8g or p+2d+8g positive. Then m²=df−4B and H_f|N_f² by the conic, giving an actual exit. Test the two complete residue-list criteria at 71 and 135 against this square condition, including repeated ±1. First decide whether this transfer is possible at all, and whether it is forced, using the two certified six-factor examples as negative or positive controls with all B|N_d, both d. Stop any necessity claim on one complete failure. If a square is possible but not forced, exploit the factorization of dN_d−B and its complementary N_d/B rather than extending a sample. The universal gap is still a guaranteed successful label from an arbitrary p. The fixed seed of duality.md remains conditional on that implication.

### 15:11 Pacific. The proposed square test is not necessary

Both six-factor examples disprove necessity, including taking either d. In each case all 2 eligible B at 71 and all 12 at 135 fail. The positive control p=24727993, d=135, B=57776, Q=107 gives both f=24612711 and 24843815. It is a control of the identity only, without the branch hypotheses. Replay with

    nice -n 10 python3 u135_square.py | cmp - u135_square.log

**Why merely increasing the small offset cannot work.** Allow δ=QY−p to vary over all positive integers. It is positive at every hit since (p+f)²=4Y(fQ−1)>0 and (p+f)²≥4pf. The exact condition is

    QY=p+δ,      g²=δ(p+δ)−Y=Y(δQ−1),     Q≡3 mod4.
    f=p+2δ±2g.

Here g is twice the g of the preceding square test when δ=d. Both f are positive by their product p²+4Y, and both are 3 mod4 since g²≡(δ+1)² mod4. Expanding recovers H_f Y=N_f². Conversely g=|f−p−2δ|/2. This is an equivalent parametrization with a useful size obstruction. For 1≤D≤X at most (XD)^(1/2) X^o(1) inputs p≤X can have ANY such exit with δ≤D. Indeed write Y=s u², δQ−1=s v² with s squarefree. Then suv=g≤√(2XD). There are O(√(XD) log²(2X)) such triples by summing the reciprocal product. Each allows only τ(sv²+1)=X^o(1) choices of δ, which fix Q and p. Thus any cutoff δ≤p^(1−ε) misses almost all primes on each full reduced progression by the prime number theorem in fixed progressions. This does not imply the same on the sparse simultaneous misses.

**Next live question.** Do not continue a search for small δ. Seek a constructive square using a large δ and the exact residue condition on a *proper* factor of Q. For an odd prime r|R, if δ≡d mod r then r|QY. This is equivalent to Q or Y carrying r, and r|Y implies r|N_f. For a prime r>d(d²+1)(C/4)² the 03:46 proof excludes r|N_f only in the smaller orientation, so account for the swapped case when r|Y. In fact Y|N_f² and Y|N_j², so both orientations retain r and that proof applies. Hence this transfer requires r|Q. The new whole-factor result explains why this is too restrictive for prime U or V. Instead test δ shifted by multiples of a *smaller* divisor b of R, so Q may factor as bL while r=R/b is unrestricted. Start with b=137 in the two sharp controls, where 137⁵|U. To test necessity for these inputs without enumerating every L, try first a constructive choice L=3 or 7, then allow L|4·71·(U/b) and Q≡3. Test all divisors of M_Q² by exact residues, and stop this prescription on one full miss. Distinguish failure of a proposed restricted lift from failure of arbitrary Q. More importantly the prime U case still needs an exit independent of any proper factor of U. No argument yet guarantees a successful label on the original path for every p.

### 16:45 Pacific, 15 December. The proper-factor lift and the prime residual case

**Resolution of the 15:11 test.** The choice Q=137L, L=3,7 or L|284(U/137), Q≡3 mod4, fails at the first sharp example p=17495197890075668281. All 12 labels miss. More strongly, among the 48 admissible Q dividing N₇₁N₁₃₅, only Q=3 works. In particular none sharing any factor with UV works. Indeed U=137⁵·79777, V=45560411172072053, these three primes are 1 mod4, and the list is exactly Q=3a or 71a with a|UV. u135_joint.py verifies every prime factor of each M, then every residue of H|M². This tests all companions f, not all multipliers of 137. The second sharp example p=1038048773646616213561 has exactly L=7 in the proposed menu. Its legal step is (183695,971) → (183683,959) by 3, slope one. H=44037999=3⁴·543679. No new graph moves in this round.

**A sufficient transfer and an obstruction for repeated factors.** If U=t²r with Q=71r≡3 mod4 and v=8t, then p=v²Q−135. For every proposed f, H=(fQ−1)/4 is coprime to 4f, so

    H|N_f²   iff   H | (v²−f(135−f))².

This follows by multiplying 4N_f by f modulo H. At f=15, H|64t²−1800 is enough. A certified example with the three misses N₇₁,M₇₁,N₁₃₅ has t=104875026211, r=149. The strict step (158699,169263) → (15,10579) uses H=39671 as the move prime. An attempted shortcut with Q=135+16t has the wrong sign in the factorization and is discarded.

For t=9859 this same Q rule fails for every eligible r. Indeed 4M_Q=(vQ−1)²+(16t−135)Q with 16t−135=397². Each odd prime z|M_Q other than 397 has (z/Q)=(−Q/z)=1. At 397, vQ≡1 implies (−Q/397)=(−270/397)=1. If 2|M_Q then Q≡7 mod8. Thus all factors have positive symbol while the target −1/4 has negative symbol. The examples r=4229129 and 41335649 verify both w branches with the three misses, and have earlier f=3 exits. This does not exclude a different proper factor.

**An exit independent of splitting U.** At either p≡676921 or 1767481 mod D=2453760, put c=p mod13. For c=1 the fixed pair (4679,157559) works because 443040|N₄₆₇₉ and H=184304640 divides its square. For c=6,5,8,11,2,7 respectively put Z=(p+39)/160 and h=2,5,8,20,32,50. Then f=39, H=hZ and Q=(4H+1)/39 work. Indeed N₃₉=40Z, h|1600 and 39|4hZ+1. The original 48 m71_lift progressions for x=7 all had c=1, so also have this fixed exit independent of any primality hypothesis. Through D·13⁴ the four uniform rational templates from 14:36 additionally cover c₂=152 mod169, c₄=25132,28142 mod28561 and c₄=23728 for w=7 only. No assertion beyond this template list. u135_thirteen.py checks all these and strict predecessors obtained by adding 4 times the least prime of the constant H or the coefficient h to each label. For linear H=hz, N_f=Cz, put F=f+4r. Any non-strict predecessor would have H₀ dividing [r(C(fF+1)−Fh)]² by eliminating z. The replay rules out every such divisor.

**Consequence of a 39 miss.** Necessarily c∈{3,4,9,10,12}, and every prime of Z and W=(39p+1)/80 lies in the positive Jacobi kernel mod39. For N₃₉ the signed products of the forced 40 already fill this kernel and the target has negative sign. For M₃₉ the forced 20 fills it except for 25. A negative occurrence in W would have to be −25=14, and all positive occurrences would be 1 since multiplying 14 by any such occurrence must still give 14. This is impossible as 14²=1 but W≡20. Conversely all-positive factors give both misses. Since W≡2 mod3, some prime r|W is 2 mod3 and nonsquare mod13. It is a square mod p by reciprocity. This is a forced factor even for prime U,V.

**Why this forced prime need not be usable.** Apply the 04:16 large-prime criterion with d=39 and w=20W/r. If its size threshold holds, an exit retaining r in any denominator needs f|w with f≡−p mod156. Every divisor of w has positive sign mod39, unlike −p. Thus retention is impossible. For Z the analogous 03:46 test with u=40Z/r needs 39|(ur+t)², t|u². Since 39 is squarefree and −1 has negative sign, this is impossible for all-positive factors as well. Neither restriction assumes earlier rows have all missed.

A certified simultaneous example is

    p=20680340677133881,  U=4551131310989, V=53855053846703,
    Z=129252129232087, W=10081666080102767,
    M₇₁=492·746089526461639, (p+1)/2=10340170338566941.

None of these six residual primes can divide any denominator of any exit. Both ordinary sides at 39 and 71 and N₁₃₅ miss. At N₇₁ the t list is 16,1152, at N₁₃₅ it is 71. The last retention condition for F=d+4t implies F|u(p−d) by multiplication by 4t, and each fails. One must keep u here since 135 shares 3 with 96. At M₇₁ no divisor of 492 has the required residue. The verifier checks the sizes. For R=(p+1)/2 prime orient f<p. Then N<R. If R|M, write Q=1+2Rc. Hence H=N+R(fc−1)/2 and Y=N²/H≡N mod R. For Y=N+aR with a>0 this gives Y|a² since R∤Y. Thus a>R, contradicting Y≤N²<R². For a=0, H=N requires f|2R and f≡3 mod4, impossible since R≡1. Any retained R would divide NM. This proves the sixth exclusion. The example has the strict exit (95,123) → (3,31) using 23. It does not meet a full prefix of misses. The separate bounded search in u135_prefix.py gave no nine-prime control and has no logical weight.

**Conditional test with the full prefix.** u135_retained.py refines the construction in m71_lift.py with p≡3 mod13, 1 mod223, 4 mod419,431,4679. The optional extra residue argument leaves the old replay unchanged. Compared to the old list add (p+4679)/136320, M₂₂₃/994, M₇₉₁/18744. Each of the 48 resulting lists consists of 73 primitive positive pairwise nonproportional linear forms. The intercepts are units mod P, which includes all primes through 73, so they are admissible. The finite checks are unconditional. Under Dickson these give arbitrarily large primes missing both sides through 135, N₄₆₇₉ and M₂₂₃,M₇₉₁, while the intentionally constructed 139 exit still works. These are the ordinary tests only.

In that conditional construction none of the following ten residual primes can divide any denominator for sufficiently large inputs: the five stripped N factors at d=3,39,71,135,4679, the four stripped M factors at 3,39,71,135 and (p+1)/2. The N contents are 1,40,96,1136,34080 respectively. The M contents are 1,20,12L,4 where L denotes the fixed frontier product used in m71_lift. The same two retention criteria apply as all thresholds are fixed per list. No prime-tuple conjecture is used to claim an actual prime witness here.

**Review.** Independent checks agreed on the 137 failure. The positive 13 formulas and proper-square obstruction were separately replayed. The conditional construction was revised after the first one was seen to force the 4679 exit. The pointwise implication does not follow from a prime-density bound or a conditional obstruction. No remaining dissent on dropping mandatory residual retention. No paid or external actions.

Local replay from this directory with assertions enabled

    for s in m71_lift u135_joint u135_norm u135_thirteen u135_retained u135_pair; do nice -n 10 python3 "$s.py" | cmp - "$s.log" || break; done

**Next live lemma and stopping test.** Free the large residuals. A concrete remaining route is to preserve only 71, which has negative sign at p, on the original Q grid. Q=223+284i, M_Q=71(2C+ip), C=1784U−53. At i=2 write B=(1582U−47)/3 so M₇₉₁=1704B and 791C−2676B=1. Both individual tests hit on the three saved controls (u135_pair.py), but the conditional result rules out using just those two to justify the whole grid. Do not extend the fixed menu. For arbitrary i, put A=2C+ip, Q=223+284i. Then 284A=pQ+1. For 71|M the exact requirement is some H|71²A², 4H≡−1 mod Q. By swapping one may require 71|H. Try using only one copy, H=71h with h|A². This gives 284h≡−1 mod Q and h/A≡−1 mod Q, an opposite pair among divisors of A. The outstanding test is whether requiring this single copy loses genuine 71-grid exits when i varies. At a hit with no such reduction the opposite divisors of 71A must use the 71 factor asymmetrically. Derive an exact obstruction to switching them via the identity 284A−pQ=1 and the two orientations. First falsify the single-copy implication at fixed Q=223 or 791 using the saved prime controls and the full two support sets. Stop a fixed-Q claim at the first certified miss with an unrestricted hit. Then use variable i, or discard the restriction. The main gap remains an unconditional successful exit from p, not the path after an exit is known. The 71 grid is sufficient only. No final universal theorem is ready for Lean.

### 16:46 Pacific. Fixed-Q stopping test resolved

The unrestricted tests at both Q hit on all three inputs. Yet after stripping one 71 occurrence from M before the signed-ratio test, Q=223 fails on p=20680340677133881 and 1038048773646616213561. At Q=791 it fails on p=17495197890075668281 with 640 residues out of 672. See u135_pair.py and .log. Stop the fixed-Q reduction. In all six cases 71 occurs once in M. In general “single copy” above reserves one copy for H but allows h divisible by further copies from A².

**Exact next test, variable i.** For Q=223+284i we may swap to ensure 71|H as 71|M and HH′=M². Then f=135+284j and

    N=71B,  B=16U+j,    M=71A,  A=QB−h,
    H=71h,  h=106+135i+223j+284ij.

The unrestricted condition is h|71B². The stripped condition is h|B², equivalently h|A². Thus asymmetry occurs exactly when the other prime powers pass and v₇₁(h)=2v₇₁(B)+1. Then v₇₁(A)=v₇₁(B), and the swapped H′ is coprime to 71. Both labels must be allowed to vary. For a stripped hit both orientations satisfy 71|H and the stripped condition, so choose f<p and exhaust 0≤j<(p−135)/284. For each j test all h|B² with 284h+1 divisible by f; the induced Q is automatically 223 mod284. To disprove the reduction it suffices to find one unrestricted grid witness at any i,j and an empty complete stripped enumeration. Try the small prime members of the two base progressions starting at 676921 and 1767481, record which of the local misses actually hold, and stop immediately on a certified separation. If none at small size seek a proof by descent or a targeted congruence obstruction rather than counting successes. Do not assume that every prime has an unrestricted 71-grid hit.

### 16:55 Pacific. Variable 71 obstruction and the two large cases

**Stopping test met.** At p=5584441 in the first progression, exactly one 71-grid exit exists up to swapping. It is f=419, Q=74063, i=260, j=1. Here N=1396215, H=7758099, h=109269 and B=19665. The divisor h divides 71B² but not B². The swapped f is 74429551999 with H′ prime to 71. The strict original move (703,74347) → (419,74063) using r=71, slope 1 takes error 3566401 to zero. Denominators are (1396215,18608784110,577431832932493686). Direct exhaustion of 19664 labels and 1008380 divisors of B² finds no stripped exit. Both ordinary sides miss at 3,71,135,223,791 and hit at 39. All factors of M₇₁ have positive sign. Thus this refutes the two-progression reduction only. It leaves the additional negative-sign hypothesis open.

**Complete second enumeration.** Reduce H/N=a/c. Then H=s a², N=sac for integral s since H|N². Use the smaller orientation, p/4<N<p/2 (otherwise 4/p≤4/(p+1)+4/[p(3p+1)], impossible). Thus c<p and gcd(c,f)=1. Set b=Qc−a=(ap+c)/f. Then M=sab, Qc=a+b, H′=sb² and the denominators are sac,sbc,psab. The three letters a,b,c are pairwise coprime. Conversely for coprime a,c and p/4<sac<p/2 put f=4sac−p. The test f|ap+c implies f|4sa²+1 by multiplying by c and cancelling c. This recovers Q and a hit. In particular the common factor s need not be squarefree.

For 71|M there are three disjoint tests. First 71|s, precisely the stripped case (71|H and 71H|N² in the orientation carrying 71). Next 71∤s and 71|a. Last 71∤sa and 71|b, implying a≡10c mod71. In this last case check 71f|ap+c even if 71|f. grid71.c exhausts both orders of a,c using the smaller one first and every admissible s. For 5584441 the three counts were 1008380, 995826, 1728300. Only case two hits at (s,a,c)=(19,639,115). The direct h enumeration and independent reviews agree.

**A second failed shortcut.** At 50842681 and 71835961 both sides at 71 miss, M₇₁ has a negative prime and N₁₃₅ misses. The complete stripped c lists are [3] and [2,2,5,14,55,511]. Swapping preserves c. Even requiring M₁₃₅ to miss as at 71835961 does not rescue c=1. Neither input misses both sides at 39. Drop this shortcut.

**Two p-only divisor tests.** Orient with 71|a, writing a=t=71u. Then b≡10c mod71. Every such hit satisfies

    s=(p+1/Q)(1/t+1/b)/(4c),    r=4sbc−p=(bp+c)/t>0.

For fixed coprime b,c with c<p and b≡10c mod71 this is equivalent to

    r | (bp+c)/71,    r≡−p mod 4bc.

Indeed set t=(bp+c)/r and s=(p+r)/(4bc). Then 4sbtc=p(t+b)+c, so c|t+b, Q=(t+b)/c and 4sbt=pQ+1. Thus Q≡3 mod4, f=4stc−p=(tp+c)/b>0 and H=st². A legal last step is from (f+284,Q+284) using 71, stopping there if already successful. Require 71∤s only when specifically seeking an asymmetric exit.

Assume M₂₂₃,M₇₉₁ both miss. For 71|t, every exit with s≥p/256 is given by exactly one of the following two parameter pairs. They also suffice without the two misses.

    (b,c)=(10,1)   r | (10p+1)/71,    r≡39 mod40
    (b,c)=(1,64)   r | (p+64)/71,     r≡199 mod256.

Proof. Outside those pairs 1/(tc)+1/(bc)<1/65. For c≥2, bc≥121 use 1/142+1/121. For bc≤120, c≥2 the coprime list is (9,8),(8,15),(2,57),(1,64) by reducing b mod71. In the first three t≥223c−b≥1775, bc≥72. For c=1 outside b=10, b≥81. If t=71 then Q=223+284i forces b=152+284i. Values 152 and 720 are excluded by hypothesis, 436 by Q≡7 mod8 when b even. Thus b≥1004. If t≥142 and b=81, then t≥426 since Q≠223. Otherwise t≥142 and b≥152. Each bound gives s<(p+1/223)/260<p/256. Conversely either displayed pair gives s>p/256. This statement covers all asymmetric hits but does not classify stripped hits with 71∤ab. At 44844601 the first test gives r=559. At 1102415161 the second gives r=199. Both tests fail at 5584441 and 71835961 despite actual exits. Do not assume existence of a large s.

**Sharp transfer, conditional on an asymmetric exit.** Some odd prime ℓ|s has (ℓ/p)=−1. Indeed (s/Q)=−1 by 4st²≡−1 mod Q. For odd primes z|s, (z/p)=(−Q/z)=(z/Q), and 2|s forces Q≡7 mod8. Thus (s/p)=−1. This gives a stripped hit at ℓ≠71 with the very same denominators, and a last step of size 4ℓ. The following bounds apply to ℓ for this representation, not the smallest ℓ across all hits.

    ℓ ≤ (1359p+1)/53960,
    ℓ ≤ (18399p+1)/735560  if N₁₃₅ misses.

For (b,c) other than (10,1), bc≥20 by inspection of c<20. Hence s≤(p+1/223)(1/71+1/20)/4<p/40. Otherwise Q=71u+10, s=(pQ+1)/(2840u). Since Q≡7 mod8 and Q≡−1 mod5, u≡19 mod40. This proves the first bound by monotonicity. For u=19, 19|10p+1 forces 19|(p+135)/4544. Then H=16·71·19² works at f=135. If s is even or divisible by 3 then ℓ≤s/2 since 2,3 are squares. Otherwise p≡9 mod16 forces Q≡15 mod16, so u≡19 mod80. Modulo 3, 40ts=p(t+10)+1 forces u≡1 mod3 when 3∤s. Thus u≡19 mod240 and u≥259 under the miss. Equality holds with s prime at p=834955321,1135404601 for u=19 and p=1413479309881,2266846599481 for u=259. The latter pair also meets the negative M₇₁ and both 71-miss requirements. No assertion of equality under a full prefix. This does not force ℓ<71 or produce an initial exit.

**Local replay** with assertions on, in this directory

    nice -n 10 cc -O3 -Wno-nullability-completeness grid71.c -o /tmp/esc_grid71
    nice -n 10 /tmp/esc_grid71 5584441 50842681 71835961 | cmp - grid71.log
    nice -n 10 python3 grid71_check.py | cmp - grid71_check.log

**Review and next live implication.** Agreement on keeping both asymmetric orientations, no dissent. Retain the original seed and slopes from duality.md. Avoid trying to force a witness to retain a specific prime from M₇₁. The open pointwise question is whether the negative sign in M₇₁, with both 71 misses and N₁₃₅ miss on the two progressions, forces a stripped exit whenever an asymmetric exit exists. The two divisor tests cannot decide this. Next exploit the exact failure condition for stripping. A stripped solution with the smaller orientation N=71kac is equivalent to coprime a,c with c<p and a divisor f of ap+c in (0,p) satisfying f≡−p mod 284ac. In particular for each reduced a/c with ac<p/142, test the *least positive* representative f₀ and all lifts through p−1. Falsify any least-representative-only reduction first on the saved complete lists (compare f with 284ac), and discard it at the first failure. If it fails, instead exploit that every nonzero lift index is <p/(284ac) and necessarily ac<p/284. Seek a complementary divisor argument interchanging a and c or bounding the minimal lift without assuming a winning row. Stop a proposed identity on the first exact counterexample. Even a proof of stripping would still need existence of some exit. No full theorem for Lean and no external action.

### 16:56 Pacific. Least representative check

All seven stripped exits in the two smaller positive controls have index zero. At the previously saved 712267321 with both 71 misses, negative sign in M₇₁ and N₁₃₅ miss, (a,c)=(1808,1) gives f₀=431815, step 513472. Remainders of ap+c at the first three labels are 328064,656964,0. Thus replacing a particular exit by the least label at the same (a,c) is false even here. Complete enumeration gives four other exits of index zero, so this does not disprove existence after changing (a,c). The check is in grid71_check.py. To regenerate the extra log use

    nice -n 10 sed 's/for(int type=0;type<3;type++)scan(p,type);/scan(p,0);/' grid71.c >/tmp/esc_grid71_strip.c
    nice -n 10 cc -O3 -Wno-nullability-completeness /tmp/esc_grid71_strip.c -o /tmp/esc_grid71_strip
    nice -n 10 /tmp/esc_grid71_strip 712267321 | cmp - grid71_strip.log

**Next exact lemma.** At a stripped hit f/(284ac)=p/(284bc)+1/(284ab), b≥a in the smaller orientation. Thus positive index forces 284bc≤p+c/a. Conversely bc<p/284 forces positive index. Use this intersection with ac≤bc and the exact identity 284kab−1=pQ (s=71k) to test whether one can change a,c and force a strictly smaller index. Do not keep s fixed without a proof. Test preservation of k first on the five complete exits at 712267321. Stop any proposed descent at the first input on which its hypotheses hold but no allowed smaller index exists. For existence independent of an old exit, the essential gap is forcing a divisor f of ap+c in the required class at any index, or an alternative unrestricted asymmetric exit.

The k-preservation test already fails. The index-two hit has k=1390. The index-zero values are 9,16,6,4. All five are the full stripped list up to swapping and swapping cannot lower the index since b≥a. The next step must allow k to change. A precise candidate is a smaller-index exit with k′ a proper divisor of k. Here k′=9,16,6,4 all fail to divide 1390, so discard divisibility too. Instead test whether a nonzero minimal index can force an asymmetric exit via the complementary divisor r| (bp+c)/71 with b≡10c mod71, permitting b,c to change. First check if there is even an asymmetric exit at 712267321 and whether it can keep c=1. This is a necessary control for any conversion of a positive-index solution, not a premise that such a conversion suffices for universal existence.

### 17:11 Pacific. Six-class comparison and correction at 39

**Previous live control resolved.** At 712267321 all three grid cases were exhausted. There are two asymmetric c=1 hits up to swapping, one in either orientation relative to f<p. They have (f,Q)=(150087,5392247) and (2111,2861021315567). Both are checked in mordell_sign.py. Thus retaining c alone survives this control. The input is 241 mod840, outside the six families, so a conversion here would not settle any of their remaining cases. Do not require a preliminary 71-grid exit.

**Correction.** The earlier F=39 reduction incorrectly used 260|N₃₁ or M₃₁ where only 130 is forced. The corrected 130R argument in the 03:46 round's preceding section uses p square mod31 from F=39. This preserves the two progressions 241,1081 mod1560. See first39.py including a negative control without that hypothesis. The old log still matches. In the N₃₁ branch with p≡8 mod13 and p≡4 mod5 the miss criterion is exact. Every prime of R=(p+31)/520 must lie in G={1,5,25} mod31. Indeed for each divisor x of R test all h x^i(R/x)^j with h|130², i,j=0,1,2. The only possible x mod31 are G for R mod31 in G, and there are none for R outside G. Conversely multiplying the h by elements of G does not enlarge their residue set because 5 has order three. The prime 1132088329 misses the four paired rows at 3,7,11,31 and hits at (15,1139). The base rational catalogue already covers it.

**Coverage table and exact scope.** See mordell.html, mordell_hybrid.log, mordell_residual.json and the query script mordell_witness.py. This uses the seven identities of duality.md under “The seven possibilities” and the existing families.py. For primes in the six unit square classes mod840, let L=840·11·13·17·19. Use a recipe when its step divides at least one of L, 840·23, 840·31, 840·47. No restriction on applying further methods outside this catalogue. The four flags in the log mean neither, exit only, other only, both. Families 2,5,6,7 give a controller exit, since for 4ABD=pQ+1, A+B=CQ one can take f=4BCD−p, H=B²D, N=BCD, since fQ=4B²D+1. Families 1,3,4 give the other shape, two multiples of p. They count for the fraction equation only. Original-slope reachability of a known ordinary hit is the seed result in duality.md at “Original slopes and a seed independent of the target”.

For each class fix p mod840. The four blocks on the remaining primes are independent by CRT. Within a block enumerate all seven recipe congruences, union by solution shape, then convolve the two-bit flags by OR across blocks. There are 34560·22·30·46=1049241600 reduced classes per row. No prime divisor of the joint modulus belongs to the six classes. The precise unresolved condition for the catalogue is membership in baseMiss modulo L AND membership in all three extraMiss lists modulo their respective primes in the JSON for the input row. Projections in the HTML are necessary conditions only.

| p mod840 | exit only | other only | both | neither |
|---:|---:|---:|---:|---:|
|1|6013566|3624179|1016968957|22634898|
|121|5224895|443118|1031206050|12367537|
|169|3213925|6237660|1026424520|13365495|
|289|2329600|2859675|1034364725|9687600|
|361|4794400|3861117|1027134723|13451360|
|529|421200|1950975|1033812225|13057200|

This is a finite verification of sufficient congruences for infinitely many inputs. Uncovered means this menu misses. Of 6295449600 classes, 84564090 escape the menu including all 49183200 squares. For 289 and 529 the base block misses precisely its square classes. In either class a nonsquare at 11,13,17 or 19 suffices for a decomposition. Limiting to ordinary exits, possible nonsquare exceptions for 289 are residue 5 at 17 and 2,10 at 19, and for 529 only 10 at 19. The Lean family proofs cover each recipe under its hypotheses. The counts are computational, independently checked both by inclusion–exclusion with families.entries and (for the base exit flag) direct divisor arithmetic. No inference from a density to a universal guarantee.

**Additional unconditional tests, outside the count.** In every class use both sides at 3,7 and 15. Also at 121 use N19 and M59, at 169 and 289 both 11 and M31, at 361 M19 and M47, at 529 both 11, both 31 and M47. Each listed test succeeds iff W has a prime factor of Jacobi symbol −1 mod q. For q=15 see the argument below. For the listed prime labels and W=gZ use g=gcd(W,210) fixed by the class. Its primes are squares. The target −1/4 is nonsquare. For any nonsquare r|Z test h r^i(Z/r)^j where h|g² and i,j=0,1,2. At N labels h r alone works, at M use Z≡1/(4g) and the finite residue check. Shared prime factors of r and Z/r pose no problem. Also at 121 a nonsquare factor of N47 suffices for some exit. With g=42 only 10,19 could escape h r. Multiplication by a nonidentity square and its square would give three distinct residues. Two negative factors would let one multiply either by the other's square, escaping the holes. Thus p≡35,43 mod47 on an exceptional miss, solved by (59,239) or (239,59) with H=3525 and 705|N. These two repairs were already counted. All six families admit true misses of the listed union, e.g. 6052489 in family 289, which has (26663,19) outside it. The six pairs of positive and negative controls and exact alternate exits are in mordell_sign.log. Their proofs are finite, no Dickson hypothesis.

**Limit and review.** A fixed finite list of pairs cannot close even one class. Pin p to a unit square at every prime dividing those H values, compatible with the class. CRT and Dirichlet supply infinitely many such primes. If r odd divides a successful H, reciprocity gives (r/f)=(−f/r)=(p/r)=1. If 2|H then f≡7 mod8. Thus (H/f)=1 contradicts 4H≡−1 mod f. This argument concerns fixed pairs. With one fixed label and arbitrary factorization, every reduced progression instead has some primes giving hits, by adjoining a fresh prime r≡−1/4 mod label and requiring r|W. Simultaneous primality of stripped forms used in other rounds remains conditional. The two independent reviews agreed on the counts and scope. The 31 divisibility flaw was corrected before accepting the earlier result.

**Next pointwise lemma.** Focus on the 289 family with nonsquare at 23 after the base menu misses, so all four primes 11,13,17,19 are squares, p mod23 is 5 or 14, and p is square at 31 and 47 if the extra blocks also miss. A miss at N23 forces exactly one nonidentity occurrence in (p+23)/24, of residue 5 or 14 respectively, by the two-hole argument above. Consequently p≡1 mod16 and p≡1 or 7 mod9. Can that singleton together with the 3,7,11,31 constraints force an exit without requiring another negative factor at 11? First falsify the implied simultaneous-miss exclusion on these exact hypotheses. Use the complete CRT list, include mixed steps dividing 840·23·q with q in 11,13,17,19 as a filter, then stop at the first certified simultaneous miss or a complete empty set. Do not infer a general proof from an empty bounded prime search. For a true survivor, change to a variable label constructed from the exceptional prime. The entirely square subfamilies need their own proof.

Local replay from erdos-straus/research-2026-12-15, assertions enabled

    nice -n 10 cc -O3 -Wno-nullability-completeness grid71.c -o /tmp/esc_grid71
    nice -n 10 /tmp/esc_grid71 712267321 | cmp - grid71_full.log
    nice -n 10 python3 first39.py | cmp - first39.log
    nice -n 10 python3 mordell_hybrid.py --compare --save | cmp - mordell_hybrid.log
    nice -n 10 python3 mordell_sign.py | cmp - mordell_sign.log
    nice -n 10 python3 mordell_report.py
    nice -n 10 python3 mordell_witness.py 1009 176401 6966961

### 17:13 Pacific. The 289 test fails, and a common exact row

**Stopping control.** The mixed moduli with q=11,13,17,19 leave respectively 432 and 336 base choices across the two cases p mod23=5,14. The first survivor of the stated sign tests, 1007563489, has a strict step (51,491) → (31,471) with 5. Here N₂₃=6·41981813. In fact on this whole branch, write N₂₃=6Zr with r the unique factor of negative sign, all factors of Z ≡1 mod23. For r>23·530·(6Z)² the earlier 03:46 retention criterion precludes r in any denominator of an ordinary exit. It requires t|(6Z)² with t≡−p/4, namely 16 or 8 mod23. Neither occurs among the residues of divisors of 36, unchanged by Z. The bound holds for this prime. Stop requiring retention.

The stronger test also misses at p=22547817889. This time both sides at 3,7,11,23,31 miss (N₃₁ has the complete square support from 20|N₃₁). Yet (15,3203) gives a strict ordinary exit. Replay with nice -n 10 python3 mordell_289.py | cmp - mordell_289.log. This witness is for that row list before adding 15.

**Common exact row.** For each of the six classes and either W=N₁₅ or M₁₅ write W=2Z. Here p≡1 or 4 mod15, so Z≡2 or 8 mod15. Target −1/4≡11 has Jacobi sign −1. Among the negative units {7,11,13,14}, testing H=h r for h|4 and r a negative prime factor of Z succeeds except for r≡7. Then Z/r has negative sign too and cannot be 7 mod15 since 7²≡4. Thus h(Z/r) works for some h|4. Conversely no divisor of W² has negative sign if all primes of W have positive sign. Equivalently, failure holds exactly when every prime factor is 1,2,4 or 8 mod15. This result uses the Jacobi sign, not membership in the subgroup of squares. The final sign controls and HTML include both sides at 15. Counts for the four rational catalogues do not change.

**New live implication.** Try coupling M₁₅ with the remaining 23 branch in family 289, allowing the exceptional factor to disappear. A useful common identity is 15N₂₃−M₁₅=86. If both 15 sides miss, any common odd factor is 43, which is negative mod15 and hence cannot occur. Also N₂₃ has only prime residues 1 and 5 or 14 after 6 is removed. Determine whether simultaneous failure at 15,23 plus the three paired tests at 3,7,11 and both sides at 31 is compatible with these restricted products, without assuming primality of the large factors. First check the exact 1536 surviving classes in mordell_289.py with the two extra 15 signs, keeping the old stopping controls. Stop any purported incompatibility at one certified simultaneous failure. If compatible, seek a moving label derived from the affine cofactors instead of requiring their largest primes to divide an exit. This is a single subfamily. The other classes and the all-square cases remain open.

### 17:14 Pacific. Simultaneous 15 failure is possible

The first joint stopping control in the added test is the certified prime 44952024049. It passes the mixed filter, and full divisor sets prove both sides miss at 3,7,11,15,23,31. Here (p+23)/24=1873001003 is prime and M₁₅=2³·607819·34667. Their indicated gcd with N₂₃ is exactly 2. The ordinary exit (5607,19) gives (11238007414,90097364277528214,9598251213995141189417). This stops the incompatibility claim. The log now includes joint15(). Do not simply extend the list. Next derive a variable divisor transfer from the affine pair: for p=24A−23 write M_Q=6AQ−(23Q−1)/4. For any prime factor v of A, choose Q via 23Q≡1 mod v only as a negative control since retaining the large prime can be impossible. Instead seek small divisors of (23Q−1)/4 shifted by 6Q modulo variable factors of A−1 or A+1, and use M_Q's complement. First prove the exact congruence for such a divisor to give H|M_Q² and 4H≡−1 mod Q, then compare the two controls 22547817889 and 44952024049. Stop any transfer requiring the same divisor to work on both residuals at the first gcd obstruction. The universal proof still requires an exit independent of any known solution.

### 17:25 Pacific. The two affine sources, an exact obstruction and a sharp bound

Use p=24A−23, p≡289 mod840 and p≡1 mod16 on the current branch. No move has changed. Write M=(pQ+1)/4 and B=(p+47)/4=6(A+1). The two divisibility tests for v are

    v|6(A−1) ⇒ [v|M iff 4v|Q+1],
    v|6(A+1) ⇒ [v|M iff 4v|47Q−1].

A common odd divisor of A−1 and A+1 is impossible. For h|G², G=gcd(M,lcm(6(A−1),6(A+1))), allow H=h(M/G)^i for i=0,1,2. This includes every smaller such choice of G. Swapping H with M²/H interchanges 0 and 2. At i=1, reduce h/G=x/y. Then xy|G, and 4H≡−1 mod Q iff Q|x+y. Conversely such a reduced pair gives a hit. This recovers the fixed-Q ratio test.

**Equivalence.** This entire menu succeeds iff N₄₇ does. For odd primes z|M, reciprocity gives (z/Q)=(−Q/z)=(z/p), with the same equality for 2 since then Q≡7 mod8. Every prime of the first source therefore has positive sign when dividing M. For the second source the sign is (z/47) by reciprocity, also valid for 2. If no negative prime divides B then h and M/G both have positive sign since 4M≡1 mod Q. But 4H≡−1 mod Q needs negative sign. Conversely 84|B on this branch. The divisors of 84² cover every square mod47 since 2 has order 23, 3=2^(−4), 7=2^12 and i−4j+12k covers [−8,16] with 0≤i≤4,0≤j≤2,0≤k≤1. For any negative prime r|B take H=rh with h|84² chosen to give 4H≡−1 mod47. This is an N₄₇ exit. Also H|M² by M=QN−H, so H|G². Thus even mixing both sources and taking a whole complement gains nothing. With N₄₇ missed, any successful H must use a negative prime occurrence in the complement and leave another available (even negative multiplicity in M). At 22547817889 every prime in both sources is positive. At 44952024049 the negatives are 73,281 and H=1022 gives (47,87). Stop the intact-complement route.

**Allow a genuine split.** Reduce H/M=b/a, so H=sb², M=sab, H′=sa², a+b=cQ. Write f=4sbc−p and denote the *swapped* label by d=4sac−p=(pa+c)/b. These are positive, a,b,c pairwise coprime. An exact p-only test for prescribed coprime a,c with c<p is

    d | pa+c,       d ≡ −p mod 4ac.

Indeed put b=(pa+c)/d and s=(p+d)/(4ac). Then 4sabc=p(a+b)+c implies c|a+b since gcd(c,p)=1. This recovers Q, both orientations, and an exit. At a|A−1 and a>1 put D=(p−1)/(4a), Q=4at−1, d=4an−1. Expanding bd=pa+c forces j=(t+n)/a integral by gcd(a,c)=1 and D=c(4tn−j)−n. Using tn≥t+n−1 and n≤t+n−1 gives D≥3a−4. Thus p≥12a²−16a+1. This is a necessary size test only.

**Sharp inequality at the plus source.** For p prime, p≡1 mod24 and p≡4 mod5, a|A+1, and d≠47, put D=(p+47)/(4a). Then

    2209D ≥ 16a−4356,     equivalently 2209(p+47) ≥ 64a²−17424a.

No condition f<p. The exception refers to the orientation with H′=sa². This constrains an existing split. It does not supply one.

Proof. D is a positive multiple of 6 so the conclusion is strict for a≤1100. For a≥1101 put 47Q=4at+1 and d=47+4an. Both t,n are positive, using d≠47. Expanding bd=pa+c gives

    j=(47t+n)/a integral,     47D=(4ct−47)n+cj,
    2209D=4acnj−4cn²−2209n+47cj.

In fact a(D+n)=c(t+nQ), so a|47t+n. Also 47b=a(4ct−47)+c implies Δ=4ct−47≥1, since a>11. Parity gives n≡cj mod2. Product cnj=1 or 3 is impossible. For (c,n,j)=(1,1,1),(3,1,1),(1,1,3) substitute 4aD=p+47 in the last identity. Modulo 5 no a gives p≡4 in these three cases. For (1,3,1) one gets 47D=12t−140, impossible mod6. Thus for n=1,2,3,4 the minimum possible k=cj is at least 5,2,3,2 respectively. The surplus above the claimed lower bound is at least

    (4nk−16)a+(47−4n²)k−2209n+4356.

This increases with k. Substitution gives strict positivity except at n=2,k=2, which can give equality only for c=2,j=1.

For n≥5, 2209D=47Δn+47cj ≥235Δ+47(n−5)+47 ≥20a−11098 using 47t+n≥a. This suffices strictly at a≥1686. For 1101≤a≤1685 only D=6 could avoid strictness. Then Δn+cj=282, whence n≤281, t≥18, ct≤25, so c=1 and aj≤1456 gives j=1. Now (4t−47)n=281 is impossible by primality. This removes the apparent lower cutoff entirely.

Equality at p=288285122419009, a=99751533, D=722508, t=2122373, b=36035638180009, s=361255, c=n=2, j=1. The swapped hit is (798012311,18017868965771) with a legal slope-one predecessor using prime 5. Here p≡289 mod840, N₂₃ and N₄₇ miss, but p is nonsquare mod31 and original f>p. Sharpness is for the displayed theorem only. Removing d≠47 fails already at p=4577449, a=17339, D=66, c=6, Q=281451075, s=11. Two independent reviewers confirmed the sharp bound, the orientation and the removal of the cutoff. All three reviews concurred on discarding the whole complement. No dissent. No universal proof ready for Lean.

**Falsification after splitting.** The always available a=2 yields exactly the second test of duality.md “Three residue classes of the same integer” with K=c. At 22547817889 use c=1,b=37,Q=39. At 44952024049 use c=3,b=313254523,Q=104418175. Both have strict slope-one steps in affine47.log. For the narrow branch including all the 17:14 paired misses plus N₄₇ and the four mixed modulus filters, p=67472783569 defeats both c=1 and 3. Its products are 2p+1=3·44981855713 and 2p+3=7·11²·31·5139413. The first successful odd c is 25, giving d=76111431,Q=71. Thus two small c values alone fail. A bounded scan of the prescribed branch below 428338310400 found no failure for unrestricted c. Its negative result carries no universal weight.

For a=2, c,d,Q are odd, d,Q≡7 mod8 and cdQ=2p+2d+c. Thus m=min(c,d,Q) satisfies m³−3m≤2p by division by cdQ. Enumerate the three possibilities via d|2p+c, s|(p+d)/8 or b|(pQ+1)/8. This is exhaustive since dQ=16s+1 and cQ=b+2. Independent check: 56sc=7p+7d≤7p+16s+1, so 40sc≤7p+1. One of s,c is at most floor(sqrt((7p+1)/40)), and small s lets us enumerate d|16s+1. Both checks exclude all a=2 exits at p=93688849 (caps 572 and 4049). This prime meets p≡289 mod840, p≡1 mod16, p≡5 mod23, both misses at 3,7,15,23 and the N₄₇ miss, yet (71,11) succeeds. It falls outside the base square restrictions at 13 and 31 and does not refute the narrower implication.

Replay locally with assertions enabled

    for f in affine47 affine47_gap affine47_split; do nice -n 10 python3 "$f.py" | cmp - "$f.log" || break; done

**Next precise implication and stopping test.** Keep all the 289 restrictions in affine47_gap.py. Do not extend the bounded scan. Decide whether on these hypotheses some s≥1 forces a divisor d of 16s+1 with d≡8s−p mod16s. This is exactly the free-c test at a=2 since c=(p+d)/(8s) must be odd. For s≥1 any such proper d is unique in [1,16s], and d=16s+1 is impossible by its residue mod8. Use the earlier paired misses to constrain this residue on the quotient intervals where c is fixed. First examine whether a minimizing solution can be required to have a prime s, or s supported by primes of A−1 or A+1. Do not assume either restriction. Falsify using the exact three-side enumeration on the current controls and stop each simplification at its first certified separation. In particular s supported entirely on the two sources is already excluded by the sign argument on the N₄₇ miss, since H′=4s has negative sign. The remaining step is to force a new negative factor without assuming that a successful label exists. This is one subfamily only. Keep the general seed and the original two legal slopes in duality.md.

### 17:26 Pacific. Prime-s simplification stopped

At p=67472783569 the full three-side test gives exactly five distinct (b,c,s) for a=2, with s=337744475,12569475,26204,116701,8293115. Every s is composite. See the five final lines of affine47_split.log. Drop prime s. There is a paired phenomenon worth checking as a proof question: 71 occurs both as d and Q in different hits. For general q≡7 mod8 these two possibilities are independently equivalent to

    d=q:  s | (p+q)/8, 16s≡−1 mod q,  ((p+q)/8)/s odd;
    Q=q:  b | (pq+1)/8, b≡−2 mod q, b odd.

Their two source numbers have gcd dividing (q²−1)/8. Next test the implication from a hit of either kind to a hit of the other kind at some common q, first on the existing narrow-branch controls from affine47_gap.py, with all (d,Q) allowed and no increase to the bound. At the first separation discard mandatory common q. The paired criterion is useful only if the common divisor or a compatibility constraint can be forced from p before an exit is known. Directly target the union if not. The general existence gap is unchanged.

### 17:56 Pacific. A common label fails. Either ordinary orientation at 71

**Stopping test met.** On the exact 289 filters of affine47_gap.py, common2.py stops at the certified prime 152921187169. The complete a=2 list has 12 pairs and the d and Q sets are disjoint. The log gives all pairs. An independent check using odd c<20000 and then s≤floor((7p+1)/(56·20001−16)) for larger c recovered all 12. This second bound follows from 7d≤16s+1. All 13 prescribed ordinary misses and c=1,3 were checked. A strict local replay at r=5, t=1 goes from (91,33392571), error 484185265 and gcd 95, to (71,33392551), error zero. The replay uses a known exit. It is not the initialization argument.

For q≡7 mod8 put U=(p+q)/8 and V=(pq+1)/8. In either a=2 role the test on W=U,V is s|W with W/s odd and 16s≡−1 mod q. For V use b=V/s≡−2 mod q. If a successful s divides both U and V then the other label z=(16s+1)/q satisfies z≡q mod8s since 8s|q²−1. Both labels are ≤(16s+1)/7<8s, so z=q. For a pair x→q→y with s=(qx−1)/16,t=(qy−1)/16 integral, the local compatibility condition for some integer p is x+y≡2q mod 32g, g=gcd(s,t). Indeed U≡t mod2t and qU≡s+(q²−1)/8 mod2s. CRT gives s+t≡(q²−1)/8 mod2g. This does not supply either edge at a given prime. Three independent reviews supported dropping compulsory overlap, with no dissent.

**Return to the original exit test.** Keep the seed and the two legal slopes in duality.md. Releasing a=2 changes only a restriction on the witness. The following argument works on the larger branch p≡289 mod840, p≡1 mod16, p≠71. Write

    N₇₁=30X,  M₇₁=30Y,  X=(p+71)/120,  Y=71X−42.

On either side W=30Z we seek H|W² with H≡53 mod71. This produces the other label (4H+1)/71. For the M side use M=QN−H and gcd(Q,H)=1. In the cyclic group modulo 71 take logs to base −2. The target log is 33. Omit log zero from the prime occurrences of Z. All-even logs force a miss. With at least one odd log, there are exactly 45 missing multisets, of lengths 1,2,3,4 in counts 10,29,5,1. This is a finite group calculation, not a distribution assertion. Start with the 25 logs of divisors of 900 and adjoin {0,j,2j} for each occurrence, odd logs first and sorted within each parity. Stop when 33 occurs. Every surviving extension strictly increases the set, checked at every node, proving completeness by finite induction. Independent enumeration with multiplicative residues agreed. The log includes all exceptional multisets. All three saved controls succeed at N₇₁, while M₇₁ misses at 152921187169. No bound extension.

**Pointwise transfer.** For Y the total log is 58. With a negative prime (nonsquare modulo 71) only (21,37) and (21,21,16) can miss. Each fills 69 positions and misses precisely 53 as a residue. No exceptional multiset on either side contains log 28 (= log 5) or two copies of log 16 (= log 3). Thus if 5 or 9 divides Z, any negative prime suffices.

Suppose now p≡1 mod9, p nonsquare mod71, and Y contains a negative prime. Both X,Y are multiples of 3. X contains a negative prime since 120≡49 mod71. On a double miss the X possibilities are (21,16),(63,16),(21,21,16), giving p≡17,46,1 mod71 respectively. The last is square. The Y list reduces to (21,21,16). Each 3 occurs exactly once in X,Y, excluding p≡10,19 respectively mod27. Hence either an ordinary exit is forced or

    p≡1 mod27 and p≡17 or 46 mod71.

The two negative-factor hypotheses matter. A double miss with all-positive factors has not been eliminated. With p mod23 in {5,14} the four resulting whole progressions have representatives 15326929,3518209,8023969,20906209 mod24690960. The existing m71_uniform.scan gives no constant, N or M template on any of these four whole progressions. This check does not preclude a formula using extra restrictions or a case split.

**Next transfer and exact remaining test.** On the 17 side, N₅₅₁=14910 Z. On the 46 side, M₅₅₁=2130 Z. Write B for the indicated content, f=551=19·29, r=Z mod f. Let T={−(4h)⁻¹ mod f : h|B²}. Let D be the residues of all divisors of Z. Failure is exactly D·D disjoint from T. In particular 1,r,r² must avoid T. For N, 4Br is square mod19 by the earlier branch hypotheses. This reduces 252 possible unit residues to 95 after the intact test. For M, r=(4B)⁻¹ mod f is fixed. In either case every x∈D belongs to

    A(r)={x unit : x^i (r/x)^j avoids T for 0≤i,j≤2}.

The upper bounds on |A| are 130 and 306 respectively. In all 96 cases some 20^i r^j lies in T for 0≤i≤6 and 0≤j≤2. Therefore D cannot contain the order-seven subgroup generated by 20, since D=r/D and D·D would contain all three translates. Every prime occurrence z in Z with z⁴≠1 mod29 must strictly grow the divisor set when adjoined, or the prefix set would contain that subgroup by invariance. There are at most 129 or 305 such occurrences respectively. These are weak necessary bounds, not an exit.

**Next lemma and stopping test.** Decide if an ordinary 551 miss forces a much shorter list of prime occurrences outside the fourth roots mod29. For each r use A(r) and prefix sets P starting at {1}. Every P must satisfy (P ∪ r/P)² disjoint from T, where the square denotes pairwise products. First test whether five occurrences outside the fourth roots are impossible. At the first surviving five-term prefix check the completed list by adjoining r divided by its product. A successful completion as a missing multiset refutes only the group-level claim. Stop that simplification there. If impossible, transfer the resulting restriction back to X via X+4=497Z on the 17 side or to Y via Y+4p=71Z on the 46 side. Do not assume either negative factor, a successful label, or a bound on the number of prime factors in advance. No universal argument is ready for Lean.

Replay locally with assertions enabled

    for f in common2 row71_289; do nice -n 10 python3 "$f.py" | cmp - "$f.log" || break; done

**17:57 stopping test met immediately.** On the N side take r=2 with five copies of residue 7 and one 185. On the M side take r=430 with five copies of 45 and one 141. In each case the five repeated factors are outside the fourth roots mod29, and all eleven powers times each of the three complement powers avoid T. These are abstract residue lists, not primes p. Drop the five-term bound. Do not increase the cutoff.

**Current pointwise target.** Couple the 551 row to the opposite 167 row instead of collecting longer lists. The small determinant is (167·551−1)/4=23004=426·54. With Z as above the two exact identities are

    p≡17 mod71:  M₁₆₇=426V,   V=5845Z−54,   497Z=X+4.
    p≡46 mod71:  N₁₆₇=426V,   551V=5Z+54,   71Z=Y+4p.

Here Z is odd (p≡1 mod16), and p≡1 mod27 makes both 551 shifted numbers have exactly one 3, since 551≡11 mod27. Thus gcd(Z,V)=1 in both orientations. The short determinant does not yield a shared factor. Test whether the sparse 71 patterns force either ordinary row via congruences and divisors already forced in Z,V. First reduce the two five-term separating residues using the actual linear identities and all forced small-prime contents. Test at the level of compatible local congruences, not by enlarging the prime scan. At the first compatible double miss of the forced divisors discard a congruence-only contradiction for that orientation and identify which unrestricted cofactor the argument must control. A local example would not establish the 71 factorization, actual simultaneous failure or a prime counterexample. Keep the remaining 289 cases open. No change of seed, legal moves or universal status.

### 18:26 Pacific. Local obstruction at 167/551 and an unconditional exit for the entire Z ≡ 2 case

**Verdict.** The two forced-content tests can fail together in either orientation. The independent checks agreed on stopping that implication. All four local examples below have a different unconditional ordinary exit. Keep the original seed and slopes in duality.md, “Original slopes and a seed independent of the target”. No relaxation, universal proof or completed Lean theorem.

**A direct p-only rule.** If p≡1 mod24, p≡5 mod23 and p≡±3 mod29, set

    t=(p+87)/184,  d=87,  Q=(92t²+1)/87.

Here t is integral. Modulo 3 one has t≡1, and modulo 29 one has t≡±9. Hence 87 divides 92t²+1 and Q≡3 mod4. Now N=46t and H=23t², so N²/H=92. A legal initialization from p alone is (179,Q+92). Both N and M there are divisible by 23 because their terminal values are and the change is a multiple of 23. Stop if already solved, otherwise subtract 4·23(1,1) once. This proves a finite-time rule on both progressions with no exit search. At the certified primes 12241 and 8929 the initial errors are 113045 and 4301 and the endpoints are (87,4747) and (87,2539).

In the 17 orientation Z≡2 mod551 forces (p mod19,p mod29)=(17,3). Of the original residue classes from mordell_289.residues() with p≡1 mod9, all 54 having p≡17 mod19 satisfy p≡5 mod23. Thus the rule closes the entire Z≡2 subcase. Four fixed pairs had covered only 43 of these, leaving eleven with p≡9 mod13. The new formula does not require that 13 condition. The factor 13 in M₂₃ on those eleven gives all 11 square residues via divisors of 78² but by itself cannot guarantee a nonsquare prime.

**Why the forced-content shortcut failed.** On a 71 double miss with both negative factors as above, gcd(XY,ZV)=1. Indeed any common prime after removing 2,3 divides one of 480,39120,96,11856, from pairing the two 71 forms with the 551 and 167 forms. The only remaining candidates 5,13,19,163 cannot divide X/3 or Y/3 by their residues mod71. One must control factors outside these shared contents. The linear identities at 17:57 are exact but do not force such factors.

Local551 replay data use four choices of (p mod71,p mod23). After stripping forced factors, let the 551 cofactor Z have five copies of residue x and one y. These residues stand for factors, not necessarily primes of those sizes.

    pair       Z mod551    x    y     V mod167    alternative label
    (17,5)         2        7   185       113             87
    (17,14)      455       65   429       113            147
    (46,5)       430       45   141       113           1207
    (46,14)      430       45   141       113            147

The second row needs a different list since Z≡2 is incompatible with p≡14 mod23 under the earlier filters. The other two formulas used here are

    p=5833+175812j        ⇒ (d,Q)=(147,23+676j),
    p=509897+1168376j     ⇒ (d,Q)=(1207,7+16j),   j≥0.

For the former N=299(5+147j), H=169(5+147j). For the latter N=242(528+1207j), H=4(528+1207j). These apply only under their displayed stronger progressions. The first uses a lift modulo 49, the second modulo 121.

**Unconditional local check versus conditional realization.** local551.py constructs four arithmetic progressions by CRT. It fixes a prime u≡46 mod71 exactly once in Y and a prime v≡x mod551 exactly five times in Z. For the two orientations X/3 has residue 46 or 66, and Y/(3u) has residue 46 mod71. Strip the exact forced contents from both p+q and pq+1 for q=3,7,11,15,23,31,47,71,167,551 and from 2p+1,2p+3. Together with p these give 23 distinct nonproportional linear forms. All primes dividing the CRT modulus divide each reduced slope but no reduced intercept. All other primes exceed 23, so these forms have no local obstruction to simultaneous primality. For each W=Dw, testing every h w^i with h|D² and i=0,1,2 misses. The residual w mod q is constant since the reduced slope is divisible by the squarefree q. For the two c tests the residue is constant modulo 8c too, since the progression is a multiple of the cube of the base modulus and the forced contents here are 3,7 or 77. This proves local compatibility. Only **assuming Dickson’s conjecture** would we obtain infinitely many prime inputs simultaneously realizing all these exact ordinary misses, the 71 patterns and c=1,3 misses. This conditional statement concerns that restricted menu. The different exits above work regardless of Dickson.

**Coverage accounting.** Put G=1140450751440 from the previous 289 filters with p≡1 mod27 and 17 or 46 mod71. Do not treat these as observed prime counts. The 1536 reduced classes are an overestimate of the true sparse-factor branch. On a progression a mod G a sufficient fixed-pair test is H|gcd((a+d)/4,G/4)². Write H=g²/k, with g the product of the prime powers rounded up after halving exponents, so g|G/4 and k|rad(g). The smaller label is at most 2g and equals the representative of −a or −1/a mod4g. Check k≡−4g² modulo that label and verify the original divisibility. For the variable N test take d|G, n=gcd((a+d)/4,G/4), W=N=nw, H=h w^i with h|n², i=1 or 2. Since gcd(d,4n)=1, w mod d is fixed. For the variable M test use n=xy|G/4 with Q|x+y, 4n|aQ+1 and H=x²(M/n). These are positive certificates. The counts are disjoint in order of application.

    Set                               Start   Fixed   Variable   Sparse exclusions   Left
    Base classes                       1536     916        274             —           346
    17, refined by the 95 Z residues   7956    6744        857            56           299
    46, original modulus                768     484        137             0           147

The last two rows refine or restrict the first. Do not add the first row to the others. For the 17 refinement, of 6744 fixed hits 4212 were inherited, 2532 were additional. Of 857 variable hits 498 were inherited after fixed removal and 359 additional. The 56 exclusions force a disallowed factor of X/3 or Y/3. In both orientations, among p≡14 mod23 the only remaining p mod11 is 4. This accounts for 105 of the 299 and 45 of the 147. Independent review verified the positive tests, the conditional scope and the 87 formula. No dissent on keeping the other shifts available.

Replay from this directory with assertions enabled

    for f in local551 forced_289 variable_289; do nice -n 10 python3 "$f.py" | cmp - "$f.log" || break; done

**Next precise lemma and stopping test.** Keep the exact residual lists Y and W (46 subset) in variable_289.py. On the 14 mod23 side, p≡4 mod11 and p≡2 mod7 imply 77|2p+3. Consequently the c=3, a=2 test succeeds exactly when 2p+3 has a prime factor outside {1,5,7,11} mod24. Indeed the divisors of 77 give that whole subgroup, and multiplying an outside prime by one of them reaches 23 mod24. If all factors are inside, no divisor reaches 23. The gcd of 2p+3 with (p+23)/24 divides 43, and 43≡19 mod24, so a c=3 miss cannot use this common prime.

Focus first on the 34+15 classes with p≡9 mod13 and p≡14 mod23. The formula d=147 closes the lift p≡2 mod49 on all of them. Test whether the other six lifts force an ordinary endpoint via an extra factor of 7 in the contents, or via the c=3 criterion. Use the same fixed/variable certificates on the modulus multiplied by 7, excluding any newly impossible sparse valuations. First test the two actual 14 mod23 representatives in local551.py with the 49 condition released. At the first compatible missing lift, record the exact representative, the forced 7-adic condition and the uncontrolled cofactor of 2p+3. Stop the single-lift sufficiency claim there and seek a transfer using that cofactor before adding another modulus. This is a finite implication about progressions, not a search for more successful primes. Keep the other residue classes and the cases outside the two negative-factor hypotheses open.

**18:28 update. First stopping lifts found.** lift49.py on the two indicated representatives finds d=147 at 2 mod49 and (2539,87) at 9 mod49. The latter works across p≡1 mod4, 14 mod23 and 9 mod49 because H=7⁴·23 and 49·23|N. At 16 mod49 the first two unresolved representatives are

    102116456139889 mod 231511502542320   (17 side)
      5081766147649 mod   7983155260080   (46 side).

Both miss the fixed and variable menus. They are residue classes, not actual prime counterexamples. U=(2p+3)/77 has forced residue 1 mod24, 1 mod23, 3 mod7, and no forced prime divisor from the modulus. It could pass the c=3 obstruction as an intact factor. Stop the suggestion that adjoining just the 49 condition suffices. Replay with nice -n 10 python3 lift49.py | cmp - lift49.log.

**Exact next step.** Set A=(p+23)/24. On a c=3 miss, gcd(A,U)=1 since 48A−77U=43 and 43 is forbidden in U. For any ordinary hit with AU|H and H|N², first test the intact-source model H=h A^i U^j with i,j=1,2 and h coprime to AU. For i=j=2 this implies AU|N. For an exponent 1, AU|N does not follow from divisibility alone. Impose AU|N explicitly or prove a squarefree reduction, and keep those two cases distinct. Under AU|N write d=4kAU−p and 69Q=l AU+2p+49. Indeed 23Q≡1 mod A and 3Q≡2 mod U by dQ≡1, and (p+23)(2p+3)=1848AU. Check positivity of l for large p from 23∤2p+49. Expand

    276H/(AU) = 4kl AU + (8k−l)p + 196k − 1848.

Prove or refute a quantitative lower bound on h when H=h(AU)². If k,l are both small compared with p, reduction mod AU should force l=8k and 196k=1848, impossible. Obtain an explicit threshold and check all constants. Then seek a genuine split replacing A by its forced nonidentity prime r≡14 mod23 while retaining U. The obstruction matters only if it identifies which factors an exit must split. Do not promote the whole-source restriction to a condition on arbitrary exits. No new prime scan or modulus expansion.

**Elementary bound from the expansion.** The proposed threshold follows immediately in the i=j=2 case. Let T=AU, p>1848. Then T>p and T>2p+49 once p>1848 by T=(2p²+49p+69)/1848. Thus l≥1 because 2p+49 is not divisible by 23. Put E=(8k−l)p+196k−1848. If E=0 then 196k−1848 is a multiple of p, cannot vanish, and is greater than −p. Hence k≥(p+1848)/196. Otherwise E=4T(69h−kl), so (8p+196)max(k,l)+1848≥4T. Both alternatives imply

    max(k,l) ≥ (4T−1848)/(8p+196).

Also 276h=(4k−p/T)(l+(2p+49)/T)−69/T² > 3kl because 4k−p/T>3k and 3k(2p+49)T>69. Thus h>(4T−1848)/(92(8p+196)). This is a necessary size condition only. The next proof question is the split A=rC with r≡14 mod23 the unique nonidentity prime occurrence. For T'=rU and H=h(T')² the constant −1848 becomes −1848C. Establish how the bound changes when C grows, whether E=0 can then occur under the actual congruences, and whether a bounded h can be excluded or constructed. Stop that simplification upon proving the bound or finding the first compatible equality. Keep the search directed toward an actual exit.

**Split threshold also obtained.** Write T'=rU as above, p>1848. Then r≥37, T'>74p/77 and 1848C=77(p+23)/r<3p. Now l≡6 mod23 from 69Q=lT'+2p+49, T'≡14 mod23, and positivity gives l>−3, so l≥6. In E'=0 the number 196k−1848C is divisible by both 28 and p. It cannot be zero since 7∤A (p≡2 mod7). As it is greater than −3p it is at least 28p. This would force k≥p/7 and l≥8k+28. For E' nonzero, 4T'≤|E'|≤(8p+196)max(k,l)+1848C. Since T'≤T, in either case

    max(k,l) ≥ (4T'−1848C)/(8p+196),     h > max(k,l)/138.

The latter follows from 4k−p/T'>2k and the positive correction as above. Thus bounded h implies bounded r, by T'>2pr/77 and 1848C<3p. No assumption that r grows is justified.

**Next live implication, after the split.** For fixed r,k,l,h, set T'=r(2p+3)/77 and substitute C=(p+23)/(24r) into the split expansion. Both sides are affine in p. Decide whether their two coefficients can match identically, with r≡14 mod23 prime and k,l,h positive integers. If yes, check integrality of Q and exhibit the resulting uniform exit. If no, obtain an effective p bound in terms of h by bounding r,k,l as above. Test the identity algebraically before any computation. This concerns the squared-source construction alone. The unrestricted existence question stays open.

**Coefficient test resolved by evaluating at p=−3/2.** Multiply the E' identity by 2r and reduce modulo U, using 2p≡−3 and 1848rC=77(p+23). This gives

    U | r(368k+3l)−3311.

The right side is strictly positive since r≥37, so coefficient matching is impossible. Moreover put m=max(k,l). Since 4T'≤(8p+196)m+3p and T'>2pr/77, one gets r<116m for p>1848. Therefore U<371·116m² and p<(77/2)·371·116·(138h)². This proves the effective obstruction with no prime search.

**Open after this round.** Test the genuinely asymmetric split H=h r U² (one copy of the negative r, two of U), rather than the whole square. Here rU|N still holds because r is prime and r∤U. The same congruence modulo U survives after multiplying by 2r. Prove or refute a linear lower bound on h in terms of p; if it follows, stop the bounded-multiplier route. Then test dropping the requirement to retain all of U, e.g. replace U by a proper divisor and track exactly which step of the divisibility argument is lost. The purpose is to isolate a sufficient arithmetic choice, not to assume a preferred factorization of every exit.

**Asymmetric bound and precise remaining gap.** For H=h r U² the same calculation gives 276h/r>2kl and U<371r max(k,l)<371·138h. In particular h>(2p+3)/(77·371·138). The estimate r<116m above also holds when E'=0 by the large k bound and r≤A. Stop the bounded-multiplier route for the intact U. If B|U is proper and H=h r B², rB|N still holds and B divides r(368k+3l)−3311 for the corresponding k,l. But the lower bound on rB/p is now divided by U/B. Positivity no longer gives l≥6 and the useful bound on h can fail. This is the exact point to resume. Determine whether the l≤0 and near-cancellation cases can supply an explicit exit when choosing B from p alone. First derive necessary and sufficient divisibility conditions for l=0 or −1, using 69Q=l rB+2p+49 and Q≡3 mod4. Stop a case at a congruence contradiction, or verify a constructive sufficient family by the original N² mod H and legal moves. Do not assume that U has a proper divisor other than 1.

**Correction to the first candidates.** The two smallest cases are already excluded. l=0 would require 23|2p+49, false at p≡14 mod23. Since 69Q≡2p+49 mod12 and gcd(rB,12)=1, necessarily 12|l. Start instead with l=−12, the first admissible negative multiple, and use the c=3 miss to restrict B mod24. Decide if a constructive choice is forced or a further obstruction applies. This is the current open step.

### 15 December, 19:06 PST · A prime source that every ordinary exit must avoid

**The open negative step.** Keep the notation A=rC, U=(2p+3)/77, B|U,
r≡14 and C≡1 mod 23 on the branch above. Write l=−12t. Then

    23Q = 1+4rw,      w=4C−tB ≡ 16 (mod 23).

For t>0 positivity requires 1≤tB≤4C−16 and tB≡11 mod23. At t=1 this
requires B≡11 mod23, impossible for U prime since U≡1. If C=1, every
negative step is excluded. The least positive-l alternative with B=1
then has w=16. The following obstruction handles every w at once.

**Theorem, with a finite integer check.** Let r be a prime congruent to
14 mod 23 and p=24r−23. For every positive d,Q≡3 mod4 put
N=(p+d)/4, M=(pQ+1)/4 and H=(dQ−1)/4. If H|N² then r does not divide M.
In particular, no H=h r B² can work, even with arbitrary B and h.
There is no primality assumption on p. This theorem concerns C=1 only.

**Proof.** Suppose r|M. Then r≥37 and

    23Q=1+4rw,   w≡16 mod23,   w≥16,   Q>w,   gcd(w,Q)=1,
    M=rL,        L=6Q−w.

Since M=QN−H, the complementary divisor H'=M²/H is integral. Both
H and H' are −1/4 modulo Q because M≡1/4. Swapping H and H' gives
another ordinary endpoint with the same Q, since gcd(Q,H')=1.

If both contain r, H/r and H'/r are w modulo Q. Write them as w+iQ
and w+jQ with i,j≥0. A zero coefficient implies w|36 by their product
L², impossible for w≡16 mod23. Otherwise ij<36 and

    (36−ij)Q=(12+i+j)w.

Thus Q divides 12+i+j≤48, whereas Q≥103. This exhausts the shared case.

Otherwise swap so H=r²h, H'=(aQ−1)/4 with a≥3 congruent to 3 mod4.
Primality of r is used here. As 4rw≡−1 modQ, h=mQ−4w² for a positive
integer m. Expanding hH'=L² gives

    t=am−144,    tQ=4aw²+m−48w>0,    t(aQ−1)=4(aw−6)².

Thus t>0. Multiplying the middle equation by 23 gives 4w | t−23m.
Put z=(t−23m)/(4w) and k=mr−23w. Direct substitution gives

    rt=23aw−276−z,      rh=w+kQ,       23h=m+4kw,
    d=23+4rk,            N=r(6+k),     kt=3312w−(276+z)m.

Here k≥0 since w<Q. At k=0 one has h|36 from H|N², but h=w/r≡11
mod23, impossible. Hence k≥1. Since h/Q=4(6−w/Q)²/(a−1/Q)<54,

    m/w < 54/16 + 23/37 < 4,    so z>−23.

For z>0 we have 4kwz<kt<3312w, so z≤827. At z=0, m(a−23)=144,
hence m|36. Also mr=aw−12. Reducing after multiplication by m gives
14m²+12m−4≡14(m−16)²≡0 mod23. No divisor of 36 is 16 mod23.

For z nonzero let D=(6+k)²/h, a positive integer. This D is a local
quotient, unrelated to any earlier fixed-D hypothesis. The identity
kt=3312w−(276+z)m with t=23m+4wz gives the first two identities below
by multiplication by 23h=m+4kw. The third follows by taking 23 times
the first plus z times the second. For the fourth use mr=23w+k.

    mD=828−kz,          4wD=23k+276+z,
    tD=(138+z)²,        m(4rz+4D+529)=3312+23(138+z)²/D.

Enumerate −22≤z≤827 excluding zero. For each D|(138+z)² require
18D≡z mod23. Enumerate m dividing the last right hand side. Recover
k=(828−mD)/z, w=(23k+276+z)/(4D), r=(23w+k)/m. Of 29,664 triples,
280 give positive integral k, 28 also give integral w≡16 mod23, and
zero give an integral r≥37 congruent to 14 mod23. This is an exhaustive
finite contradiction, independent of the size of p. The checker is
Python. No Lean claim is made for this obstruction.

**Hand proof for the original narrower 289 branch.** If z<0, then
4w<23m and k<3312w, giving r<3335·23/4. If z>0 then k≤827 and
4kw<23h≤23(k+6)², hence w<5032 and r<117000. Under p≡289 mod840,
p≡4 mod11 and p≡9 mod13 one also has r≡13 mod35, 8 mod11, 10 mod13.
Together with 14 mod23 these give r≡27453 mod115115. The only possibility
below 117000 is divisible by 3. This proves the narrower case without
the enumeration.

**Checks and decision.** Three independent reviews agreed on abandoning
the small-w restriction. Two checked the stronger endgame, one via the
hand bound and the other via an independent enumeration with 16+12
surviving w rows and no admissible r. No dissent recorded. The changed
residue r≡2 mod23 gives a positive enumeration control at composite
r=117. Recursive Lucas certificates verify p,r,U prime for both lifts
below. Neither example assumes that all earlier factor tests have missed.

    p=11947882035227329   (27047,36059) → (3,9015)   step prime 6761
    p=232308153506086849  (363,407)     → (7,51)     step prime 89

Both use the original subtractive move of slope 1 from nonzero error.
These starts are reverse constructions verifying reachability for two
examples. They do not supply a universal initialization rule.

    nice -n 10 python3 split289.py | cmp - split289.log

**Next implication and stopping test.** Stop trying to retain r on C=1.
On the same two lifts, isolate the independent U-prime option. If U|M
then 3Q=2+wU, w≡7 mod12 since U≡1 mod24, and M=U(77Q−w)/8. For
an orientation U|H one has 2d=3+kU with k≡3 mod8. Split H,H' according
to the U valuations. Test for a forced exit or a bounded obstruction
using N=U(77+k)/8, first checking the shared case via the complementary
divisors. Stop at an identity giving a positive pair or an exhaustive
obstruction. If U must also be dropped, turn to factors outside rU.
This restriction is optional for a general exit. The C>1 case and a
guaranteed p-only start and successful legal exit remain open.

**Parallel coverage note.** Class121.lean proves a positive zero-error
endpoint and the three-term identity for all positive p≡121 mod840
nonsquare mod13. The theorem makes no primality assumption. Replay
with sh class121_lean.sh and see class121_lean.log. Class 121 still
has 11 base exceptions beyond simultaneous squares at 11,13,17,19.
The analogous extra base counts in order 1,121,169,289,361,529 are
402,11,99,0,104,0. Each family also has 12960 simultaneous-square
classes in this base count. See mordell.html and six_progress.py for
the exact overlapping extensions and six_certificate.py for witnesses.
These are congruence counts, not counts of unsolved primes. Some
constructions only give a solution with two multiples of p. None of
the six whole families is proved.

### 15 December, 19:10 PST · The second prime must also be avoided

**Theorem.** If U>60000 is prime, U≡25 mod48 and p=(77U−3)/2, then an
ordinary endpoint has U∤M. These are exactly the U congruences needed
here, with no primality condition on p or r. On the two lifts above,
77U=2p+3 and p≡1 mod48 imply U≡25 mod48.

Suppose U|M. Then 3Q=2+wU for positive w≡7 mod12 and
M=U(77Q−w)/8. As before H'=M²/H is complementary. If U divides both
then 8H/U=w+iQ and 8H'/U=w+jQ. The coefficients are nonnegative
since w<Q, and both are 3 mod8 from Q≡(w+2)/3 mod8. Thus i,j≥3.
Taking products gives ij<5929 and Q|154+i+j by gcd(Q,w)=1. This is
impossible since Q>140000 and i,j<1977.

Otherwise orient H=U²h and 4H'=aQ−1. Here a≥3 is 3 mod4. Define m by
16h=mQ−w² using 4U²h≡−1 and wU≡−2 modulo Q. Then

    (mQ−w²)(aQ−1)=(77Q−w)²,
    t=am−5929,    tQ=m+aw²−154w,    t(aQ−1)=(aw−77)².

If t=0 then aw=77 and the residue conditions force a=11,w=7,m=539.
But Q=(7U+2)/3≡11 mod16 and 539Q−49≡8 mod16, impossible. This
condition matters. At U=97 the same pair (11,227) works for p=3733.

Now t>0. Put z=(2t−3m)/w, integral after multiplication of the tQ
equation by 3. Put 2d=3+kU since U|N. Then k≥3 and k≡3 mod8. We have

    2k=Um−3w,   24h=m+kw,   N=U(77+k)/8,   64h | (77+k)²,
    Ut=3aw−462−z,          2kt=17787w−(462+z)m.

The first identity follows by expanding 4U²h=dQ−1 using wU=3Q−2.
If z>0 then 2t>wz gives k<17787. Consequently
w<3(k+154+5929/k)/8<7470 and U=(2k+3w)/m<60000.
If z<0 then w<3m. Since m/w<5929/(2w)+3/U<424 by the product
identity, z>−1300. Therefore 2k≤17787w+1300m and
U<17787·3+1300+9<60000. Finally if z=0 then m=2u,
u(2a−3)=5929 and aw=uU+154. The condition a≡3 mod4 leaves
(u,a)=(11,271) or (539,7). In both cases the two sides are 1 and
9 respectively modulo 12. This finishes the proof. Two independent
reviewers confirmed all cases without dissent. This is a hand proof.

**Consequence.** On the simultaneous prime branch we have proved
gcd(M,rU)=1 for every ordinary endpoint. Thus any last legal prime
step must use a prime outside rU. Earlier steps can still use them.
This excludes one family of constructions without proving an exit.

**Test of a replacement at Q=23.** Write M_23=78R with
R=(23p+1)/312=(23r−22)/13 on the narrower lifts. The residues
−1/(4h) for h|78² fill all 11 nonsquares modulo 23. A nonsquare
prime factor of R gives H equal to that prime times a suitable h.
Conversely square-only support of R precludes this row, since 2,3,13
are squares. The forced-factor suggestion already fails for

    p=30700313741155249, r=1279179739214803,
    U=797410746523513, R=2263164153995419.

All four are certified prime, R≡16 mod23. The legal move (455,603)
to (3,151) uses prime 113. This example refutes only a forced hit at
Q=23 under the displayed hypotheses. It does not meet a shift-3 miss.
Replay both proofs' arithmetic checks and controls with

    nice -n 10 python3 split289.py | cmp - split289.log

**Next live lemma.** For the same prime branch, an ordinary miss on
both sides at 3 forces every prime factor of 6r−5 and 18r−17 to be
1 mod3. Their difference after scaling is 2. Impose these conditions
before using R. Test whether all three intact factors 6r−5,18r−17,R
can be prime together with p,r,U on the 46 lift. First compare the six
linear forms modulo every prime dividing the slope and every prime
at most six. Stop at a local obstruction or a single certified example.
Admissibility by itself is not an existence theorem. If compatible,
use the first forced split on the remaining rows, in particular
N_7=2(3r−2) and M_7=2(21r−20), and test whether an actual negative
factor can be forced there. Do not infer that a finite collection of
prescribed labels suffices. The unconditional p-only successful exit is
still missing.

**Local test resolved, 19:10 PST.** The unstripped proposal fails at once.
On p=5081766147649+7983155260080j the exact forced content of M_3
is 49, and N_7/2 has forced content 11. Neither supplies a nonsquare
for the indicated shift. The eight forms

    p, r, U, R, N_3, M_3/49, N_7/22, M_7/2

are primitive, pairwise nonproportional and admissible. The replay
checks all indices at primes 2,3,5,7. For larger primes at most eight
indices are excluded by primitivity. The last five forms have square
residues at the respective shifts 23,3,3,7,7. Thus conditional on
Dickson's conjecture the joint misses are possible infinitely often.
Only the local test is unconditional. Stop expanding this fixed list.

**Next exact step.** Under the added hypothesis that R is prime, decide
whether any ordinary exit can have R|M, without fixing Q=23. From
23p+1=312R one gets Q=23+4kR and M=R(78+kp). Orient so R|H and
write 23d=1+4wR, giving N=R(78+w)/23. Check whether the complementary
split or the R² orientation forces a uniform construction or an
obstruction, including the zero coefficient cases. Stop at either
conclusion. Exclusion alone still leaves exits avoiding r,U,R. The
long-term target is a constructive choice from p alone.

### 15 December 19:17 PST · Exact classification at the prime from M_23

**Decision.** For positive p with 23p+1=312R, R prime, an ordinary
endpoint with R|M exists if and only if p≡7 or 20 mod23. In particular
none exists on either current lift, where p≡14 mod23. The 04:16
large-prime criterion already gives this answer above its size
threshold (here 12168). The calculation below removes the cutoff for
R|M. It does not remove that cutoff for a prime dividing N alone.

Use q=23, g=78, so qp+1=4gR. Then R≡16 mod23, R≥131. The relations
below also hold for general q≥3 congruent to 3 mod4, g positive
coprime to q, with R prime and Q=q+4Rk, k>0. Write
M=(pQ+1)/4, N=(p+d)/4, H=(dQ−1)/4 as before. Since H|N² iff H|M²,
the complementary divisor H'=M²/H gives a second orientation, with
4H'=aQ−1 and a≡3 mod4. See the complementary test in duality.md.

**First positions and shared case.** On the 23 row, R|M implies
Q=q+4Rk, k≥0, since gcd(p,4R)=1. For k=0, the only prime factors
of M are 2,3,13,R, all squares mod23. No H can give 4H≡−1.
For k>0 put L=M/R=(gQ−k)/q. If R divides H and H', write
H=Rsx², H'=Rsy², L=sxy, x≤y, gcd(x,y)=1. Then Q|x+y by reducing
H/M=x/y modulo Q. Put x+y=bQ. Since y≥Q/2 we get sx<2g/q. Now

    (g−qsbx)Q=k−qsx².

The coefficient does not vanish since q∤g. As 0<k<Q we need
Q≤qsx²≤23·6²=828. The only possibility is R=131,p=1777,Q=547.
All divisors of M² miss in that row.

**One side contains R².** Swap so H=R²h. Then R|N, so qd=1+4Rw,
w>0, w≡−g mod q, N=R(g+w)/q. From 4Rk≡−q mod Q we have
q²h=mQ−4k² with m a positive integer. This follows by multiplying
4R²h≡−1 by 4k² and does not divide by k. Substituting gives

    Rm=qw+k,       qh=m+4kw,        D=N²/H=(g+w)²/(q²h),
    (mQ−4k²)(aQ−1)=4(gQ−k)²,
    t=am−4g²,      tQ=m+4ak²−8gk,   t(aQ−1)=4(ak−g)².

The integer t is nonnegative. Put z=ak−2g−Rt, so qt=m+4kz. Then

    qwt=4g²k−(2g+z)m,
    4kqD=w+2g+z,       qDm=g²−wz,       q²Dt=(g+z)².

Indeed replace qt by m+4kz in the first line. Rearrangement gives
4k(g+w)²=(w+2g+z)(m+4kw), proving the first D identity. Substitution
gives the other two. In particular z≡−g mod q, excluding z=0.

**Degenerate case.** If t=0 then ak=g, m=4kg and q²h=4k²q(p+a).
Since gcd(k,q)=1 and q odd this requires q|p+a. Conversely for
a|g, a≡3 mod4, q|p+a, set Q=q+4R(g/a), d=a. Then H=qN and q|N,
so H|N². For g=78 the choices a=3,39 give exactly p≡20,7 mod23.
The condition R≡16 mod23 alone cannot exclude them. Positive controls
use prime p,R. At p=42961 subtract 4·23 from (95,329483) in both
coordinates to reach (3,329391). At p=652609 the corresponding move
goes from (131,384987) to (39,384895). Both starts have nonzero error.
These are explicit input formulas on the two indicated classes.

**Finite contradiction when t>0.** For z<0, m=qt+4k|z| and
3m≤4g²+t give |z|≤g²/3. For z>0 we have wz<g² and w≥14. Thus
−2028≤z≤434, z≡14 mod23, z≠−78. Enumerate t dividing ((g+z)/q)²
and a≡3 mod4 dividing 4g²+t. Recover D,m by division and then

    k=(qt−m)/(4z),    w=4kqD−2g−z,    R=(qw+k)/m.

Of 106 z values there are 1106 (z,t) pairs and 2318 triples after
the a filter. Four give integral k and just two have k>0. In order
(z,t,D,a,m,k,w,R) these are

    (−354,9,16,15,1623,1,1670,71/3),
    (198,72,2,339,72,2,14,9/2).

Neither R is integral. This finishes the finite proof. Three independent
reviews agreed, including two independent reproductions of both tuples.
Reviewers flagged the required t=0 qualification, included above. No
remaining dissent. The replay also exercises both signs of z at genuine
exits with different q,g and verifies the two exceptional moves with
exact fractions. The finite proof is checked in Python, not Lean.

    nice -n 10 python3 retain23.py | cmp - retain23.log

**Scope.** On the joint prime branch every ordinary endpoint has
gcd(M,rUR)=1. Thus none of the three prime sources can be the prime
used in the final legal move. The two exceptional 23 classes are
positive results elsewhere. There has been no relaxation of the moves,
and no proof of a successful exit on the joint branch.

### 15 December 19:22 PST · A sharp bound for a shared divisor

The preceding prime exclusion does not force an exit. Return to the
shared case, which occurs at every ordinary hit for S=gcd(H,H').
The following bound applies to **any** S≥16 dividing both H,H'.
Use the orientation f<p, and put B=4S, d and q the least positive
residues of −p and −1/p modulo B. Indeed S|M, S|N and S|N²/H by
H'=Q²(N²/H)−2QN+H, since gcd(Q,S)=1. Hence f≡d and Q≡q modulo B.
The orientation f<p is available by swapping the two ordinary
denominators as in duality.md, “What the last prime has to do”.

**Bound.** If f>B and Q>B, put T=√B and
c=√(2(1−(2T+4)/T²)). Then

    p/B > T+c−1 > T,     in particular p² > (4S)³.

This is a necessary condition on a hit. To prove it, let h=(dq−1)/B.
Since N²/H≥S we have (p+f)²≥B(fQ−1). The ratio (p+f)²/(fQ−1)
decreases in f for f<p and in Q. The f derivative has the sign of
Q(f−p)−2. Thus replacing the labels by B+d,B+q gives

    p/B ≥ √(B+d+q+h)−1−d/B.

For h≥2 put y=d/B<1. Then

    d+q+h−2T(c+y)−(c+y)²
       > (c²/2)d + q − 2Tc + 2 − c² > 0,

by 2c+y<4 and the arithmetic-geometric mean inequality with dq≥2B+1.
This proves the bound, since T≥8 implies c>1.

**Parity correction.** I initially assumed h was even. That inference
is false. At prime p=348769 the row (71,91), S=17 has d=3,q=23,h=1.
If f≥2B or Q≥2B, monotonicity using the lower labels 2B+3,B+3
or B+3,2B+3 gives p/B>√2 T−2−3/B>T+c−1. For the remaining case
f=B+d, Q=B+q, h=1 implies H/S=B+d+q+1≡3 mod4. Thus
(N/S)²/(H/S)=(N²/H)/S is an integer at least two. The original
inequality now has 2B on the right in place of B, so
p/B>√2 T−2>T+c−1. This covers h=1 without requiring minimality.

**Sharp asymptotic constant.** Let x+u√2=(17+12√2)^j, d=x−2,
S=(d²−1)/8, f=Q=4S+d, p=4S(u−1)−d. Then f<p, H=Su², N=Su,
H'=S(f−u)². Since f²−4Su²=1, gcd(H,H')=S. The lower bound with
the individual residues is attained. For even j, x≡1 mod24 and
p≡1 mod24, and as j tends to infinity

    p/(4S)−2√S = (2x−2)/(u+2√S)−1−d/(4S) → √2−1.

So the additive constant in the limit is best possible on integers
even with that congruence. This is not a claim of infinitely many
prime examples, or of sharpness for a minimum over all possible exits.
Three independent reviews agreed on the leading constant and the Pell
construction or the bound. Two flagged the parity hypothesis. The
separate h=1 argument above resolves it.

**Pointwise decision from p,S.** For (4S)³≥p² and S≥16, if gcd(4S,p)>1
there is no such row. Otherwise test exactly two labels, with
J=(p+d)/B and K=(pq+1)/B.

    f=d: take h|J² and d|Bh+1. Set Q=(Bh+1)/d.
    Q=q: take h|K² and q|Bh+1. Set f=(Bh+1)/q.

Both give H=Sh, H|N² and S|H' by the complementary formula.
Conversely any retained S in this range gives one of the two tests
by the bound. Neither test subsumes the other. At (p,S)=(2689,71)
only the Q test works, giving (435,79). At (1129,41) only the f test
works, giving (19,423). These statements fix S. The threshold cannot
be inferred from a particular small successful S.

    nice -n 10 python3 shared_boundary.py | cmp - shared_boundary.log

**Next implication.** The gap is forcing some successful S. Examine the
stronger candidate (4S)³≥p² on the current 289 branch. It admits an exact
test independent of the large prime sources just excluded. For primes p
and f<p write n=N/S. Then n<2∛p and H=Sh with h|n². Reducing h/n=a/c
gives coprime a,c with ac|n. Multiplying 4H+1 by n, coprime to f, shows
f|pa+c. Conversely for ac|n with gcd(a,c)=1, f|pa+c, 0<f<p,
4n|p+f and ((p+f)/n)³≥p², take S=(p+f)/(4n), h=na/c. These conditions
give exactly the required row. For existence one may shrink n to ac,
which enlarges S and leaves H fixed. In particular ac≤∛p suffices
for the size condition. This reduces the question to a divisor of
pa+c in one prescribed residue modulo 4ac with ac growing with p.
The criterion is a specialization of the earlier free a,c test.

First try to falsify the restriction to a=1 or c=1 (the two axes)
at the cube-root cutoff. First check the archived simultaneous small-c
misses in duality.md, “Simultaneous misses and a closed divisor search”.
The earlier two-axis example at 2839433521 refers to different lift
variables. It is not evidence for this hypothesis. The controls
93688849 and 67472783569 already succeed at (a,c,f)=(1,2,31) and
(6,1,1367) respectively. Verify any miss by exhaustive divisors and show
the first genuine two-factor hit or a failure even with both parameters.
Stop on the first such counterexample. Do not replace a growing cutoff
by any fixed menu, or enlarge a numerical sample of successes. Seek a
pointwise constraint on the simultaneous misses. The universal initial
condition remains open, and no legal move set has changed.

### 15 December 19:54 Pacific · Mixed exits and the cost of using one axis

Keep the preceding test with n=ac and gcd(a,c)=1. Write W=ap+c.
If 0<f<p, f|W and 4ac|p+f, then

    S=(p+f)/(4ac),   N=Sac,   H=Sa²,   Q=(4H+1)/f.

Indeed gcd(c,f)=1 and c(4H+1)≡ap+c mod f. Both f,Q are 3 mod 4.
This gives H|N² and hence a zero. For a>1 take a prime r|a. Both N,H
are multiples of r, and so is M. Start at (f+4r,Q+4r), stopping there
if already solved. Otherwise the original slope-one move using r is
legal and wins. This gives a starting rule whenever we can force the
divisor. It does not supply a general existence argument.

**Unconditional checks.** Axis A has (a,c)=(1,n), axis B has (n,1).
The archived misses of duality.md under “Simultaneous misses and a
closed divisor search” are one-sided. For p=2549575941361 the first
combined hit is B at n=2, f=215463. For 4798081 and 3850740210241
it is A at n=5, f=64839 and 193679 respectively.

A reduction preserving the product bound is false. At prime 1555129
in family 289 both axes miss through 6. The first axis hit is A at 7
with f=47, Q=4727. The first mixed hit has (a,c,f)=(3,2,23),
S=64798. A nonzero start (35,101435) goes to (23,101423) using 3.
The denominators are 388788, 26287641428, 61321010289426318. No
primitive mixed product is smaller than six. The cube-root cutoff is
115, so this example leaves that question open. Even keeping a divisor
from either mixed source can fail through the cube root. At p=1009,
2p+3=43·47 gives (2,3,47), while 3p+2=13·233. In the first case a
common factor with an axis would divide 2n−3 or 3n−2, nonzero with
absolute value at most 28 for n≤10. In the second case all divisors are
1 mod 4. A different source gives (1,3,11).

**Exact mixed test at six.** Both 3p+2 and 2p+3 are 5 mod 24.
The corresponding pair works iff W has a divisor 23 mod 24. Its
complement is 19 mod 24, so the size restriction is automatic.
The divisor residues form a subgroup since every unit squares to 1.
It contains 5. Failure means all prime residues belong to {1,5,7,11}
or all belong to {1,5,13,17}. Indeed either 19 or 23 suffices, as
does a product from the other two nonidentity cosets modulo {1,5}.
This includes multiplicities and gives a constructive test.

**Two narrow lifts in family 289.** Put p≡p₀ mod G as follows.

    p mod 71        p₀                  G
       46           5081766147649       7983155260080
       17           102116456139889     231511502542320

Here are unconditional subcases for p>575. No assumptions on the
primality of r=(p+23)/24, U=(2p+3)/77 or R=(23p+1)/312 are needed.

* p≡87 mod 263 gives (3,2,263) on both lifts.
* p≡4 mod 25 gives (1,25,71) on lift 46 or (25,1,71) on lift 17.
* p≡9 mod 25 and p≡1 mod 32 gives (8,3,575) on both lifts, since
  575=25·23 divides 8p+3 and p≡1 mod 96.

All three follow directly by substitution. For a=1 in the second
line, S=(p+71)/100 is even since p≡1 mod 8. Use r=2 in the same
predecessor construction. These cases may overlap earlier exits.

**What the simultaneous misses still permit.** The following
admissibility checks are unconditional. The assertion of simultaneous
primes uses Dickson's conjecture. Write p=P+Tj. For each pair use
h=gcd(aP+c,T) and the linear form W/h. In each calculation 4ach|aT
and for every e|h neither e nor (aP+c)/e is −P mod 4ac. Thus if W/h
is prime, all possible divisors miss. Include the forms p,r,U,R and
remove duplicates.

1. Put x=p₀+G, P≡x mod G⁴, P≡87 mod 263, T=263G⁴. For the axes
   through seven, the contents (A,B) are (170,170), (3,3), (4,196),
   (13,1), (42,6), (5,125), (88,8), with 125 replaced by 5 on lift
   17. The 17 primitive distinct forms have slopes zero and constants
   units at every prime through 23. Larger primes cannot cover all j.
   Thus conditionally even the joint prime lifts admit these misses
   with a mixed hit at six.
2. Put P=p₀+G, T=G⁴. All 47 primitive pairs ac≤18 pass the miss test,
   including both mixed pairs at six. The resulting 50 forms are
   primitive, pairwise nonproportional, with a common avoiding j at
   each prime through 50, checked by exact residues. Larger primes
   are automatic. This does not impose any extra factor patterns from
   other branches. In particular (p+9)/46 and (18p+1)/7429 can both
   be the sole large residual primes under the same conjecture.
   They are respectively 19 and 7 mod 24 and nonsquares modulo p by
   reciprocity, using p≡−9 or −1/18 at the corresponding prime.
   For sufficiently large p both exceed 18∛p. Reusing the first as
   a factor of f forces c=9a for ac≤∛p. Reusing the second forces
   a=18c. Primitivity reduces these to the two failed axes. Hence
   the two negative factors alone do not give a viable general route
   under this model.

**Any fixed list of axes can face a factor-size barrier.** For each
fixed L≥1 and B≥max(23,2L+1), there is a reduced progression in
family 1 on which (3,2,23) works for p>23, while any hit on either
axis through L requires a prime >B on *each* side of W=fb.
Consequently Dickson's conjecture implies infinitely many primes
with that mixed exit and no axis hit through L. The factor-size
statement itself is unconditional.

For each prime ℓ≤B prescribe p≡1 modulo a power ℓ^e>16(L+1)²,
except prescribe 3p≡−2 at 23 to the same precision. Use their product
as modulus. On A write (A,D)=(3,2), on B write (A,D)=(2,3).
Then the part h of W supported on primes ≤B is the 23-free part of
n+1 times 23^v where v is the valuation of An−D at 23. These
valuations follow from the congruences and are strictly below the
chosen exponents. Suppose x=f or b divides h. At n=1, h=2 and
p≡1 mod 8 directly precludes either possibility.

If n>1 and 23∤n, then p≡1 mod 4n. Hence f≡−1 and b≡−n−1 mod 4n.
Thus x≥3n−1>n+1, and (x+1)/n is 0 or 3 mod 4. Write x=Rt where
R=23^i>1 divides An−D and t|n+1. Necessarily n≥9. Set

    j=(An−D)/R,     u=(n+1)/t,     0<j≤3n/23,     j≡Dt mod n.

The congruence follows by multiplying by t. For u>D we have Dt<n,
so j=Dt and An=D(x+1), impossible as D∤A. For u=1 we have j=D
and An=D(R+1), again impossible as n|R+1. For u=D we have j=1
and R=An−D≡1 mod 3, directly for A=3 and by 3|n+1 for D=3.
Then i is even and R≡1 mod 8. Now (x+1)/n=(R+A)/D is 2 mod 4
for (3,2) and 1 mod 4 for (2,3), both impossible. The remaining
u=2,D=3 gives j≡(n+3)/2 mod n, too large.

If n=Ps with P the exact positive power of 23 dividing n, h=n+1.
For f|h, f≡−1 mod 4s and f≡2/3 mod P. Thus f≥4s−1 and
(n+1)/f≥(P+3)/2 by its residue 3/2 mod P. Their product exceeds
n+1. For b|h on A, b≡−1−n mod 4n since p≡1 mod 4, impossible.
On B, 4nb|p(n+b)+1, so b≡3/2 mod P. Also p≡1 mod 4sb by
the precision chosen above, hence 4sb|n+b+1. Therefore
(n+1)/b≡−1 mod 4s and the same product contradiction applies.

Finally the 2L distinct linear forms p and W/h (count p+1 once)
are pairwise nonproportional and primitive in the progression
parameter. Every prime ≤B divides the slopes and none of the
constants. Every larger prime exceeds the number of forms. This
proves admissibility. When W/h is prime it cannot supply both
required factors. The three independent reviews agreed on the
conditional conclusion with B sufficiently large. No dissent.
There is no uniform passage from fixed L to L=⌊∛p⌋ here.

Replay the arithmetic, exact endpoints and the L=23,64 controls with

    nice -n 10 python3 cube_axes.py | cmp - cube_axes.log

**Next lemma and stopping test.** Stay on the two 289 lifts after the
three explicit subcases above. A miss at six confines the factors of
3p+2 to one of the two subgroups. Test whether a split 3p+2=uv
can force a *different* short pair by using a proper factor u in f.
Then u|3c−2a. For ac≤∛p this forces either u≤3∛p or (a,c)=(3,2).
The latter is excluded. First test the proposed bound on the least
prime factor for composite 3p+2 by forcing two comparable prime factors
in an admissible model with the same misses. Stop this route if both
can exceed 3∛p, and treat prime 3p+2 separately. A successful exit
for every p is still missing. The legal moves are unchanged.

### 15 December 19:56 Pacific · Stop the split-factor route, use the complement

**Test above resolved.** Both mixed tests miss at the following primes
on the two lifts. Each factor displayed is prime and exceeds 3∛p.

    p                  3p+2
    3661366875264289    81294203 · 135115423
    52886739035788849   11014169 · 14405101021

Both already win on axis 1. These refute only the inference from the
two mixed misses and the base lift congruences. The replay includes
prime certificates and exhaustive divisor checks.

There is also a conditional obstruction with *all* 47 misses retained.
In construction 2 above, replace P by P'≡P mod T with P'≡1 at every
prime ≤100 outside T. Write W₀=3P'+2, and take

    u=1+3Tt,    v=W₀+3Tt,    p=(uv−2)/3.

Then p≡P mod T. Replace the form 3p+2 by u,v. The other 49 forms
are irreducible quadratics in t. Indeed for numerator bp+c the
discriminant up to a rational square is
b²(W₀−1)²+8b²−12bc. This differs from the indicated large square
by a nonzero integer smaller in magnitude than either adjacent gap,
since c/b≠2/3 and b,c≤23. They remain pairwise nonproportional.
At primes dividing T the reduced forms at t=0 are units by the
content checks. At other primes ≤100 the values at zero have p≡1,
u≡1, v≡5 and b+c≤24. Larger primes exceed the total degree 100.
Under Schinzel's hypothesis H all these polynomials are simultaneously
prime infinitely often. Both u,v grow faster than ∛p. Their residues
1,5 mod 24 preserve the mixed miss. This is a conditional barrier to
the proposed use of 3p+2 even with r,U,R prime. It does not give a
miss at the moving cutoff.

**Unconditional complement lemma.** If axis 1 fails, no successful
primitive pair with 0<f<p has g=(ap+c)/f dividing p−1 or p+1.
Indeed g>a, Q=(a+g)/c≥3, so c<g. For g|p+1 we get g|c−a, hence
a=c=1. For g|p−1 we get g|a+c<2g, hence g=a+c. Now Q=1+2a/c
is odd, so c|a and c=1. Consequently g=a+1, a is odd and

    4a(a+1) | (2a+1)p+1.

In particular a|p+1. If a≡1 mod 4, the right side is 4 mod 8,
impossible. Thus a≡3 mod 4 and f₁=a is itself an axis 1 solution,
since a≤(p+1)/2<p. At p=433, (7,1,379) gives g=8 and f₁=7.
The script checks this implication on all hits with ac≤18 at primes
p≡1 mod 24 below 1500, including two occurrences of g|p−1.

**Next exact implication.** For an axis 1 miss on the two lifts,
decide whether g dividing p−2 or p+2 can yield a genuine new exit.
For p≡s mod g, s=±2, write jg=sa+c. Since g>a and c<2g/3,
j∈{−1,0,1,2}. Keep j=0 separately. For j≠0 impose
(j+s)g=c(sQ+1), gcd(c,g)=1 and 4ag|pQ+1.
Test each resulting template against the previous misses. Stop a
redundancy claim at the first certified counterexample. If all reduce
to old axes, do not extend a list of fixed s without a mechanism
forcing a complement. No proof yet forces an exit on all rows.

### 15 December 20:18 Pacific · Two remainders and a sharp bound on a

Retain the seed and slopes from duality.md, “Original slopes and a seed
independent of the target”. Work with primitive (a,c), 0<f<p and
p prime, p≡1 mod 24. Recall

    fg=ap+c,  cQ=a+g,  fQ=4Sa²+1,  p+f=4Sac,  pQ+1=4Sag.

Here g>a, c<g, gcd(a,g)=gcd(c,g)=1. Write A(n) for a hit at (1,n)
and B(n) at (n,1). All claims are about exits unless otherwise stated.

**The ±2 split is complete.** Suppose g|p−s, s=±2. Then g is odd,
jg=sa+c and c|s+j since (s+j)g=c(sQ+1).

* For s=−2, j=0 gives (1,2). For j=−1, g=2a−c, c=1 or 3 and
  Q=3a/c−1 implies 4|a. Thus cg≡−c²≡7 mod 8 and cg|p+2, using
  gcd(c,g)=1 and 3|p+2. This proper divisor gives A(2).
* For s=2 and j=2, c|4 and c is even. The choice c=2 would make
  g=a+1 even. For c=4, Q=(a+1)/2 forces a≡5 mod 8. Now a|p+2
  by a|pQ+1, and (p+2)/a≡7 mod 8 gives A(2).
* For s=2 and j=1, c|3. If c=3 then Q=a+1 and a|p+1. Also
  8|pQ+1 since a is even. Hence a≡6 mod 8 and a/2 gives A(1).

The remaining case c=1,j=1,s=2 is equivalent to

    a≡2 mod 24,    a|p+1,    2a+1|p−2.

Indeed g=2a+1, Q=3a+1, a|p+1 and 8|pQ+1 force a≡2 mod 8.
Neither a nor g is divisible by 3, so a≡2 mod 3. Conversely the three
conditions give 4ag|pQ+1 by the odd parts and the factor 8. Thus
f=(ap+1)/g is integral, f<p, and 4a|p+f. Write t=(p+1)/a. Then
t+6=kg with k≡11 mod 12 since t≡1 and g≡5 mod 12. This proves

    p+1 ≥ a(22a+5).

**Stop redundancy at two.** On both lifts a=74 works when p≡−1 mod 37
and p≡2 mod 149. These certified examples miss A(1), A(2), B(2)
and avoid all three explicit subcases in the previous round.

    p mod 71     p                       f                        Q
    46           5695012414891497889     2828395427530005663      223
    17           42604237883309120209    21159151700435401983     223

The original move from (f+8,231) using 2 at slope one has nonzero
initial error and lands at zero. Both examples also win A(3), so
no claim of a first hit at 74 follows.

**The 47-pair comparison.** Keep both lifts and the 50 forms from
the preceding model. Use P≡p₀+4G mod G⁴ and P≡1 mod 263², with
T the product of the moduli. The choice of 4 matters. A preliminary
choice giving p≡24 mod 25 had an extra factor of 5 in p+1 and was
discarded. Here p≡19 mod 25 and h(p+1)=170. Under Dickson the
simultaneous prime values yield all 47 misses and (p+1)/170 prime.
Then for large p the displayed bound forces a|170. Only a=2,170
are 2 mod 24 and g=5,341 are excluded by p≡4 mod 5 and 4 mod 11.
Thus neither complement can work. In the other model add
P≡36 mod 37² and P≡2 mod 149², multiplying T accordingly.
Now h(p+1)=6290 and a=74 works. Both sets of 50 forms pass the
same exact content, divisor and admissibility checks. This establishes
local compatibility unconditionally and simultaneous primality only
conditionally. The three reviewers agreed to close the fixed ±2
split and use the variable paired divisors. No dissent.

**Sharp bound beyond fixed remainders.** If A(1) fails, then *every*
successful primitive pair with a|p+1 satisfies

    p+1 ≥ a(16a+2).

Equality occurs at p=409, a=5, c=1 with (f,Q)=(11,191) or (31,71).
Indeed p+1=2·5·41. This is an elementary proof with independent
arithmetic checks. It has not been formalized in Lean.

To prove it, write f=aw+1 and Q=ah+1 by reducing the row identities
modulo a. Then w,h are positive, and

    w+h=ka,    wh+k=4S,    t=(p+1)/a=(ch−1)w+ck.

Every odd prime of p+1 is 1 mod 4 by the A(1) miss. Thus odd a is
1 mod 4, and even a is 2 mod 8. The case a=1 follows from p≥73.

For odd a≥5, w,h≡2 mod 4, 4|k and t≡2 mod 8. If k=4 and either
w or h equals 2, wh+4=8a and t=c(wh+4)−w≡6 mod 8, impossible.
Thus w,h≥6 and t≥5(w+h−6)+4=20a−26, enough at a≥7. For a=5
the options (h,w)=(6,14),(10,10),(14,6) at c=1 give t=74,94,82.
The first gives p=369 composite and increasing c more than suffices.
If k≥8 and h≥6, then t≥2(w+h−3)+k≥16a+2. If h=2, c=1 would
force g=a+1|p−1, already excluded above. Hence c≥2 and
t≥3(ka−2)+2k, which suffices.

For even a, c is odd. Since t≡1 mod 4, w≡−t≡3 mod 4.
Now h is odd, k≡−wh≡h mod 4 and w+h=ka gives h,k≡3 mod 4.
If c≥3, t≥8(w+h−3)+3k≥24a−15. The only shortfall is a=2,k=3,
which forces h=w=3 and 3|t, impossible. At c=1 and h=3 apply
the +2 bound above since g=2a+1 divides p−2. For h≥7 and k≥7,
t≥3(w+h−4)+k≥21a−5. Finally k=3 and w=3 would give 3|t.
For w,h≥7, t≥6(w+h−7)+3=18a−39, enough at a≥22. The only
smaller even possibilities are 2 and 10 since 3∤a. At 2 the sum
w+h is too small and at 10, t≡−w(w+1) mod 3 cannot give at≡2.
This finishes the proof. The independent reviews agreed including
the a=2 correction. In particular for p+1=170R with R prime ≥11,
any exit with a|p+1 must have a|170, even for unrestricted c.

**A reduction in the other direction.** If a>1 divides p−1, write
f=aw−1,Q=ah−1. Now w+h=ka, wh−k=4S and
t=(p−1)/a=(ch−1)w−ck. If w=1 then a≡1 mod f and the same f
gives A(c). If h=1, Q=a−1 and g=(c−1)Q−1. Keep Q,g, set a'=1,
c'=c−1, S'=aS. Then f'=(4aS+1)/Q is integral since a≡1 mod Q,
and p+f'=4S'(c−1), with 0<f'<f. This gives A(c−1).

Otherwise, if A(2) fails, p−1>a(8a−10). Indeed if 4∤a then w,h
are even, so 4|k. If 4|a then k≡wh≡−w² mod 4, so k≥3.
With h=2 we need c≥2 by g>a. In that case k≥4 and
t≥3(ka−2)−2k>8a−10. With h≥3 and k≥4,
t≥2(ka−3)−k≥8a−10. Equality requires c=1,k=4 and h=3 or w=2.
Here h=3,c=1 implies g=2a−1|p+2 and gives A(2) by the −2 split.
For w=2 equality forces p=8a²−10a+1, so 4|a and f=2a−1≡7 mod 8
divides p+2, again A(2). For k=3, 4|a and h,w are odd, both ≥3.
The case a=4 gives t odd, contrary to p≡1 mod 8. If h=3 then c≥2
and t≥5(3a−3)−6. Otherwise t≥3(3a−4)−3>8a−10 for a≥8.
These are necessary bounds and reductions, with no change of moves.

**Why fixed lists do not force a relationship.** For any finite list
of distinct primitive pairs and any assigned even counts 2m≥0, Dickson
implies infinitely many primes p≡1 mod 840 with exactly those numbers
of f witnesses per pair. This also permits arbitrary Boolean patterns.
Here is the proof. Choose B larger than all 4ac(a+c), all absolute
cross determinants, 840 and the number of forms including p. Prescribe
p≡1 at sufficiently high powers of all primes ≤B so that
(ap+c)/(a+c)≡1 mod 4ac and the reduced slopes are divisible by
each small prime. For each m>0 take a fresh prime r>B congruent to
−1 mod 4ac by Dirichlet. Impose exact valuation e=2m−1 at r in
ap+c via a residue mod r^(e+1). No other numerator vanishes there
by the determinant condition. For m=0 omit r and set e=0.

In this progression the forms p and L=(ap+c)/((a+c)r^e) for all
pairs are distinct up to scaling and admissible. Primes in the
modulus see unit constants and zero slopes, and all others exceed
the number of forms. If the forms are prime and large, L≡(−1)^e
mod 4ac. Each divisor is d r^i L^b for d|a+c, 0≤i≤e, b=0 or 1.
Since a+c<4ac−1, reaching −1 requires d=1 and i+eb odd. This
gives exactly 2m hits, all ≤(ap+c)/(a+c)<p. The constructed hits
already work unconditionally for sufficiently large primes in the
progression by taking L as a whole. Only exclusion of extra hits
uses Dickson. This is not a parity restriction on general inputs.
At p=241 the sole A(1) divisor is 11. At certified p=6446430998281
the counts at (1,1),(1,2),(2,1) are respectively 4,2,0. This extends
the fixed-menu limitation in duality.md under “Why a larger fixed
list of starting states can still fail” in a different direction.

Replay from this directory with

    nice -n 10 python3 complement_two.py | cmp - complement_two.log

The replay recovers all primitive hits directly from H|N² at primes
p≡1 mod 24 below 1600. Two extra controls at 2473 and 6481 exercise
the missing j=2 and j=1,c=3 cases. Exact fractions and Lucas prime
certificates are checked for the two large examples.

**Next pointwise lemma and stopping test.** The remaining question is
forcing an exit for an individual p. Do not add fixed values of s.
Try to remove the paired-divisor restriction by minimizing ac among
actual hits, if one exists. For u>1 dividing a with u≡1 mod f,
replace a by a/u keeping c,f. For u≡1 mod Q keep g,Q and set
a'=a/u, c'=c−(a−a')/Q, S'=uS. Both strictly reduce ac. Check next
whether a *minimum* can always be taken with a|p−1 or a|p+1, first
against the complete small-orientation hit lists already available.
Stop on the first p with no such minimum and record all minimizing
pairs. If false, test the weaker claim for some exit within the
cube-root cutoff using the same control, before seeking a variable
residue argument. Even a true minimizer restriction would require
an existence proof. No universal theorem is ready for Lean.

**20:20 Pacific. Minimum restriction falsified.** The archived big.check
prime p=55321322281 is 1 mod 840 but 7 mod 9. Exhausting all primitive
pairs up to product 9 gives just (9,1,227), Q=2193356399. Neither p−1
nor p+1 is divisible by 9. Restricting to a dividing p−1 or p+1
gives first product 20, with (1,20) and f=999,98679,2354199,11772999.
Thus even doubling the minimum can be insufficient. All four are
within the cube-root cutoff, so the weaker claim survives this test.
The replay above includes the complete divisor comparison. Stop the
minimum-preservation claim here.

**Next lemma.** Retain the actual remainder instead of discarding the
winning pair. For σ=±1 put u=gcd(a,p+σ), b=a/u. Then
f=uw+σ, Q=uh+σ with positive w,h. Directly from the row identities,

    w+h=ku,     4Sb²=wh+σk,     b(p+σ)/u=(ch−b)w+σck.

For the minimizing example σ=−1 gives u=3,b=3. Determine whether
a product-minimal hit with this general split and u>1 must satisfy
p+σ≥u(8u−10), or derive the loss as a function of b. The first test
is w=1 or h=1, since removing u alone now requires u≡1 modulo the
corresponding label. At σ=−1 this does hold in those two cases.
For larger w,h use g>a and b²|(wh+σk) to bound the two ends of
w+h=ku. First use the complete small hits above to falsify the
bound, recording a minimal witness on failure. Do not extend the
fixed-remainder list. The gap is still a pointwise guarantee of some
exit, even on the two 289 progressions.

### 15 December 20:52 Pacific · Partial factors and a large-prime exclusion

Keep the original moves and the seed in duality.md, “Original slopes
and a seed independent of the target”. Here g is the complementary
factor cQ−a, called B in that parametrization, and gcd(H,N)=aS.
Use the orientation 0<f<p. No argument below presumes that every p
has an exit.

**Partial-factor theorem.** Suppose a hit exists, minimize ac, and
choose any such minimizer. Write s=±1, u=gcd(a,p+s)>1, b=a/u,
t=(p+s)/u. Then

    s=+1  implies  bt ≥ 16u+2,
    s=−1  implies  bt > 8u−10.
    For either sign, b≤4 implies t ≥ 8u−10.

Thus the proposed no-loss estimate holds through b=4. Its truth for
all b is open. A nonminimal hit can violate it even when changing one
label at a time cannot improve the product.

**Reductions used in the proof.** With f=uw+s, Q=uh+s, put

    w+h=ku,  Z=wh+sk=4Sb²,  t=4Sbc−w,  bt=(ch−b)w+sck.

These are the preceding identities. Also gcd(b,t)=gcd(b,w)=1,
and a prime dividing b,h would divide k and w, so gcd(b,h)=1.
We have S≥2 since a prime 3 mod 4 in f cannot divide 4a²+1.
Moreover t>w. For s=−1 equality would require f=p−2, hence
f|2a+c but f=2Sac−1>2a+c. In particular bt>cZ/2 and b²≤Z/8.
Write m=min(w,h).

For s=−1, if w<u and w|Su, replace (a,c) by (b,cw) keeping f.
Indeed uw≡1 mod f, so f|bp+cw, and 4bcw|p+f. If h<u and h|Su,
keep Q and take a'=b, c'=hc−b, g'=hg. Here c'=(hg+b)/Q>0,
4a'g'|pQ+1 and f'=(4Sb²u/h+1)/Q is an integer by
h(4Sb²u/h+1)≡0 mod Q. One has 0<f'<f and p+f'=4a'c'Su/h.
Cancel any common factor in the new pair, increasing S accordingly.
Both moves strictly decrease the product. They are changes of witness,
not changes of legal control. In particular w,h≥2. For u>2 an endpoint
2 also reduces, since u must then be even. More generally, for v|a,
v>1, an inverse of v modulo f or Q lying below v and dividing Sv
gives the same reduction with a/v in place of b. For the Q case use
c'=(xg+a/v)/Q for inverse x. This tests a divisor without knowing
that either f or Q could be held fixed in a successful new argument.

**Minus proof.** For u=2 the bound follows from p≥73. Otherwise
ch>2b by cQ>2a. If 4∤u then w,h are even and 4|k. If 4|u then
k≡−w² mod 4. For k=4 we have m≥4 and Z≥16u−20. For k≥7 we
have m≥3 and Z≥3(ku−3)−k≥16u−20. Use bt>cZ/2.

For k=3, 4|u and w,h are odd. Since t is odd, u≥8. An endpoint
3 gives 4Sb²=9u−12, hence 3|S and the reduction applies. Thus
m≥5. For m≥7 we have Z≥21u−52≥16u−20. For m=5, Z=15u−28
and c≥2 suffices immediately. At c=1,h=5 we have b≤2, giving
bt≥9u−18≥8u−10. Equality in the last comparison requires u=8,
b=2, impossible since 16∤92. At w=5, bt=15u−28−5b>8u−10 by
b²≤(15u−28)/8 and u≥8.

**Plus proof.** Minimality excludes A(1), so all odd primes in p+1
are 1 mod 4. The preceding sharp bound covers b=1. For u=2 use
p≥73. For odd u≥5, u≡1 mod 4, b is odd, t≡2 mod 8, w,h≡2 mod 4
and 4|k. At k=4, m=2 would give Z=8u and 8|t+w, whereas w≡2 mod 8.
For even u≥10, u≡2 mod 8, t≡1 mod 4, w≡3 mod 4, and wh+k≡0
together with w+h=ku gives h,k≡3 mod 4. At k=3, m=3 gives
Z=9u−6, so 3|Sb and 3|w, impossible since 3∤t.

In these ranges Z≥16u+2. Indeed the four lower bounds from
(k,m)=(4,≥6),(≥8,≥2),(3,≥7),(≥7,≥3) are respectively
24u−32,16u+4,21u−46,21u−2. Hence c≥2 suffices. In what follows
c=1,b≥2. Use bt=Z−bw and 2b≤h from cQ>2a.

* Odd u,k≥8. Here h≥6 since b is odd and ≥3. For w≥6 use
  bt>Z/2≥(48u−28)/2. For w=2,k≥12 use bt≥Z−2√(Z/8) with
  Z≥24u+8. For w=2,k=8 instead Sb²=4u+1. Then S≡5 mod 8
  and (2p+1)/S=b(8uc−b)≡7 mod 8 gives B(2), a smaller product.
  This last identity holds even without c=1.
* Odd u,k=4,u≥13. For h=6 only b=3 is possible but
  3∤Z=24u−32. For w=6 use Z−6√(Z/8)≥16u+2 at Z=24u−32.
  Otherwise m≥10 and bt>Z/2≥20u−48.
* Even u,k≥7. Then h≥7. For w=3 use Z−3√(Z/8)≥16u+2
  at Z≥21u−2. For w≥7 use bt>Z/2≥(49u−42)/2.
* Even u,k=3,u≥34. For h=7, b=2 or 3. Both fail since
  Z=21u−46 is 4 mod 8 and nonzero mod 3. At h=11 use
  b≤5, giving bt≥18u−63. For w=7 or 11 use Z−w√(Z/8)≥16u+2
  at Z=w(3u−w)+3. For m≥15 use bt>Z/2≥(45u−222)/2.

The three small checks (u,k)=(5,4),(10,3),(26,3) have no admissible
b≥2,c=1. The replay loops 1≤w<ku, h=ku−w, 2≤b≤√(Z/8), imposing
uw≡uh≡2 mod 4, 4b²|Z, t=Z/b−w>w, ut≡2 mod 24 and gcd(t,b)=1.
This is the finite part of the proof. The square-root comparisons
above follow by squaring positive sides at the indicated lower bounds
and comparing the increasing quadratic differences.

**Removing the loss through b=4.** For b=1 use the preceding results.
For b=2,3 in the minus case, and b=3 in the plus case, the following
details supplement the displayed general bounds.

* Minus b=2 or 4. Then 8|u, w,h are odd and k≡7 mod 8. For b=2,
  c≥2 gives bt>Z≥21u−16, while c=1 gives h≥5 and
  bt≥3(ku−5)−k≥21u−22. For b=4, c is odd. At c≥3 use
  bt≥(3h−4)w−3k≥5(ku−3)−3k≥35u−36. At c=1 we have h≥9.
  If w=3, then 3|Su by p−1=u(16S−3), so the reduction applies.
  Thus w≥5 and bt≥5(ku−9)−k≥35u−52.
* Minus b=3. Since 3|u, 3∤w and h≡−w mod 3 we have k≡2 mod 3.
  Hence k≥8 and m≥4. At c=1, h≥7 gives bt≥4(ku−7)−k≥32u−36.
  At c≥2 use bt>Z≥32u−24.
* Plus b=2 follows directly. For b=3 and even u≥10, c≥3 suffices
  by the half bound. At c=1 we have h≥7. If k=3 or w=3, 3|Z
  and w+h=ku force 3|w,h,k and hence 3|t, impossible. Thus
  bt≥4(7u−7)+7. For odd u, k=4 eliminates either endpoint 6
  by 3∤Z. With m≥10 use bt≥7(4u−10)+4 for u≥13. At u=5
  this would require w=h=10, but 3∤104. When k≥8 and w,h≥6
  use bt≥3(8u−6)+8. If h=2 then c≥3 by g>a. For w=2,k=8
  use B(2), and at k≥12 use bt≥24u+2.
* Plus b=4. Here u≡2 mod 8 and w≡3 mod 4, so 8|Z implies
  (2w+1)k≡w² mod 8 and k≡7 mod 8. At c≥3 use
  bt≥5(ku−3)+3k. At c=1, h≥11, so w≥7 gives bt≥7(ku−11)+k.
  At w=3 we have bt=(3u+1)k−21. Either k≥15 or k=7 and
  7|p+1 contradicts the A(1) miss.

**Two-label obstruction.** The tests below 1600 recover every
primitive hit as before. Only nonminimal hits at 313 and 601 fail
the no-loss estimate in that range. More decisive are

    s    p          a        c   f      Q          u      b     t
    −    2857       147      1   83     5207       21     7     136
    +    5359609    63871    1   5555   61688279   2777   23    1930

Both violate t≥8u−10. Each has no other hit retaining either
label in the f<p orientation, by exhausting H|N² or H|M² and testing
4H+1. Both miss A(1), A(2) but win B(2). Thus a proof by reducing
an arbitrary offending pair must allow both labels to change.
The transfer kf=4Sb²+w² yields kp+w²=4Sb(kuc−b).
After cancelling gcd(k,w²) the resulting pair is (2,1) on the plus
control, but (3,4) on the minus control misses. Do not assume that
transfer alone gives a descent.

### 15 December 20:53 Pacific · Excluding a large prime of p+1 without a tuple hypothesis

**Theorem.** Let p=2BR−1, B positive with every prime factor 1 mod 4,
and R an odd prime greater than B². At any ordinary hit in the
orientation 0<f<p we have R∤NM. In particular this holds on the two
289 lifts if (p+1)/170 is prime and exceeds 7225, independently of
the factorizations of the other linear forms. Write R here for this
factor of p+1, distinct from the earlier (23p+1)/312.

Suppose R|N. Then f=2eR+1 with e odd, 1≤e<B. Thus B≥5 and
N=R(B+e)/2. Write H=D R^i with D|((B+e)/2)², i=0,1,2. From
f|4H+1 we get

    f | 4D(−1)^i+(2e)^i.

The right side cannot vanish, by parity for i=1. For i=0,1 its
absolute value is at most (B+e)²+1. For e=1 this is less than
2B², and for e≥3 it is less than 4B². In either case it is below f.
For i=2 cancel 4 to obtain D+e²<2B²<f. This proves R∤N.

Suppose now R|M. Write Q=2dR+1 with d odd and positive. Then
M=R(BQ−d)/2. Since R∤H by the N result, H'=M²/H is divisible by R².
Here H|M² follows from M=QN−H, and 4H'≡−1 mod Q follows by
reducing 16HH'=16M² mod Q. Write H'=R²h. Then h=mQ−d² for
a positive integer m, since 2dR≡−1 mod Q. Hence

    (fQ−1)(mQ−d²)=(BQ−d)²,
    L=fm−B²,     LQ=fd²+m−2Bd,     L(fQ−1)=(fd−B)².

The case L=0 forces f|B, impossible for f≡3 mod 4. Thus L≥1.
Now i=(L−m)/d is integral by the middle identity and is odd since
di=(f−1)m−B². Put j=f−2Ri. Directly,

    2RL=fd−2B−i,        (j−1)L=(B+i)².

If i<0 then (f−1)m<B² and d,|i|≤m. It follows that
2R≤2RL≤fm+m<2B². If i>0 then j>1 and j≡1 mod 4, hence j≥5.
Since f<p we get i<B. The square identity now gives L<B² while
L≥f−B²≥2R+5−B²>B². Both signs contradict the hypotheses.

Swapping the ordinary denominators keeps M and replaces N by NM/H,
so the exclusion persists under swapping. Thus no last move can
use R at these hits. The proof does not bound Q or factor M/R.
The case L=0 matters. At p=937, B=7, R=67 the hit (7,135) has R|M.
Below the size threshold p=409, B=41, R=5 has R|N at (11,23).
For positive controls the two lifts give the following certified
prime inputs and actual hits avoiding R. The final column gives
the prime in a verified slope-one move from (f+4r,Q+4r).

    p                 R               f          Q             r
    68947008228289    405570636637    83         276895615375  9857
    3806300496817009  22390002922453  1392311    911266831     2

**Application to a proposed rule from p alone.** Test both labels
q=2u+1 with u|(p+1)/2. This includes w=2 on the plus side. For
B=85 and R prime as above, the theorem eliminates all labels for
which R|u since q≡1 mod R. The remaining labels are 3,11,35,171.
They can all miss together under Dickson, even with the earlier 47
misses. This last statement is conditional only.

For a replay, use the preceding no-win progression P≡p₀+4G mod G⁴,
P≡1 mod 263², T=263²G⁴. Add the stripped numerators p+q and qp+1
for q=2d+1, d|85, to the 50 forms. The code also checks p+85/d,
initially needed before the unconditional large-prime proof.
The full 55 distinct forms are primitive and nonproportional and
admit a common avoiding residue for each prime through 55. For
W=(p+q)/4 or (qp+1)/4 write W=hV with h the fixed content. The
pairs of h values in increasing q are (1,49),(15,15),(153,153),
(85,2975). For every e|h² and i=0,1,2 we have 4eV^i≠−1 mod q on
the progression. This exhausts H|W² when V is prime. Hence the
proposed rule restricted to these divisors is insufficient under
Dickson. The proof about R itself uses none of these prime assumptions.

**Review and replay.** Three independent analyses agreed to retain
the b-dependent estimates, with the no-loss result through b=4.
Two reviewers checked the 55 forms and two checked the large-prime
algebra. No dissent. Replay both the controls and the finite parts
of the arguments locally from this directory.

    nice -n 10 python3 complement_two.py | cmp - complement_two.log
    nice -n 10 python3 partial_split.py | cmp - partial_split.log

**Next pointwise implication.** A large prime R above cannot occur
in a terminal state, but a contradiction needs to force a different
exit. Test a genuinely moving choice in the surviving branch
p+1=170R with both rows at 3,11,35,171 missed. Since any f<p with
R|f−1 is excluded, start instead with divisors of R−1 or R+1.
For any divisor v>1 of R−ε, ε=±1, let A=170ε−1. Then p≡A mod v.
A proposed A(n) or B(n) witness f=v requires respectively
n≡−A or An≡−1 mod v, and 4n|p+v. Equivalently choose a divisor
n of (p+v)/4 in the indicated class with v≡3 mod 4, v<p. First
falsify the assertion that one of these divisors must work on both
certified p above, distinguishing their actual small-row misses
from the stronger 55-form model. At a failure, use the exact local
obstruction instead of adding further fixed offsets. In particular
a valid refutation of the narrower claim needs its hypotheses.
Seek a necessary relation on R−1 and R+1 when all these congruences
miss. No proof yet forces a successful exit for every p, and no
universal theorem is ready for Lean.

**20:56 Pacific. Neighbor test resolved on the first label.** The
controls above have 14 and 20 oriented axis witnesses respectively
from R−1, including f=3 on each, and none from R+1. They therefore
do not test the stronger simultaneous-miss premise.

Here is an unconditional bound for any first label f. Write
p=(n−1)f+A with n positive, A signed. Put

    C=(4N²/H+A²)/f,   E=QC−n².

The quantity C is a positive integer by 4H≡−1 and 4N≡A mod f.
Expanding (fQ−1)(fC−A²)=(nf+A)² gives

    fE=A²Q+C+2An,      E(fQ−1)=(AQ+n)².

Thus either A<0 and Q=−n/A, or E≥1, in which case both Q and C
are at most n²+E and

    f ≤ (A²+1)(1+n²)+2n|A|.

This holds for arbitrary primitive pairs. It requires neither an axis
nor a preselected path.

For the two lifts use the same modulus as the preceding 55-form
calculation, with P≡p₀+zG mod G⁴ for z=7 on 46 and z=5 on 17.
Keep the original 50 forms and the small q tests. Instead of the
auxiliary p+85/d forms include

    (R−1)/132=(p−169)/22440,      (R+1)/2=(p+171)/340.

After removing duplicates this again gives 55 primitive pairwise
nonproportional forms, with an avoiding residue at each prime through
55. All 47 primitive-pair checks and eight small-label checks replay.
The arithmetic is unconditional. Dickson gives simultaneous primes.
Then every f≡3 mod 4 dividing R−1 or R+1 either divides 132 or 2
or contains one of the two residual primes. The small choices 3,11
already miss. For a large f=e(R−ε)/h with h=132 or 2 respectively,
e|h is odd. Take n=170h/e+1, A=170ε−1. These are bounded, and
the zero case is impossible. For ε=1 the sign is wrong. For ε=−1,
e=1 gives n=341, indivisible by 171. The bound excludes all such
first labels for sufficiently large simultaneous values. This stops
the proposed divisor rule under Dickson. No general exclusion of
arbitrary second labels follows. Both reviewers agreed.

**Next exact lemma and stopping test.** Do the same two sets of
divisors fail as second labels on a compatible progression? For
Q=e(R−ε)/h we have p=LQ+A, L=170h/e. The new shifted number is

    M=(LQ²+AQ+1)/4.

Check the finitely many discriminants A²−4L before attempting a
quadratic prime-values argument. A fixed content m with M=mV and
V prime would force H=D V^j with D|m², j≤2, and hence
Q|4D+(4m)^j. This is impossible for large Q. Test simultaneous
admissibility with the exact 55 forms before invoking any hypothesis.
Stop at the first forced split and analyze its divisors. If all
misses are compatible, end the neighbor construction and return to
a moving index that can force a hit without assuming one. Schinzel's
hypothesis H for quadratics would be a stronger assumption than
Dickson. The first-label result alone does not justify it. The
control rules are unchanged and the universal exit remains open.
