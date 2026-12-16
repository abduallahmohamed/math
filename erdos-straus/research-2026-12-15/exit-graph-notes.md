# Joint vacancy bounds and the exit problem

The main result for the decreasing path is in initial-condition.md. This note records the separate same-shift tests. Use the notation of the final section of duality.md. Here D consists of residues of divisors of N=(p+q)/4, m=|D|, 2h=φ(q).

## Odd lengths isolate the desired channel

Let a=−p modulo q. A family 6 failure alone implies D∩aD is empty. For odd s=2l+1≥3 put I_s=|{x in D : a^s x in D}|. Then I_s≤(s−1)(h−m). Indeed if x and a^s x are in D, at least one of the even positions 2,4,…,2l must lie outside D∪aD. Otherwise induction puts every even position in D, since the preceding odd position lies outside D. This contradicts the last edge. Each even time has 2h−2m available vacancies. The same proof works for any unit multiplier a with D∩aD empty. At (p,q,s)=(5281,31,3),(8641,63,3),(11953,35,5) equality holds with I_s=10,12,8. Thus the previous sharp cases remain sharp without assuming a family 1 failure at odd lengths.

## Joint starts at length two

For each relation A_i/B_i≡−p² modulo q, A_i B_i dividing N, collect the actual integer starts B_i z over z dividing N/(A_i B_i). Deduplicate them into U. Let V={N/x : x in U}. For any subset W of the divisors let c(W)=|W|−|image(W) modulo q|. Complementation acts by the permutation x↦N/x on units, hence c(U)=c(V). Since image size is submodular, c is supermodular and monotone. Thus

    2c(U) ≤ c(U∪V)+c(U∩V) ≤ τ(N)−m+max(0,|U∩V|−1).

There are at least |U| minus half this last bound, rounded up on the resulting lower bound, distinct starts counted in I₂. A combined miss requires I₂≤h−m. No independent-path or mixing assumption enters.

At p=11161, q=71, take (A,B)=(1,117),(8,13),(104,27). The individual bound allows seven starts. The union has 11 starts with U∩V empty. The corrected lower bound is nine, above seven vacancies. Direct checks give I₀=4 and I₁=0. This is a family 1 success only, explaining why it cannot replace the path argument. At p=4801, q=63, use (1,608),(2,19). The lower bound is six, exactly the six vacancies, and both families fail.

## Scope compared with the background

The [canonical flow paper](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-canonical-concurrent-flows-crossing-number-and-graph-expansion/8189405FC8EE9EE9C696E717E7B1AA05) motivated counting paths through a limited set of positions. Multiplication by a single unit is a permutation with separate cycles. We assume no expansion constant. [Erdős on divisor residues](https://www.renyi.hu/~p_erdos/1965-10.pdf) gives almost-all coverage results. They do not imply the requisite coverage at an individual input. [Houze's report](https://aixiv.online/abs/2611.00365) describes fixed-shift criteria with one and two free primes and a Kneser-type criterion. Here the set S comes from fixing a shared prime of the controller and allowing both k₀ and rk₀. No priority or dominance claim is made. The [conditional least-nonresidue bounds](https://arxiv.org/abs/1309.3595) do not supply the joint divisor condition. No GRH assumption enters the checks.

Reproduce with nice -n 10 python3 exit_graph.py and compare against exit_graph.log.
