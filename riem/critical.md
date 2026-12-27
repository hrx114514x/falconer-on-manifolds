# The same variable metrics at and below the critical dimension

Continue the notation of [the main argument](main.md). We apply the block comparison in [Wang, §§3–6](https://hexagonmath.org/pdf/2612.08524v1#page=17) to the variable phase and the original-dimension radial bootstrap. No assertion of positive length at equality is involved.

Let (d−1)/2<s≤d/2. For two finite s-Frostman measures μ, ν in a sufficiently small common chart and **every** Borel relation P of positive product measure,

```math
 \dim_H D(P)\ \ge\ 2s-d+1 .
```

In particular the distance set of any compact E of dimension d/2 has Hausdorff dimension one, even if its packing dimension is larger. For this consequence restrict to one small ball meeting E in dimension >s for each s<d/2, use Frostman there, and let s increase. The same conclusion for general dimension a is the lower bound min(1,max(0,2a−d+1)).

Take t with 0<t<2s−d+1. It is enough to work in separated small products meeting P in positive measure. Set k=ceil(d/2), so s>k−1. Use the decomposition in main.md into diffuse and smooth k-patch restrictions, now for both parities.

For the double-patch tangent case of §2 of main.md the rank argument is unchanged, including k=1 when only the radial derivative is needed. On one positive product the Fourier shell estimate is O(R^{k+1−2s}), also when that exponent is nonnegative. The corresponding t-energy is finite because t<2s−d+1≤2s−k. Here we used k≤d−1. A compact positive part of P in this product therefore has distance image of dimension at least t, since its pushforward is dominated by this measure and Riesz energies have nonnegative kernels.

In all remaining cases choose u,u′ with

```math
 (d-1+t)/2 < u < u' < s,\quad k-1<u,\qquad b=d-2u,\quad \theta=1-b>t .
```

There is a positive-measure part Γ of P such that the two angular fibres of Γ obey uniform r^u cap bounds on all scales. Indeed in the transverse case use (1) of main.md and the same integration at exponent u′. Delete at each sufficiently fine dyadic scale the pairs with own cap mass >r^u, for summable cost O(r^{u′−u}), and enlarge hits by a fixed factor. In the diffuse case take the limiting Γ of plates.md close enough to full that it meets P in positive measure. The interval [s−1,u′) has only the one integer k−1 for d≥3. Apply the bootstrap of radial.md with target u′ and fixed exponent loss smaller than u′−u, summing its deletions at sufficiently large N. For d=2 with s≤1, the plate bound itself supplies a starting positive cap exponent q₀<min(ζ,u′), since a small cap lies in a narrow linear 1-plate. Start the same bootstrap at q₀ instead of s−1. There is no integer left and the only uses of s>1 in its proof were to obtain a positive initial exponent and the trivial starting bound. The contact argument uses only q₀<s. This proves the assertion about Γ.

We detail the modifications to [the quantitative analytic proof](../geo_eikonal/geodesic.md), in particular the change of exponents, since the outer gain above S=d/2 is no longer available. Use R=2^N, choose κ small, then σ≪κ. Keep the same spatial classes and lists, but replace S by u in the mass profile A_j and in the tests. We have A_j≥−O_d(σ). Angular parameters are unchanged. In the scalar projection test on [p,h], replace 2^{−(h−p)} by 2^{−θ(h−p)}. Indeed the Fourier annuli B up to 2^{h−p} in that proof now cost B^{d−2u}=B^b instead of 1. Thus both types of tests still fail on at most O(R^{-σ}) mass of either angular fibre; the constant in the test can absorb the factor 1+log R and every fixed aperture change. All support and derivative assertions are unchanged.

Change the prefactor of the independent angular energy to 2^{2u(v−a)} and that of the positive count to 2^{θ(h−a)} at end depth h. With this convention the shell conversion (A) has an additional factor 2^{b(v−a)} on its right. In the graph step the ratio 2^{2u(p−a)} exactly cancels the two linear profile increments. Thus (B) is unchanged. In the six reductions of the analytic proof the suffix projection now pays for exactly the new ratio 2^{θ(h−p)}. The Fourier majorant for a positive count has gained the extra factor 2^{−b(h−a)}, so the high conversion pays 2^{−b(h−v)}≤1 net, and the same factor only helps the low step. Direct and near use the new angular ratio just as for the graph. The far reduction has the old pair of stationary gains 2^{−(d−1)(v−j)} at new start j, but the bin estimate now pays 2^{−θ(v−j)}. Since d−1+θ=2u the product cancels exactly the angular ratio. Hence all transitions and their payment with the two-depth potential hold unchanged. In particular the analogue of (E) starting at depth 0, with current interval [0,v] and retained base [0,L], 100ceil(κN)<v≤L≤min(N,v+σN), is

```math
             H_0^{[0,L]}(0,v) \le R^{O_d(\kappa+\sigma/\kappa)+o(1)} .
```

Here A₀=0 and the potential is ≥−O_d(σ). Its payment uses just the current intervals, with the same direct-step allowance L−v≤σN. The implicit constants can be taken uniform in the depths at fixed u.

For every N use its own regular classes. For each 0≤L≤N define τ_{N,L} to be the pushforward of the **full** product weighted by D^{−(d−1)/2} and by the two level-zero mask products for the lists M(0,L), zero on discarded classes. These measures decrease in L since the lists are nested and the regular classes are fixed for this N. The failure bounds on Γ are summable over all N large: fix the pin and its class, use the opposite restricted angular fibre for all its tests, sum over the polynomially many tests, integrate with the original weights and repeat in the other orientation. Add the class discards. Thus there is a compact positive part K⊂Γ where all masks equal one for every N sufficiently large and every L≤N. The fixed positive measure

```math
 \lambda = D_\#(D^{-(d-1)/2}1_K\mu\otimes\nu)
```

is dominated by every τ_{N,L} at those N. Its support is in D(P).

For the shell at v in the preceding display, the inverse conversion is valid since the longest mask has length ≤L/2≤v/2+σN. At the root apply Cauchy–Schwarz in the radial variable immediately, duplicating each single endpoint law and all its masks in its own angular energy. The two factors satisfy the preceding angular estimate. By the extra factor in the shell conversion and the triangle inequality when adding the original class weights we get

```math
 \int_{2^{v-1}\le |r|\le2^{v+1}}|\widehat{\tau}_{N,L}(r)|^2\,dr
 \ \lesssim\ 2^{bv} R^{O_d(\kappa+\sigma/\kappa)+o(1)}.
```


Finally use E_L(η)=∫(1−2^{−L}|r|)_+ |η̂(r)|²dr. This is monotone on positive measures by nonnegativity of the inverse transform of the triangle function. Start at L₀=101ceil(κN), taking 101κ<1, with E_{L₀}≤C2^{L₀}. Increase L by floor(σN) up to N, truncating the last step. For consecutive L′<L use weight at least 1/2 below 2^{L′−1}, and sum the shell estimate on the rest. Then

```math
 E_L(\tau_{N,L})\le 2 E_{L'}(\tau_{N,L'})
         +(N+1)2^{bL}R^{O_d(\kappa+\sigma/\kappa)+o(1)} .
```

There are O(1/σ) steps independently of N. Therefore

```math
 \int_{|r|\le2^{N-1}}|\widehat\lambda(r)|^2\,dr
 \le2E_N(\tau_{N,N})\lesssim R^{b+O_d(\kappa+\sigma/\kappa)+o(1)} .
```

Take κ then σ small enough that the last exponent is less than 1−t for all sufficiently large N. The Fourier formula for t-energy in one dimension gives finite energy on summing the dyadic shells, proving the claim. □
