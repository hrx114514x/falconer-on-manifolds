# Separated distances and endpoint errors at the lattice scale

Here is a finite version for smooth reversible metrics. Write S=d/2, k=ceil(S). In a fixed bounded sufficiently small chart let points z_i have masses w_i≥0 summing to one. Put

```math
       M=(\sum_i w_i^2)^{-1},\qquad
       \sum_{i\ne j} w_i w_j D(z_i,z_j)^{-s}\le A
```

with fixed k<s<d, finite A and distinct sites. Give the sites two arbitrary real labels f_i,g_i with |f_i−f_j|, |g_i−g_j|≤D(z_i,z_j). For every ε>0 and all sufficiently large M, among the values

```math
                   D(z_i,z_j)+f_i+g_j\qquad(i\ne j)
```

one can find ≳_{ε,A,s} M^{2/d−ε} values separated by at least M^{-2/d}. Constants can also depend on the fixed metric and chart. The values are counted as real numbers; an ordered pair producing a value need not be unique. In even dimension the condition on s is just s>d/2. In odd dimension the proof imposes the stronger s>(d+1)/2, or a separate tube avoidance condition below. No minimum separation of the sites is assumed. For equal weights M is the number of sites.

**Proof.** Set R=2^N comparable to M^{1/S}, rounding upwards. Remove points of individual mass >10/M and those whose off-diagonal s-potential exceeds 10A. Each removal costs mass at most 1/10. On normalizing, the resulting probability on a ball of radius h is O_A(h^s+M^{-1}): choose one retained site in the ball and use its potential in the doubled ball, adding its own mass separately. Two compact subpatches of mass bounded below, separated by a fixed positive distance and with all cross directions in one fixed small cap, may be chosen with uniform parameters. In fact first discard a neighbourhood of the diagonal of product mass ≤1/2 using the ball bound, then take a pair in a fixed sufficiently fine finite grid cover. In what follows each marginal is restricted to one patch and normalized; constants are still independent of M.

At all radii h≥R^{-1} these laws have a uniform S-ball bound. A bounded piece of any exp_x V with V a k-plane has h-neighbourhood covered by O(h^{-k}) balls of radius O(h), uniformly. For h≥M^{-1/s} the covering gives mass O(h^{s-k}); for smaller radii down to R^{-1} use the bound at M^{-1/s}. Thus the mass is O(h^{(s-k)S/s}) down to R^{-1}. This supplies all the directional plate assumptions for [radial.md](../geo_radial/radial.md) up to any fixed u<S sufficiently close to S. In fact the only integer crossed below u is k−1. In dimension two use the plate estimate itself as the positive starting exponent, as in critical.md. As a variant, any fixed s>S suffices if the retained sets already satisfy such k-plane neighbourhood avoidance with a positive exponent down to R^{-1}. The bootstrap uses ball bounds only at scales ≥R^{-1} in all regularizations and contact arguments. Alternatively smooth the probabilities at scale R^{-1} first and extend the labels by the 1-Lipschitz extension formula. This gives exact S-ball bounds at every smaller scale, while the plate requirement concerns only the stated range. We use the smoothed version to avoid grid boundary conventions.

We give the finite estimate applying the [critical argument](critical.md) and [unit cutoff](unit.md). For any prescribed ξ>0, put m=floor(S)+1 and take u<S close enough to S that b=d−2u<ξ/4, u>m−2 and u>d−m. In the cutoff construction take simplex dimension m, with τ small enough that d−m+(m+1)τ<u. The cap cost in unit.md §1 is still a positive power because u>m−2. In even dimension this simplex dimension exceeds the radial plate dimension k by one. The contact bootstrap gives the angular hypotheses with any fixed small power loss, outside a power-small exceptional pair mass. Use the unit tests in the variable metric as in unit-metric.md. In the projection bound (5) of unit.md an annulus of radius B now costs an additional B^{d−2u}. After the sinc bound this gives precisely the factor 2^{−(1−b)(h-p)} in critical.md. The two normalizations there and the identity d−1+(1−b)=2u are unchanged. The fixed powers of the reciprocal cutoff width in unit.md §4 cost as little as desired after choosing its exponent last. No tangent exception enters since the finite plate bound applies uniformly.

For this **single** N fix the two class partitions and all tests for base [0,N]. Their common success relation K has mass at least 1/2 for large N. For L≤N use the mask products of [0,L], including all extra tests anchored at depths ≤L, and zero on the common class discards. Use the actual shifted scalar and the unshifted bounded positive distance weight at the root. These are decreasing positive measures in L, dominating the weighted image λ of K. For each frequency block use the same approximant for the whole block. The proof of critical.md gives

```math
            \int_{|r|\le R/2}|\widehat\lambda(r)|^2\,dr\lesssim R^\xi.
```

Here the intermediate value of κ in the scale recursion, then its σ, then the extra cutoff exponent, and finally the cap loss are small in that order. The multipliers occurring a bounded number of times have bounds independent of M and of the labels. Unlike an infinite-scale dimension argument this needs just one good relation K at the chosen resolution. The roots are uniformly separated, so the total λ-mass is bounded below independently of R.

A squared-sinc majorant now bounds the λ×λ mass at scalar difference ≤C/R by O_C(R^{-1+ξ}) for any fixed C. Therefore any union of intervals of length C/R carrying λ has at least a constant times R^{1−ξ} distinct bins in the ordinary grid of that width, by Cauchy–Schwarz. Every smoothed distance differs from the corresponding original labelled distance by O(1/R), by the triangle inequality and the label bounds. A maximal M^{-1/S}-separated sublist of the original values covers the smoothed values after a fixed enlargement. It must have cardinality ≳R^{1−ξ}. Choosing ξ sufficiently small proves the claim. □

This deduction is related to [BIY §13](https://arxiv.org/pdf/2611.14867v1#page=102), whose planar Euclidean result uses the unshifted distance and an energy hypothesis. The argument here treats arbitrary unit Lipschitz labels with the same spacing exponent and the stated variable metrics.
