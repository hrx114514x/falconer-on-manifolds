# Falconer distances in variable metrics

The argument uses [Ren, Theorem 1.8](https://arxiv.org/pdf/2309.04097#page=5) and the analytic descent in [Burstein–Iosevich–Yavicoli, 2611.14867v1](https://arxiv.org/pdf/2611.14867v1) (BIY), which builds on the [September 2026 Euclidean Falconer manuscript](https://github.com/openai/math/tree/main/preprints/The-Falconer-distance-conjecture-in-all-dimensions-September-23-2026). BIY §1.8 asks the Riemannian question. We also use the transverse-fibre idea of [Wang, 26 December 2026, §2](https://hexagonmath.org/pdf/2612.08524v1#page=4).

**Claim.** Let M be a smooth d-dimensional Riemannian manifold, d≥2. More generally allow a smooth reversible strongly convex Finsler metric (smooth away from zero, positive definite fibre Hessian of half the squared norm). Denote its distance by D. Then every compact E of Hausdorff dimension strictly greater than S=d/2 determines a set of distances of positive length. There is a probability on that set with a density in the Besov space B^δ_{1,∞} and Fourier transform O((1+|r|)^{−δ}) for some δ>0.

In fact for any two finite s-Frostman measures μ and ν, s>S, supported in one sufficiently small coordinate ball, the distribution D_#(μ×ν) is absolutely continuous. Its restriction to pairs off the diagonal before taking the image is a countable sum of absolutely continuous measures, each dominated by a measure whose density is in some L^{1+ε}. The latter exponents and constants need not be uniform over this sum. In particular any positive product-measure Borel relation in such a ball determines distances of positive length. For distances from a fixed point, see [pinned distances](pins.md).

## Ingredients of the proof
* [Curved plate removal](plates.md), especially (1)–(3), proves the power-law coarse exclusions needed in odd dimensions.
* [The directional bootstrap](../geo_radial/radial.md) uses Ren's straight tube theorem on just one short interval after linearization. It takes place in the original dimension.
* [Transfer by a common eikonal parameter](../geo_eikonal/geodesic.md) gives the analytic implication from prepared pairs. This includes the changes to the phase, masks, cell graph, oscillatory integral estimates, and the state reductions of BIY. A Euclidean distance theorem by itself would not justify this transfer.

## 1. Local geometry and preparation

Decrease the common Frostman exponent to s=S+χ with 0<χ<1/2. It suffices for the product assertion to work on separated small compact patches of positive mass in a common strongly convex ball, as in the transfer proof. Indeed the diagonal is null, and the off-diagonal is a countable union of such products. Normalize the restricted measures. All distances and norms on a fixed chart are comparable to the Euclidean ones; the level sets in the proof concern the metric D itself. In the Finsler case exp and log are used smoothly away from the zero section only. This is enough in plates.md, where all estimates on log_x(y) are on fixed separated pairs. For example, in a sufficiently small chart the inverse function theorem on each sphere of directions and the expansion exp_x(tu)=x+tu+O(t²), smooth in (x,u,t) for |u|=1, give the uniform nonsingularity used there. This expansion follows by solving the smooth geodesic ODE with nonzero initial velocity for time t and using homogeneity. Reversibility gives the opposite ray for the opposite orientation. The standard local minimizing property may also be seen by integrating the unit dual differential of the local distance from the base point along each competing path. Paths leaving the larger fixed ball cost more than the distances used here.

Use the following conclusion of geodesic.md. Given the two compact patches, choose σ sufficiently small for the analytic estimates and then ξ>0 sufficiently small. At R=2^N suppose Γ_N is given by rectangles with at most R^ξ cells on either one of the sides. Suppose it approaches Γ in product measure with error O(R^{-c}) for a fixed c>0 and contains a subrelation G_N losing O(R^{-c}) more. Suppose each directional fibre on G_N, namely the opposite measure on that section seen from the fixed pin, gives caps of radius R^{-1}≤r≤1 mass O(R^σ r^S). Both orientations must satisfy this. Then for positive-mass Γ,

```math
 D_\#(1_\Gamma D^{-(d-1)/2}\,\mu\otimes\nu)
```

has the Besov and Fourier estimates above. To be explicit, the estimates in the transfer proof are a total variation error O(R^{-e}) relative to that fixed measure, and squared L² Fourier mass O(R^{-γ}) on [R/2,2R] for its approximants, with e,γ>0. BIY Lemma 12.4 applies with δ=min(e,γ/2). The weight is bounded above and below, and its reciprocal on the separated interval has a compactly supported smooth extension. Multiplication by such an extension preserves the estimates, either by the translation characterization of the Besov space and Fourier convolution or directly from the frequency decomposition.

In even dimensions, for the directional bootstrap with τ=S there is no integer in [s−1,S). Apply it with Γ_N=Γ equal to all pairs. This meets the cap condition (use the loss exponent σ/2). Thus these products are done.

In odd dimension d=2k−1, k≥2, there is exactly one integer k−1 in [s−1,S). First suppose neither measure charges any smooth k-dimensional patch. Use plates.md with ω so small that dω<ξ. The grid bound including any fixed factor is then ≤R^ξ for N large. All hypotheses for the sole integer in the directional bootstrap hold with exponent ζ=ωb. The result with loss σ/2 again supplies the cap estimate with a power-small exceptional mass at every N. The order of choices matters: the cap deletion exponent can depend on ω, the plate exponent and σ. It only needs to be positive. The resulting Γ can have mass arbitrarily close to one, by taking the starting depth of plate exclusion large. If B is a null set of distances, its inverse image has zero measure on every such Γ and hence zero product measure. This proves absolute continuity in the diffuse case.

## 2. What happens when a measure charges a smooth patch

Decompose each measure as a countable sum of restrictions to smooth k-patches and a residual measure giving every such patch mass zero. To do this take the supremum of the masses of countable unions of patches, and take the union of a sequence approaching the supremum, disjointizing by Borel differences. Local embedded patches can be taken relatively compact with smooth extensions. It suffices to treat each pair of components. The only new case has, after swapping sides if needed, ν supported on a k-patch N.

At a pair (x,y) with the direction from y to x transverse to T_yN (meaning not contained in it), the direction map π_x restricted to N has injective differential at y. Its full differential has as kernel the tangent line to the joining ray. Work on a sufficiently small product around that pair so that π_x restricted to the second patch is uniformly bi-Lipschitz onto its image, using k output coordinates realizing a nonsingular minor. Thus all y-direction masses at x are O(r^s).

For the other orientation, for fixed distinct x,x' on the first side,

```math
 \nu\{y:|\pi_y(x)-\pi_y(x')|\le r\}\lesssim
       \min(1,(r/|x-x'|)^s).                                      \tag{1}
```

Indeed the condition puts x' within O(r) of the ray through x from y. Seen at x the direction to y must lie in one of two O(r/|x-x'|)-caps around ±π_x(x'). This follows by following the ray to the same time as the ray to x', then applying the direction map at x, with derivative O(1/|x-x'|); for |x−x'|≲r use the trivial bound. Use the bi-Lipschitz bound just obtained. For S<t<s integrate (1) against the first measure twice to get O(r^t), by finite t-energy. Delete pairs at which the corresponding cap about their own direction has mass bigger than R^{σ/2}r^S at any dyadic radius R^{-1}≤r≤1. The union bound costs O(R^{-σ/2}∑r^{t-S})=O(R^{-σ/2}). Each cap meeting a retained fibre can now be enlarged and centred at a retained point. This is exactly the desired second orientation, with Γ_N=Γ the full local product. Countably many such products suffice.

It remains to treat pairs where the ray is tangent at y. For fixed y they satisfy x∈S_y=exp_y(T_yN) locally. Here S_y is a smooth k-patch away from y. There is zero such mass in the first diffuse component. Otherwise write the first patch as M₁. For fixed y, almost every x in this intersection with respect to the first measure has

```math
                   T_xM_1=T_x S_y .
```

Indeed at any point of unequal tangents a defining function of S_y restricts to a submersion on M₁, and the corresponding part of the intersection is locally contained in a smooth (k−1)-dimensional set. Use a countable cover, s>k−1 and Fubini. These conditions are measurable.

At any pair with tangent equality, write u,v for k local coordinates on M₁,N respectively, and F(u,v)=D(x(u),y(v)). We claim that the mixed matrix for the phase τF with rows (τ,v) and columns u has rank k at every τ≠0. At fixed y, vary x in S_y in radial and angular coordinates. This is legitimate for the differential in u by tangent equality. The differential d_yD restricted to T_yN is minus the Legendre covector of the unit tangent of the joining ray, restricted to T_yN. This follows from first variation in the initial point. The restricted Legendre map of the restricted norm on T_yN has rank k−1 on its unit sphere by positive definiteness of the fibre Hessian. This accounts for k−1 independent angular derivatives and leaves precisely the radial kernel, on which d_xD is nonzero. The additional row ∂_τ contributes that radial derivative. The rank condition therefore persists on a product neighbourhood, with no tangency assumption needed at its other points.

## 3. Classical estimate on such a product

For compactly supported smooth cutoffs in such a product and τ in a compact subinterval of (0,∞), the oscillatory operator with phase RτF from u to (v,τ) has L² norm O(R^{-k/2}). Shrink the product so the gradient in (v,τ) of the phase difference without R between u,u' has norm at least c|u−u'| by the fixed minor. All its derivatives are O(|u−u'|). Integration by parts in the adjoint composition gives a bound C_L(1+R|u−u'|)^{-L} for its kernel. Schur's test proves the estimate.

Take compactly supported restrictions to a smaller product, with cutoffs identically one there. In each of u and v replace the measures by smooth frequency truncations at a sufficiently large fixed multiple of R. Each has L² norm ≲R^{(k-s)/2} by the ball bound and Schwartz decay. The incurred error in the double integral is O_L(R^{-L}) for every L. In detail, use a compactly supported smooth Fourier multiplier equal to one up to C R. The joint Fourier transform in u,v of the cutoff oscillatory factor is O_L((1+|ξ|+|η|)^{-L}) when |ξ|+|η|≥CR with C large, by integration by parts in the nonstationary joint phase. Integrate this tail against the bounded Fourier transforms of the measures. For α the unweighted distance pushforward, Cauchy–Schwarz in v and the operator estimate give

```math
 \int_{R/2}^{2R}|\widehat\alpha(r)|^2\,dr
       \lesssim R\cdot R^{-k} R^{2(k-s)}=R^{k+1-2s}.
```

The exponent is strictly negative since k≥2 and 2s>2k−1≥k+1. Again BIY Lemma 12.4 applies with α itself as approximant. Countably many smaller product neighbourhoods cover the rank locus. This finishes the proof of local absolute continuity.

For the claim about a compact set E, choose a Frostman probability of exponent s>S in a sufficiently small ball meeting E in Hausdorff dimension >S, restricting to E. In the diffuse case use one positive Γ. If it charges a smooth k-patch, one may also just restrict both copies to that patch and use §§2–3. The countable cover arguments produce at least one nonzero distance measure with the asserted estimates. Its support is in the compact set of distances. Divide by its total mass. □
