# Pins spread across a family of hypersurfaces

Work in the setting of [hypersurface-pins.md](hypersurface-pins.md) with C¹ source delay f. Suppose π is a real C¹ submersion on the local pin chart, and ν is carried by a set K with

```math
                            \dim_P\pi(K)\le p .
```

Here dim_P is packing dimension. The location of an individual pin need not be regular along its level surface. Arbitrarily many levels can be involved.

**Claim.** For s- and t-Frostman laws μ,ν the pinned image of μ has a density for ν-almost every pin whenever

```math
                              s+t>d+p .
```

For ordinary distances the lower dimension on every positive source section is at least min(1,s+t−d+1−p) when this is positive. For compact source E of dimension a>1 the exceptional pins of zero length inside a Borel K have dimension at most d−a+p. In particular p=0 gives the same bound as for one smooth hypersurface, even if the set of levels is uncountable.

### A thin output coordinate

The estimate in [c1-rank.md](c1-rank.md) admits a counting refinement. Suppose v has n ordinary coordinates and one additional scalar coordinate z, and the mixed minor of rank r uses just the ordinary coordinates on this side. If the projection of the output support to z is covered by O_ε(B^{p+ε}) intervals of length 1/B, the squared estimate has exponent

```math
                           m+n+p-r-s-t+O(\epsilon)
```

with t the ball exponent of the **whole** output law. Indeed first restrict to one z interval of width 1/B. Throughout the complementary scale tree this gives boundedly many z cells at every level. For a fixed z-child label the ordinary sampled-matrix proof works with precisely the old rank r, by fixing the parameter coordinate z in the mixed increment. The cost from summing the labels can be made O(1) independent of the grid ratio L per step: each small interval meets at most a bounded number of z grid cells even at the last level since that width is comparable to 1/B up to fixed root constants. More precisely for parent and child scales k′L^{-j}, the smallest scale is k′L^{-J}≥1/(2Bh) with h≤1 the source root side, so at most four labels occur per step. The parent and child ambient derivative boxes are defined with the full output coordinates, still with bounded enlargement. The final output cell mass is bounded using t in all coordinates. Sum squares over disjoint z intervals, with only the asserted one-time counting loss. No disintegration or lower-dimensional ball hypothesis on any individual fibre has been made.

Pass to countably many pin pieces on which the covering hypothesis holds for each fixed ε by the countable-cover characterization of packing dimension, and use level coordinates (v,z) with z=π(y). For the pinned phase lift as in c1-rank.md, add normalized frequency τ as an ordinary coordinate, use n=d, output exponent t+1, and restore B from the frequency integral. Thus a rank r in the source dimension m₀ with m₀+d−r≤d suffices for an upper bound

```math
                              B^{d+p-s-t+O(\epsilon)} .                 \tag{2}
```

Here r=m₀ is needed. We check it separately.

### Geometry

For the absolute-continuity claim, remove pin components carried by countably many C¹ hypersurfaces or lower-dimensional patches. They have already been handled by c1-rank.md. For the ordinary dimension claim use the same removal with its corresponding energy conclusion. The remaining pin law gives every C¹ hypersurface zero mass. For f present the relation df_x(v_x(y))=1 has zero measure there: at fixed x the equation cuts the smooth strictly convex velocity sphere along a regular hypersurface or a single tangency point, or is empty. Following the rays gives smooth pieces of dimension at most d−1. Thus the scalar row detects the radial source direction.

At a pair let H_y=ker dπ_y. If the ray at y is transverse to H_y, use all d ambient source directions. The differential of the map from x to the restriction d_yD|_{H_y} has rank d−1 with radial kernel. The scalar row gives r=d independently of the level label. If the ray is tangent at y, x∈exp_y H_y. Decompose the source into its minimum C¹ patches M as in c1-rank.md. For almost every such pair T_xM⊂T_x(exp_y H_y). On the latter space the differential of the very same restricted covector has kernel exactly the radial line. Hence on T_xM it is either injective or its kernel is detected by the scalar row. This gives r=m₀=dim M. The tangent planes H_y may change with y. Their continuity suffices for the mixed rank on a neighbourhood, since differentiation in x never differentiates them. Apply (2) by countable local covers, and sum shells or energies as in hypersurface-pins.md. This proves the claim. □

### A version with no given foliation

For ordinary distances there is also the following criterion. Suppose at every dyadic B the pin set K can be covered by B^{p+o(1)} neighbourhoods of affine hyperplanes of thickness C/B in one coordinate chart, with no consistency assumed between successive coverings. Suppose

```math
                         s+t>d+p,\qquad t>d-2+2p .
```

Then the pinned law is absolutely continuous almost surely. The second condition implies p<1 for nonzero pin laws.

Choose 0<δ<1 with (1−δ)(t−d+2)>2p. Any two slabs at consecutive scales with normal lines separated in projective distance by >B^{-δ} intersect inside a bounded set within O(B^{-1+δ}) of an affine (d−2)-plane, by solving two linear equations. Cover the latter neighbourhood by O(B^{(1−δ)(d−2)}) balls of radius O(B^{-1+δ}). Summing over all slab pairs, the total pin mass in these intersections is O(B^{2p−(1−δ)(t−d+2)+o(1)}), summable over dyadic B. Assign each pin the first slab containing it. Almost surely its normal lines converge to a limit with error O(B^{-δ}) by Borel–Cantelli and the geometric tail. Restrict to countably many pieces with uniform starting scale, and denote the limiting hyperplane direction at y by H_y.

The transverse and tangent argument just given still gives full source rank in the columns of H_y and the frequency at almost every pair, using the minimum source patches and Fubini. Work on product neighbourhoods **also restricting the normal direction to a small fixed neighbourhood of a central direction**. The necessary minor stays quantitatively invertible under these changes by continuity, after taking a countable cover. For each large B partition the pins by their assigned slabs. On each slab use affine orthonormal coordinates adapted to it, with the normal as the thin coordinate. The fixed minor may be taken in a smoothly varying orthonormal frame over the small neighbourhood of the central normal. All constants in the one-slab proof are uniform in this neighbourhood. Finite spatial subdivisions to fit coordinate boxes cost fixed constants, and the number of slabs costs B^{p+o(1)} in the sum of squares. This proves (2) without a global level parameter, giving the last assertion. The product and normal restrictions preceding the frequency argument are fixed independently of B.
