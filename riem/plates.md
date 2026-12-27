# Geodesic plate removal by averaging transverse intersections

This is the odd-dimensional input in the version of the Falconer argument on a Riemannian manifold. Compare Burstein–Iosevich–Yavicoli (BIY, arXiv:2611.14867v1), Lemma 6.9. Ordinary planes with different origins are replaced by immersed radial exponential images of tangent planes. The selected plates need not admit a small global net or coincide away from a crossing point.

Work inside a sufficiently small geodesically convex coordinate ball of a smooth d-dimensional Riemannian manifold. Allow a fixed larger normal neighbourhood of its closure at every point. Take two separated compact supports X,Y and s-Frostman probabilities μ,ν on them. Use any fixed smooth frames, and let v_x(y) be the unit direction at x pointing to y. Let k<d be an integer, with s>k−1. Assume both measures give zero mass to every smooth local k-dimensional submanifold. We will use this when d=2k−1 and k−1/2<s<k.

For every 0<ω<1 there is a decreasing sequence Γ_N of relations between X and Y, of positive limiting product measure, constant on pairs of coordinate grid cells at depth floor(ωN). For some c>0 its excess mass over the limit is O(2^{-cN}). For some ζ>0, uniformly in N, x and the k-plane H in the tangent space at x,

```math
 \nu\{y:(x,y)\in\Gamma_N,\ \operatorname{dist}(v_x(y),H)\le u\}\lesssim u^\zeta
 \qquad(2^{-N}\le u\le1),
```

and conversely with roles reversed. Constants may depend on the supports and measures. Half-open cells fix unique membership.

1. Uniform geometry. Identify each tangent space with Euclidean space by the frame. For a k-plane H let S(x,H) be the patch exp_x H in the larger neighbourhood, and

```math
 L_{x,H}(y)=\Pi_{H^\perp}\log_x(y),\qquad
 V_{x,H}(y)=\ker D_y L_{x,H}(y).
```

Use frames at y for this last space. After taking the coordinate ball small, L and its first two derivatives in y are uniformly bounded and the d−k nonzero singular values of the first derivative are bounded below. The planes V vary smoothly in y with uniform bounds. Crucially, if |L_{x,H}(y)|≤Cr at separated points, then

```math
 \operatorname{dist}(v_y(x),V_{x,H}(y))\le C' r. \tag{1}
```

Indeed the geodesic from y to x, after applying log_x, is the radial segment decreasing linearly to zero. Its unit initial tangent maps to −log_x(y)/dist_g(x,y). The derivative bound on the normal directions gives (1). On separated supports the functions |L| and dist(v_x(y),H) are comparable.

2. Two selected tubes. Write a=s−k+1>0. Fix a small α in (0,1/4) and a fixed width factor C. If |L_{x,H}(y)|,|L_{x',H'}(y)|≤Cr and the operator distance between the orthogonal projections onto their V-planes at y exceeds r^α, then the joint derivative of the two L's has at least d−k+1 singular values ≥c r^α. Indeed the normal spaces contain a unit vector in the second with projection onto the first tangent of size ≳r^α, by the equal dimensions; append the corresponding linear combination of rows to an orthonormal basis of the first normal space. Changes of coordinates only affect constants.

The ν-mass of the set of these y is at most

```math
 C_1 r^{a-C_d\alpha}. \tag{2}
```

Here is a direct covering argument. Use O(r^{-dα}) balls of radius εr^α. At an incident point of each, take d−k+1 orthonormal output combinations of the joint L with independent gradients as above, complete by k−1 orthogonal input coordinates spanning the common kernel of those gradients, and keep these choices fixed on the ball. This full map has smallest singular value ≳ r^α there in the quantitative sense that it increases each distance by at least c r^α. This follows by comparison with its derivative at the chosen point along a line segment, taking ε small. The constrained image is covered by O(r^{-(k-1)}) boxes of side r, since the extra coordinates are bounded. Their inverse images have diameter O(r^{1-α}), giving the exponent s(1−α)−(k−1)−dα in (2). Enlarging C_d to 2d suffices. This argument includes k=1.

3. Greedy selection at one scale. Fix α so small that a−2dα>a/2, and b>0 much smaller, say b<min(a/100,α/100). Start with all pairs at a large integer depth j₀. At each j≥j₀ put r=2^{-j}. In each occupied first-coordinate cell pick one representative x₀ in X. On the not yet deleted fibre of this cell, whenever the y-mass of |L_{x₀,H}(y)|≤C₀r is greater than r^b for some H, select such a plate and delete the entire products with second-coordinate j-cells meeting this condition in the remaining fibre. The constant C₀ absorbs moving x within a cell. Repeat until no such choice is possible, then perform the same operation with X,Y reversed. Each cell selects at most r^{-b} plates. The remaining relation G_j is a union of j-cell products. For every actual x, the remaining y-mass at direction distance ≤r from any k-plane is at most r^b. This holds in reverse as well. An actual pair removed in the first operation has |L_{x₀,H}(y)|≤C r for a selected plate at its representative. In (1) replacing v_y(x₀) by v_y(x) changes the estimate by O(r). There are only finitely many choices to make at each depth.

4. Mass removed. Consider first-orientation deletions and label each removed pair by its first selected plate, so each such pair has a single plane V at its y. These labels are measurable. For fixed x,x', take the union over at most r^{-2b} pairs of plates. By (2) and Fubini,

```math
 \int \mu^{\otimes2}\{x,x':(x,y),(x',y)\text{ newly deleted in this orientation},
             \ \|\Pi_V-\Pi_{V'}\|>r^\alpha\}\,d\nu(y)
 \ \lesssim r^{a-2d\alpha-2b}. \tag{3}
```

At a given y with deleted x-mass m>0, if the integrand is e, averaging gives one plane such that all but at most e/m of that mass have plane within r^α of it. The resulting directions v_y(x) are within C r^α of this one plane by (1). In particular, if any such cap-of-plane has mass ≤M in the previous surviving relation, then m≤M+sqrt(e), by solving m≤M+e/m. No measurability of the plane selected at y is needed.

Take j'=floor(αj/2). For j large with j'≥j₀, C r^α≤2^{-j'} and the previous relation is contained in G_{j'}. The reversed conclusion of step 3 at j' gives M≤2^{-bj'}. Integrating the last bound on m and using (3) proves a power bound for the newly lost mass. The same applies in the opposite orientation. The geometric sum gives a power-small tail.

5. Initial scales. For j₀≤j≤J=ceil(4j₀/α) use one batch with r₀=2^{-j₀}. Count at most (J+1)2^{bJ} selected plates per x, including different representatives, and enlarge every tube to C r₀. In (3) replace r^{-2b} by (J+1)^2 2^{2bJ}. Choose b smaller if necessary so that 8b/α<a/4. The resulting integral tends to zero as j₀ tends to infinity. For M now use the supremum, over y and H, of the original μ-mass of directions within C r₀^α of H. This tends to zero by compactness: a contrary sequence would give a positive mass on a limiting exp_y H. This is excluded. The same argument applies in reverse. Thus the sum of all losses is <1/2 for sufficiently large j₀.

Set Γ_N=G_{floor(ωN)} with the full relation before j₀. For intermediate radii take a preceding dyadic scale, and for radii below the last scale use its bound. This gives ζ=ωb and finishes the proof.
