# Sharp exceptional dimension for Fourier decay, and a reversible Finsler realization

For every 1<s<2 we construct two disjoint compact planar sets E and P, of dimensions s and 2−s respectively, and a smooth strictly subunit endpoint shift of a reversible smooth strongly convex norm distance, such that for *every* pin y∈P, the shifted distance set from E has length zero and Fourier dimension zero. Thus the exceptional exponent in [planar-max.md §3–4](planar-max.md) cannot be reduced in the class with smooth subunit shifts. The source can carry a measure with ball exponent exactly s. We also realize these same cross distances as actual distances of a smooth reversible strongly convex Finsler metric on the plane. The bounds on the exceptional set for this example follow on the pin patch directly from the shifted norm theorem. No claim of sharpness for the **Euclidean distance without shifts** is made.

## Geometry

Choose a reversible smooth strongly convex planar norm F₀ agreeing on a cone about v₀=(0,1) with
 F₀(a,b)=b+a²/b.
This is possible as in [norms.md](../riem/norms.md), since half the square has Hessian diag(2,1) there, and the ellipsoid with that quadratic form matches the two-jet at v₀. Take a small fixed λ>0. Near the source point (0,1) prescribe
 f(a,b)=−b−(a²+λ²)/b.
This is the negative of the average of the two F₀ distances from the points (±λ,0). Its dual gradient norm is strictly below one, by strict convexity of the dual unit sphere and distinctness of the two directions. At the centre its gradient is (0,−1+λ²). Extend it to a smooth function with a uniform bound F₀^*(df)≤1−ρ everywhere for some ρ>0, keeping the prescription on a smaller open set. Indeed interpolate to its affine tangent by a radial cutoff on a small ball: the difference from the tangent is O(r²) and its derivative O(r), so the transition changes the gradient by O(r) uniformly. The resulting gradient values lie in a compact subset of the open dual ball.

For z=(a,b) in that smaller source patch and y=(u,0) near zero,

```math
 F_0(z-y)+f(z)-f(y)
 = -2u\,a/b+(u^2-\lambda^2)/b - f(y).
```

The map z↦(A,B)=(a/b,1/b) is locally bi-Lipschitz, with a smooth inverse on its image. Writing C(u)=u²−λ² and θ(u)=−2u/C(u), we get exactly

```math
                  C(u)\,[B+\theta(u)A]-f(y).                            (1)
```

Here C is bounded away from zero and θ is a smooth bi-Lipschitz coordinate on a sufficiently short pin interval. Only linear projections are left.

The shifted norm is the directed distance of F₀(v)+df_z(v), by integration of an exact differential and minimization of the norm length of the path. To obtain a *reversible* metric, at each z let Q_z be the Hessian at v₀ of half the square of H_z(v)=F₀(v)+df_z(v). The norm H_z is positive and strongly convex: dH_z⊗dH_z+H_z Hess F₀ is positive definite, since the possible kernel of the second term is radial, where dH_z does not vanish. The ellipsoid (v^T Q_z v)^{1/2} matches H_z through order two at v₀ by homogeneity. Modify this ellipsoid in a small positive cone by adding a smooth angular cutoff times its difference from H_z with the sign chosen to recover H_z in the inner cone; do the reflected modification in the negative cone. The resulting F_z is smooth off zero, even and strongly convex for sufficiently small aperture. Indeed the uniform angular C² error from patching is O(aperture) by the matching jets and compactness of the family of df_z. Shrink both source and pin patches once more so all z−y lie in the inner positive cone.

For a fixed such v=z−y the covector field dF₀(v)+df_w at any point w equals the supporting differential d_v F_w(v) and is the differential in w of the scalar function dF₀(v)·w+f(w). Integration on any competing curve from y to z costs at least F₀(v)+f(z)−f(y). The straight segment attains this. Thus the reversible metric has (1) as its actual distance on the chosen product, without an assumption about competitors staying inside the cone.

## Projection sets with phase alignment

Fit a closed rectangle in the (A,B) source chart and a compact interval in the θ-coordinate patch. Use a rapidly increasing sequence of integers R_j and positive ε_j↓0 with ε_j<(2−s)/8. Put
 Q_j=⌊R_j^{s/2+ε_j}⌋,   H_j=⌊R_j^{1−s/2−2ε_j}⌋,   δ_j=R_j^{-1}.
Inside each previous source square keep the closed squares of half-side δ_j centred at pairs of rationals of denominator Q_j, staying in its middle half. Similarly in each previous pin interval keep closed intervals of half-length δ_j centred at reduced fractions p/q with H_j/2≤q≤H_j in its middle half. The first step is inside the initial patches. Make R_j sufficiently large that δ_j is much smaller than Q_j^{-1} and H_j^{-2}, that R_j^{-ε_j}→0, and for instance that
 (1+log R_{j−1})/log R_j ≤ ε_j².
Choose it also large enough for the counting bounds below at all finitely many previous parents.

There are ≳δ_{j−1}² Q_j² source children per parent and ≳δ_{j−1} H_j² pin children per parent. The first follows by grid counting. For any fixed bounded interval I the number of reduced fractions in I with H/2≤q≤H equals c|I|H²+O_I(H log H), with c>0, by Möbius inversion: counting all multiples of m in numerator and denominator gives (3/8)|I|(H/m)²+O_I(H/m+1), and the main coefficient is multiplied by ∑ μ(m)/m²=1/ζ(2). The spacing between distinct fractions is at least H^{-2}. We use this only for finitely many fixed I before choosing the next H.

Let the two limit sets carry the uniform child-splitting measures. Their dimensions are exactly s and 2−s. For the upper bound use the O(Q_j²) and O(H_j²) total intervals or squares at depth j. For the lower bound, the mass of each source child is ≤C δ_{j−1}^{−2} Q_j^{-2}≤δ_j^s for all sufficiently large j, by the growth choice. Each pin child has mass ≤C δ_{j−1}^{−1}H_j^{-2}≤δ_j^{2−s−o(1)}. For δ_j≤r≤δ_{j−1} a ball meets boundedly many parents. Within one parent, when r is below the centre spacing up to constants, it meets O(1) children, giving the stated powers at r (at any fixed exponent <2−s for pins). Above the spacing it meets O((rQ_j)²) source children or O(rH_j²) pin children. The fraction of the parent's mass it meets is then ≲(r/δ_{j−1})^2 or ≲r/δ_{j−1}, respectively. The parent mass estimates now give the full range of ball bounds. Pull both sets back to the original patches.

For a fixed limiting direction θ, choose its approximating p_j/q_j as above. Every source point (A,B) satisfies, uniformly,

```math
 \operatorname{dist}\big(Q_j q_j(B+\theta A),\mathbb Z\big)
       \lesssim Q_j H_j\delta_j\lesssim R_j^{-\varepsilon _j}\longrightarrow0 .
```

Consequently the projection is covered by O(Q_j q_j) intervals of length O(δ_j) and has length zero. The Fourier transform of *any* probability on that projection tends to one along the frequencies 2πQ_j q_j. Hence the Fourier dimension is zero. Affine rescaling by C(u) and translation preserve both claims. This proves the example.

## The obstruction exists in every dimension

In dimension d≥2 and for any 1<s<d the same construction produces s-Frostman sources of dimension s and bad pins of dimension d−s. This states a lower obstruction; it uses no asserted upper bound in higher dimension. Write n=d−1, a,u∈ℝ^n, replace a² by |a|² and u² by |u|², and use the two fixed opposite horizontal offsets of length λ in the first horizontal coordinate. The direction coordinate θ(u)=−2u/(|u|²−λ²) is a diffeomorphism near zero, and the projected scalar is B+θ·A. Use
 Q_j=⌊R_j^{s/d+ε_j}⌋,    H_j=⌊R_j^{1−s/d−2ε_j}⌋,    0<ε_j<(d−s)/(8d).
Source children now have spacing Q_j^{-1} in d dimensions. Direction children in n dimensions can be chosen with spacing h=H^{-1−1/n}, and their count in a parent of side L is ≳_n L^n H^{n+1}. The proof is included because arbitrary multivariable rationals of denominator ≤H need not be so separated.

For each vector θ in the middle quarter of the parent, the pigeonhole principle applied to the fractional parts of qθ, 0≤q≤H, gives 1≤q≤H and an integer p with ∥qθ−p∥_∞≤C_n H^{-1/n}. The vectors for which such a choice exists with q<ηH have volume at most C_n'η L^n+o_{L,n}(1). Indeed the q-th family uses O_n((Lq+1)^n) boxes of volume O_n(H^{-1}q^{-n}), and summing this gives the claim. Fix small dimensional η>0. At least a constant fraction of the parent is therefore covered by boxes of radius C_n h/η about rational centres with ηH≤q≤H in the middle half, for H large depending on L. Select a maximal h-separated set of these centres. A fixed enlargement of their boxes covers the same fraction, proving the count.

Since d−s<n, these spacings are much larger than R_j^{-1}. Below the spacing use the child mass ≤C_nδ_{j−1}^{−n}H_j^{-d}, and above it use the volume count O_n((r/h)^n). Thus the pin dimension is d−s by the previous argument. The source children give ball exponent exactly s by the same calculation in d dimensions. The phase alignment calculation has just a factor n in its constants. In particular, even for s>d/2 no theorem valid uniformly for this class of distances can reduce the exceptional exponent below d−s.
