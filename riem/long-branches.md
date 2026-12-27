# From a short chart to global pairs on real analytic manifolds

Together with [conjugate-pins.md](conjugate-pins.md) this gives the following extension of [main.md](main.md). On a complete connected real analytic Riemannian manifold, or a complete real analytic off-zero strongly convex reversible Finsler manifold, two finite s-Frostman laws with s>d/2 have an absolutely continuous distribution of **all** pair distances, even if their supports are disjoint and far apart. For (d−1)/2<s≤d/2 the image of every positive product-mass Borel relation has dimension ≥2s−d+1. Local bounds on countably many compact pieces suffice.

In the smooth case without analyticity the same claims hold on the part where at least one minimizing geodesic has nonconjugate endpoints. In particular this suffices on any complete manifold without conjugate points. In the general real analytic case the contribution of conjugate minimizers satisfies the assertions already by the pinned result in conjugate-pins.md and Fubini. For the dimension version apply the positive-section conclusion to one pin with positive source section. The diagonal is null.

Here are the modifications for nonconjugate branches, without requiring a single chart along the intervening trajectory.

## 1. A common parameter from a point just behind the pin

Fix one nonconjugate geodesic from y₀ to x₀ with x₀≠y₀, initially of unit speed. By smooth dependence and the inverse function theorem there is a smooth family of geodesic branches on a product of small endpoint patches. Write L(x,y)>0 for its length. When several branches are present, all estimates on a product concern this chosen L, and we finally restrict to the Borel part L=D. Countably many branch products suffice by second countability in initial position and velocity.

Extend the fixed geodesic a short distance backwards from y₀ to z₀. The segment from z₀ to x₀ remains nonconjugate by openness, and that to y₀ is short and nonconjugate. Let z(w) be a small smooth transverse section through z₀, w in a ball in ℝ^{d−1}. Denote the lengths of the resulting branches from z(w) to x and y by φ₁(x,w) and φ₂(y,w). They need not be distances outside these patches. First variation gives unit dual differentials in the endpoint variables. On each side, for each point p in that patch,

```math
                   w\longmapsto d_p\phi_i(p,w)
```

is a local diffeomorphism to the dual unit sphere with uniform derivative and inverse bounds. Indeed the reverse log map is a smooth local diffeomorphism by nonconjugacy, radial normalization has kernel the joining ray, the section is transverse to that kernel and the Legendre map is nonsingular on unit spheres. Shrink to compact subpatches. Consequently

```math
    B_{i,w}=\partial_w\phi_i,\qquad p\longmapsto (\phi_i(p,w),B_{i,w}(p))
```

give the same bi-Lipschitz property as in [geodesic.md](../geo_eikonal/geodesic.md). In fact the spatial differential of B has rank d−1, annihilates the characteristic velocity by the differentiated eikonal identity, and dφ has value one on that velocity. Use uniform closeness to the central differential for injectivity on an entire smaller box.

Every selected joining trajectory extends to intersect the section at one nearby w=w(x,y), smoothly in x,y. The same initial momentum at z(w) gives

```math
     \partial_w(\phi_1(x,w)-\phi_2(y,w))=0,\qquad
                      \phi_1(x,w)-\phi_2(y,w)=L(x,y).
```

The Hessian in w is invertible. In fact differentiating the stationary identity in y shows that this Hessian times D_y w equals D_y B_{2,w}, of rank d−1. Take a fixed cutoff about the critical parameter, equal to one on all cross parameters and supported where it is the only stationary point. At a fixed endpoint the parameter is a bi-Lipschitz change of the joining direction. The Hessian need not be definite for the long branch. The inverse stationary expansion in geodesic.md §3 works for every fixed nondegenerate signature by the same Fourier Gaussian calculation.

## 2. The two short recursions

After the first inverse expansion and Cauchy–Schwarz in the radial frequency, each independent energy duplicates **one** of the two endpoint laws. Thus all positive counts and later direct expansions in that recursion use only short distances on that endpoint patch. For each of φ₁ and φ₂ retain the small angular cone and finitely many nested enlargements inside its parameter chart as in [unrestricted.md §2](unrestricted.md). If two nearby points p,p′ have identical B_{i,w}, they lie on the same local unit characteristic: the derivative of B annihilates it, and the coordinates (φ_i,B_{i,w}) are injective on a larger box. For sufficiently close points the characteristic can be extended throughout the short φ interval in the larger box. The stationary differences are therefore exactly ±D(p,p′) on the **short** patch, with the two orientations treated by ordering the points.

For uniform stationary and two-cap estimates, use p=p′+rθ and normalize the difference by r. At r=0 the phase is d_pφ_i(p′,w)·θ. On the dual unit sphere the linear functional has just its two nondegenerate extrema by strong convexity. The smooth angular reparametrization preserves this at critical points. Compactness, a slightly larger parameter domain and small patch diameter give the uniform nonstationary gradient and Hessian bounds on the chosen cone, allowing absent critical points if their directions are outside its enlargement. The estimate |φ_i(p,w)−φ_i(p′,w)|≤D(p,p′) follows by integrating the unit covector on the short geodesic. These are exactly the direct-expansion and gradient facts for the far and graph steps of geodesic.md. The scalar suffix linearization uses the same short branches by first variation. The parallel tests use differences of B_{i,w} for that side alone. A fixed angular cone factor remains on the transforms including after mask removal in positive energies; successive cone buffers cost only constants.

The first inverse expansion uses the smooth positive weight L^{−(d−1)/2} and the above one-branch phase, bounded away from zero in critical value. Its coefficients separate on the two small coordinate patches by the same Fourier-series calculation in geodesic.md. Orthogonality in the first angular graph calculation only compares *within-side* differences. It requires no identification of tangent coordinates between the two endpoints. The outer expansion is the only place a long stationary value occurs. Removing the weight on the compact positive length range is permitted. These observations give the identical analytic estimates (A)–(F) there, and the two-normalization variant in [critical.md](critical.md).

## 3. Geometric preparation for this branch

For the long parameters use the chosen smooth log branches at either end. In [plates.md](plates.md) the function L_{x,H} is now the normal projection of the chosen log, on the **other small endpoint patch**. Its derivative is surjective with uniform bounds by nonconjugacy. Its radial derivative along the reverse joining velocity is still −log divided by the chosen length. This is checked by varying the endpoint a short time on the same trajectory. Thus the incidence estimate (1), the two-plate estimate and the greedy selections apply without change. The limiting zero sets are smooth k-patches in the opposite small box, which is all the final compactness step needs.

For [radial.md](../geo_radial/radial.md) the derivative of the long direction map has kernel the reverse joining ray with uniform transverse singular bounds. If two directions from the same pin are within h, follow the first ray to the parameter time of the second endpoint. The error is O(h) by bounded derivatives of the flow at the chosen finite length. The two times differ by a small quantity because the endpoint patch is small and the branch length is smooth. Therefore the segment used to compare the reverse ray to the **short** joining direction between these endpoints is in a normal box. This gives the two caps of radius O(h/|p−p′|) as in radial.md. A cap still pulls back into a thin neighbourhood of a bounded arc. The remaining contact calculation uses the uniform Taylor bounds on the opposite patch only.

Finally, in the double-patch argument in main.md §2 use the local exponential image in the selected branch domain, away from the zero section. The same tangent inclusion and polar rank calculation work since the branch exponential is nonsingular on that domain. This covers the exceptional patches and completes the nonconjugate proof. □
