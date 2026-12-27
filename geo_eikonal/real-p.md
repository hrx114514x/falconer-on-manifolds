# Pinned Fourier dimension for ℓ^p distances, including nonintegral p

For every real 1<p<∞, d=2,3,4 and every compact E⊂ℝ^d of Hausdorff dimension >d/2, some pin in E sees a set of ℓ^p distances of positive Fourier dimension. No assumption is made about intersections with coordinate hyperplanes. The point in d=3,4 is to justify the finite-type test of [projective-3.md](projective-3.md) separately on each open orthant: the norm may fail smoothness or strict transverse Hessian bounds on the walls, and an analytic continuation from one orthant to all directions is not available.

## Nondegeneracy on each open orthant

Reduce to the positive orthant by changing signs of coordinates. Write F(e)=(∑e_i^p)^{1/p}, fix nonzero z and normalize e by F(e)=1. The homogeneous normalization does not affect any of the kernel or rank tests. Put T=∑ e_i^{p−1}z_i. At e not parallel to z let A=d²F(e)z≠0. The test in §4 of projective-3.md asks for nonsingularity of the form d³F(e)[z,·,·] on A^⊥∩e^⊥ at some e. On A^⊥ the form annihilates e by homogeneity, so we may use the other complementary subspace A^⊥∩ker dF(e). Take f in it and put u_i=e_i^{(p−2)/2}f_i. Then

```math
 \sum_i e_i^{p/2}u_i=0,\qquad
 \sum_i z_i e_i^{(p-2)/2}u_i=0,\qquad
 \frac{d^3F(e)[z,f,f]}{p-1}
     =\sum_i\left((p-2)z_i/e_i-(p-1)T\right)u_i^2.                 \tag{1}
```

Differentiate the Hessian at fixed f to see this: the term containing the square of ∑ e_i^{p−1}f_i has zero derivative at the given point.

If p=2 choose T nonzero, avoiding parallelism. If z has exactly one nonzero coordinate i, then u_i=0 and the form is a nonzero multiple of the Euclidean norm squared on the remaining subspace. Otherwise reorder coordinates with z₁,z₂≠0. Choose positive e₁,e₂ on the corresponding two-coordinate unit curve with z₁/e₁≠z₂/e₂ and T≠0, avoiding at most two ratios. Set e_j=ε for j>2 and rescale e₁,e₂ by a common factor tending to one to retain normalization. The two equations in (1) solve uniquely for u₁,u₂ by a matrix with bounded inverse. Their coefficients on each remaining coordinate j with z_j≠0 are O(ε^{(p−2)/2}); on each remaining coordinate j with z_j=0 they are O(ε^{p/2}). These statements also hold when the former exponent is negative.

Substitute these two variables in the quadratic form and replace each u_j with z_j≠0, j>2, by ε^{1/2} times a new variable, leaving the zero-z variables unchanged. Since p>1 all coefficients of the substituted u₁,u₂ now tend to zero. The limiting matrix is diagonal with entries (p−2)z_j at the first kind of position and −(p−1)lim T at the other. It is invertible. Thus the bordered determinant of projective-3.md is nonzero somewhere on the orthant for every fixed nonzero z. The determinant itself is analytic even at A=0 on this orthant, by its bordered formula. On any compact angular subpatch and all |z|=1 the finite-order and sublevel proof there applies by compactness.

## Application

Start with an s-Frostman probability on E at d/2<s<dim_H E. Whenever any coordinate has an atom, restrict to its level hyperplane of positive mass and drop that coordinate. Continue until all remaining coordinate marginals are nonatomic; this leaves a space of dimension n≥s with n≤d. Two independent points then differ in every remaining coordinate almost surely. Choose two compact positive-mass pieces all of whose cross differences lie inside a fixed open orthant on a small compact angular patch. The ℓ^p norm is analytic and strongly convex there, since its Hessian on ker dF is positive definite. For n=3,4 use projective-3.md, which needs the displayed finite-order test only on slightly enlarged cross patches, together with the Euclidean straight-line angular preparation. Every use of the mixed phase, including near pairs of source labels, evaluates it on these cross patches; it is never evaluated on a short internal displacement. Equivalently one can extend the norm from the chosen smaller cone to a smooth strongly convex norm as in [norms.md](../riem/norms.md); the sublevel argument is then applied on the original analytic patch. For n=2 the same local extension and [planar-max.md](planar-max.md) suffice. A value n≤1 is impossible when s>d/2 and d≥2. The resulting nonzero pinned restriction and all its distances belong to the original configuration. □

## Exceptional pin sets in the same dimensions

In dimension two the bad pins for a source of dimension a>1 have dimension at most 2−a; in dimension three the bound is max(1,3−a), and in dimension four it is 2. In fact take a source Frostman restriction with exponent s just below a, retaining every fixed coordinate obtained during the preceding reduction. If no coordinate has been dropped, every given pin differs from μ-almost all source points in every coordinate. Hence the off-wall product pieces cover the entire product up to a null set for any test pin law, and the two-measure argument from the indicated theorem applies on each piece. Use the Borel test for existence of a power-decaying probability on the whole distance set as in high-max.md.

In dimension three or four at most one coordinate can have been dropped since s>d/2. Test a pin probability of exponent t above the claimed threshold, with s sufficiently close to a. For the pins agreeing with the fixed coordinate, apply the lower-dimensional argument after dropping that coordinate, since distance and the Frostman bounds are unchanged (in d=3 one has t>1; in d=4 one has t>2). For the remaining pins all coordinates differ almost surely from a random source member, including the fixed one. Apply the full-dimensional two-measure theorem using those cross patches: it needs ball and angular preparation, never a lower ambient density of the source. In particular the transverse-patch argument works when the source lies in a coordinate hyperplane and the test pin does not. The union over countably many such products covers all these pairs up to null sets. Frostman extraction gives the asserted bounds.
