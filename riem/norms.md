# Norms with flat directions

The local metric theorem has consequences even for norms that are not strongly convex. Here are versions using essentially no additional harmonic analysis. Let E be compact in real d-space, d≥2, and let a be its Hausdorff dimension.

* For every norm analytic off the origin, and for every ℓ^p norm with 1<p<∞ (p need not be an integer), D(E)={F(x−y):x,y∈E} has positive length when a>d/2, and Hausdorff dimension at least min(1,max(0,2a−d+1)) in general.
* In the above-threshold assertion the distance set supports a probability with a Besov and power Fourier bound as in main.md. In the plane it suffices that one open cone of directions be smooth with nonzero curvature, even if the unit ball has flat sides elsewhere. In this planar case, when a>1 there are also pins with positive Fourier dimension, by planar-max.md.

Here we do not claim that d/2 is the optimal exponent for each individual norm. In particular the lattice lower obstruction for ℓ^d discussed by BIY §1.8 gives a different exponent.

## Extension of one good patch

Let F be even, homogeneous of degree one and smooth near a unit vector v and its opposite, with D²(F²/2)(v) positive definite. Let Q be that quadratic form. The ellipsoid norm F₀(w)=√Q(w,w) has the same two-jet as F at v by homogeneity. Cut off F−F₀ in spherical caps of aperture h about ±v, with an even smooth cutoff equal to one on the half caps. The C² norm on the sphere of the resulting term tends to zero: the j-th derivative of the difference is o(h^{2−j}) there for j≤2. Thus F₀ plus this term is a smooth strongly convex norm for small h, agreeing with F on the desired smaller cone. Indeed the Hessian of half its square is positive definite off zero, giving convexity by lines and homogeneity, and the unit sublevel set is centrally symmetric. For two sufficiently small separated supports all of whose cross directions are in this cone, apply the product conclusions of main.md and critical.md with this new norm. Only the original cross distances are used in the conclusion. By scaling there is no common-ball restriction for a translation-invariant norm. This argument applies to the restriction to any linear subspace of dimension ≥2.

For a planar s-Frostman law with s>1, some pair of distinct support points has direction in any prescribed open cone about ±v. Otherwise projection onto v^\perp is bi-Lipschitz on the support, impossible. The required small patches have positive masses. For the planar assertion about Fourier dimension choose both patches using the same s-Frostman law; the projected frequencies in planar-max.md concern the original distances on the cross product.

## Arbitrary real p

Choose an s-Frostman probability with (d−1)/2<s≤d/2 for a dimension bound, or s>d/2 for positive length. If it charges a coordinate hyperplane at any offset, restrict to it with positive mass, then omit this constant coordinate. Repeat until no coordinate marginal has atoms. The remaining dimension n is at least s. Now two independent samples differ in every remaining coordinate almost surely, so we may choose two small patches as above: off those coordinate walls the ℓ^p norm is smooth and the Hessian of its p-th power is positive definite. This gives strictly positive transverse curvature and the required squared-norm Hessian. Use dimension n≤d in the conclusions. In dimension one restrict to small ordered intervals, where distance is a difference and each fixed-end map on the other interval is an isometry. In this case s≤1 and the desired Hausdorff exponent does not exceed s. Finally take s up to a as needed. The same proof allows any linear change of coordinates and a norm expressed as an ℓ^p sum of finitely many linear functionals separating points: remove functionals becoming constant on a positive restriction, take coordinates on their common level plane, and use the positive definite Hessian on the resulting direction space.

## Analytic norms

Let E carry a Frostman probability as above. Take a connected real analytic manifold patch M of smallest dimension n which it charges, restricting to a relatively compact coordinate domain. Such a patch exists since the ambient space qualifies. Restrict the law to that patch and normalize. It does not charge any analytic submanifold of smaller dimension. In particular it charges no proper analytic zero set there. Indeed zeros of a non-identically-zero analytic function are covered by countably many lower-dimensional analytic patches by using the first nonvanishing jet and the implicit function theorem.

For n≥2, distinct pairs of points in a connected coordinate ball form a connected manifold. In analytic coordinates write G(u,v)=F(ψ(u)−ψ(v)), where ψ parametrizes M. There is an off-diagonal point where the n by (n+1) matrix

```math
                      [\,\partial_uG\ \ \partial_u\partial_v G\,]
```

has full row rank. To see this, freeze u₀ and consider the norm L(z)=F(Dψ(u₀)z) on the tangent space. This is an analytic norm off zero. It is strictly convex: an affine segment on its unit sphere would give a whole affine line by analytic continuation, which is impossible. Its Gauss map onto the Euclidean unit sphere is surjective by supporting hyperplanes. Sard's theorem therefore gives a point z with transverse Hessian of rank n−1. The gradient on the radial vector is nonzero. On small fixed patches about (z,0), the rescaled functions

```math
 r^{-1}G(u_0+rU,u_0+rV)
```

converge smoothly to L(U−V) as r↓0 by homogeneity and the smooth difference quotient of ψ. Full rank follows for small r.

Some analytic minor thus does not vanish identically. Its zero set is null for the restricted product law: fix a second variable where the first-variable function is not identically zero, remove that first-variable zero set, then apply the same property on each remaining second-variable slice. Hence we can choose separated patches of positive mass around a pair with this rank. If n=d we may choose the ambient patch first and use an invertible squared-norm Hessian at a support difference (its determinant is analytic and not identically zero by the same Gauss-map argument). Apply the good-cone extension. If n≤d−1, the rank estimate of main.md §3 applies directly to G, with shell bound O(R^{n+1−2s}). Above threshold this gives the full regularity conclusion. Below it gives finite t-energy for every 0<t<min(1,2s−d+1), since 2s−n≥2s−d+1. The case n=1 is as for the ordered intervals, using local bi-Lipschitzness of the distance from one endpoint along a small curve at separated nearby points (the derivative along the limiting tangent is nonzero). □
