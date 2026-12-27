# Complete collapse of delayed distances at the planar endpoint

There is a compact set E on a Euclidean line of Hausdorff dimension one, and **one** real 1-Lipschitz function f, such that

```math
         \dim_H\{ |x-y|+f(x)+f(y):x,y\in E\}=0 .
```

The order of the variables is immaterial, the diagonal is included, and both delays have the same sign. Adding a constant makes f nonnegative. The example embeds in a short unit-speed minimizing geodesic by the same formulas. Extend f to the ambient space via the infimum of distance cones.

Start with a unit interval. At step n keep two closed end intervals of length $\ell_n=2^{-n-\sqrt n}$ in each remaining interval of level n−1. Write C_n for the union of the retained intervals, C₀=[0,1], E their intersection. Its length vanishes since |C_n|=2^{-√n}. The uniform branching probability gives any interval of length h between ℓ_n and ℓ_{n−1} mass ≤C 2^{-n}, by counting disjoint equal-sized level-n intervals (the length ratio is bounded by four). This is O_s(h^s) for every s<1. Thus dim_H E=1.

Take integers n_j increasing so that n_{j−1}/√n_j tends to zero, for example n₀=2 and n_j=n_{j−1}^4. Schedule one of the following tasks at each j≥1, each task infinitely often, subject to all intervals mentioned having levels ≤n_{j−1}.

* The diagonal task.
* A pair of disjoint basic intervals I<J, in their spatial order.

For example list the countably many tasks and repeat longer and longer finite prefixes, substituting the diagonal task if a level is still too high. Define a bounded measurable function a on the disjoint layers C_{n_{j−1}} minus C_{n_j}. For the diagonal task set a=0 on the layer. For a pair task use a=1 inside I, a=−1 inside J and zero elsewhere on that layer. Take a=0 on the remaining set. Let

```math
              f(x)=\int_0^x a(t)\,dt .
```

This is 1-Lipschitz. Earlier layers have no effect on differences between points in one level-n_{j−1} interval. All later layers together have length at most 2^{-√n_j}.

During a pair task the oscillation of f(x)−x on **each** level-n_{j−1} interval inside I is at most 2·2^{-√n_j}. Indeed the integrand a−1 vanishes off C_{n_j} within that interval. The same holds for f(y)+y inside J. Thus the delayed distances from (E∩I)×(E∩J) lie in at most 2^{2n_{j−1}} intervals of length 4·2^{-√n_j}. For each t>0 their total t-cost tends to zero along the repetitions of this particular pair task. The diagonal task gives the same conclusion for 2f(E) using only 2^{n_{j−1}} intervals. Every ordered pair x<y separates into some such I<J. Take a countable union and use symmetry. This proves the assertion. □

In particular the planar critical conclusion for the ordinary distance in [critical.md](critical.md) cannot extend to all unit delays on all sets. This construction concerns the Hausdorff dimension of the image. It does not give an upper box dimension bound, since each task uses its own subsequence of resolutions.

## Sharp distinction between Hausdorff dimension and packing dimension

On any compact E in a line or short geodesic, let Q be the full set of |x−y|+f(x)+g(y), writing intrinsic length coordinates. Put a=min E and b=max E. With f 1-Lipschitz and g arbitrary, Q contains the two coordinate images

```math
       A(x)=x+f(x)+g(a)-a,\qquad C(x)=f(x)-x+b+g(b).
```

A and −C are nondecreasing, and A−C=2x+constant. For every subset F of E, even nonclosed, one therefore has

```math
            N_r(F)\lesssim N_r(A(F))+N_r(C(F)).
```

Here N counts occupied intervals in a grid of spacing r. Indeed take points from alternate grid bins of F in increasing order. The two output grid indices for (A,−C) are nondecreasing and cannot both stay unchanged at a step of input length ≥r, since the sum of the two increments in value is at least 2r. This proves the estimate by counting changes. It also holds for the reversed choice of anchor variable if only g is 1-Lipschitz.

In particular the **lower** box dimension of Q is at least that of E. The packing dimension of Q is at least that of E too. To see this cover Q by countably many bounded pieces of upper box dimension at most t for any t>dim_P Q, using the countable-cover characterization of packing dimension. Intersect the preimages of any two of these pieces under A,C. The displayed estimate bounds the upper box dimension of each such intersection by t. They cover E. For the example above, the delayed distance set thus has Hausdorff dimension zero, packing dimension one and lower box dimension one, all simultaneously. The argument applies to bounded g, and for unbounded g use the bounded two anchored images.

The packing conclusion also helps on a **general planar** compact set X of dimension s∈(1/2,1] for two 1-Lipschitz functions. The full delayed distance set has packing dimension at least 2s−1, even when its Hausdorff dimension is zero. Indeed take a Frostman law of any exponent t∈(1/2,s). Either it charges a geodesic, and restriction there gives packing dimension ≥t, or [critical-delays.md](critical-delays.md) gives Hausdorff dimension ≥2t−1. Work on small patches of dimension approaching s. Let t tend to s.

## Where nondifferentiability is necessary

On the line no continuity assumption is needed for the following obstruction. At a nonisolated point x of E consider limit points of

```math
                \frac{f(z)-f(x)}{z-x},\qquad z\in E,\ z\to x,\ z\ne x .
```

If either −1 or 1 is absent, then one of A,C satisfies a lower Lipschitz inequality |A(z)−A(x)|≥c|z−x| or its C counterpart for all z∈E sufficiently close to x. Split into countably many sets by the choice of coordinate, rational lower constant and rational neighbourhood radius, and then by intervals smaller than that radius. On each such set the chosen coordinate has a Lipschitz inverse on its image. The subset of E where at least one of the two slopes is absent therefore has dimension at most dim_H Q. If f=g, the diagonal 2f(E) shows that slope 0 must also be present outside an exceptional set of dimension at most dim_H Q. This gives three compulsory secant slopes on almost all of the example, in the sense of an exceptional set of dimension zero.

In particular if the restriction of even one delay is differentiable along E except on a set of strictly smaller Hausdorff dimension, then dim_H Q≥dim_H E on a line. For a planar compact X of dimension s∈(1/2,1] and two C¹ delays of **arbitrary** size, take the same Frostman dichotomy. If the law charges a geodesic use this differentiability argument; otherwise use [rank-delays.md](rank-delays.md). Thus the full set always has dimension ≥2s−1 in that class. The statement concerns the self-product and need not hold on arbitrary relations inside a geodesic square.

More generally at dimension one in a planar chart consider a scalar graph expression with fixed distinct prescribed vertices, arbitrary additional C¹ functions of the individual free vertices, and at least one nonzero edge ij joining free vertices from X. The full scalar set has Hausdorff dimension one. In the non-geodesic case freeze all free vertices but i,j and apply rank-delays.md off coincidences. In the geodesic case work on an ordered segment with positive Frostman mass, placing i between two separated positive pieces reserved as alternatives for j. Choose the other vertices at distinct points away from these pieces. As j switches sides, the length derivative at i varies by exactly 2|c_{ij}| in absolute difference, all other summands in that derivative being unchanged. At a support point of the middle piece choose the side giving a nonzero derivative. Freeze j there. On a neighbourhood of i the scalar is bi-Lipschitz in its length coordinate and the piece has positive mass. Let the Frostman exponent increase to one. All choices can avoid the finitely many prescribed points.
