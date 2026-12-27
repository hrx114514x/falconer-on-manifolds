# All scalar projections of graph lengths at the critical dimension

Let d≥2 and X be a compact subset of a sufficiently small chart for a smooth strongly convex reversible Finsler metric, including Riemannian metrics. Write a=dim_H X. Let G be **any** finite simple graph on n vertices. For every nonzero family of real coefficients on its edges the manuscript gives the following estimate.

```math
  \dim_H \Big\{\sum_{ij\in E(G)} c_{ij}D(x_i,x_j):
     x_1,\ldots,x_n\in X\text{ distinct}\Big\}
       \ge \min(1,\max(0,2a-d+1)).
```

In particular every line projection has dimension one when a=d/2. Above this threshold [scalar-graphs.md](scalar-graphs.md) gives the stronger assertion of uniformly positive length for unit coefficients. For d≥3 and (d−1)/2<s≤d/2 the lower bound 2s−d+1 holds even for the image of **every** positive product-mass Borel relation for independent s-Frostman vertex laws. This last assertion is false without qualifications in dimension two, where one order of collinear vertices can give constant perimeter differences.

## Angular alternative

Take k=ceil(d/2). For every ordered pair of vertex laws, split the product into countably many Borel parts modulo null sets. Off the double-tangency case of [main.md](main.md), the proof of [critical.md](critical.md) gives, on each part, cap bounds of exponent u for the two directional fibres, for any one fixed

```math
               \max(k-1,(d-1)/2)<u<s .
```

Indeed in the diffuse part take plate deletion with arbitrarily small total mass loss, then the contact bootstrap to an intermediate exponent between u and s, and sum its power-small errors from sufficiently large scales. In the transverse part use the integrated estimate (1) of main.md. A countable sequence with uncovered masses tending to zero suffices. Denote these parts by A.

On the other parts, denoted by B, for almost every x the directions toward the opposite vertex lie in the tangent k-space H_x of the **fixed patch component of the law at x**. For this assertion first partition each of the vertex laws into disjoint restrictions to k-patches and a remainder, once for all incident edges. Then the tangent equality in main.md §2 gives the statement modulo null sets. In particular two different edges of type B incident to the same x have the same H_x. Every unrestricted directional fibre, and therefore also every part of type B, has cap bound of exponent s−1 by the geodesic tube covering argument. For d≥3 this exponent exceeds k−2 and is positive. All these statements hold for norming covectors as well as velocities by the bi-Lipschitz Legendre map.

## Noncharacteristic test at the lower exponents

Choose an edge ij with nonzero c_{ij}. Freeze all other vertices so the scalar, after rescaling and translating, is

```math
                    D(x,y)+f(x)+g(y).
```

Here x,y are at i,j and the shifts are linear combinations of distances to frozen points. We claim the two inequalities in [scalar-graphs.md (1)](scalar-graphs.md) hold almost everywhere for the whole tuple when d≥3.

At x, if there is no other incident nonzero coefficient the inequality is automatic. Otherwise keep one such neighbour l random, and condition on x and all vertices except j,l. A violating pair satisfies

```math
                 (a_0+bP)\cdot V=1,\qquad b\ne0 ,
```

where V is the tangent velocity toward j and P the norming covector toward l. Decompose the two laws by the alternatives above at this same x. Conditional independence is retained on each pair of sections.

For clarity the incidence lemma of scalar-graphs.md gives an **integer** obstruction. If the P,V laws have positive cap exponents α,β and there is positive incidence mass, some integer h satisfies

```math
             \alpha\le h-1,\qquad \beta\le d-h-1 .
```

Indeed restrict P to a least-dimensional affine plane with positive incidence and then to the positive section-mass locus. Its dimension h forces the V section to annihilate the entire h-dimensional direction space almost surely there. Intersections with the two strictly convex unit surfaces have dimensions at most h−1 and d−h−1, respectively, with tangential singletons excluded by the cap exponents.

Since both exponents exceed k−2, this implies h≥k and d−h≥k. This already excludes odd d. For d=2k equality is required throughout in the last two integer inequalities. A single part of type A has exponent >k−1 and rules this out. If both are of type B then V lies in H_x. The restriction of P to H_x is the norming covector **of the restricted norm** for its own direction in H_x. Those restrictions thus lie on the strongly convex dual unit sphere of H_x and retain their cap exponent s−1, by bi-Lipschitz parametrization on that sphere. Now apply the integer obstruction in dimension k, forcing h≥k and k−h≥k simultaneously. This is impossible. The same reasoning at y proves the other inequality. This uses the common tangent at x and would fail for two arbitrarily assigned independent angular measures in the borderline even dimensions.

For almost every frozen tuple the noncharacteristic test therefore holds almost everywhere in x,y. A positive-mass relation has a positive section for some such tuple. On sufficiently small products covering this section apply the cone argument of scalar-graphs.md §1 with the normalizations and the positive frequency block comparison of critical.md. Explicitly, for t<2s−d+1 choose u>(d−1+t)/2. In a fixed cone the spatial pair (φ+f,B) or (φ−g,B) has a uniform lower Lipschitz bound and the stationary internal shifted lengths are comparable in modulus to the old lengths with constant sign. Hence the scalar projection estimate at frequency B costs B^{d−2u} as in [critical-delays.md](critical-delays.md), now without any closed-unit pruning. The suffix exponent is θ=2u−d+1. The fixed cone restrictions may have successively enlarged buffers for the finite depth of the recursion, identically one at the outer pair directions. They add only bounded constants, and at root level the approximants remain decreasing in the upper cutoff at fixed N. One obtains a fixed positive restriction with finite t-energy. In a double-tangent product the extra radial derivative of D+f is nonzero by the same test, so the mixed shell bound is B^{k+1−2s} as in critical.md. More explicitly one may apply Cauchy–Schwarz to remove g, square the integral in x against the actual source law and integrate in the volume of y and in normalized frequency. The gradient of the phase difference controls the source separation by the mixed rank at the central pair and C¹ continuity. The resulting kernel costs B^{-s} after integration against the source pair. Reproduction against the pin law costs B^{k−s} and the frequency length costs B. This proves the claimed bound for relations.

## Planar sets and collinear orders

For d=2 use a common s-Frostman law on X, 1/2<s≤1. If it charges no local geodesic then B has mass zero on all edges. Both laws in the incidence argument have positive cap exponents u. The same proof gives the relation assertion in this case.

If the law charges one geodesic, restrict to a short segment there. For any linear order of the labelled vertices the scalar becomes a linear form in their length coordinates. Its coefficient on the gap after a prefix U of the order is

```math
                   \sum_{i\in U,j\notin U}c_{ij},
```

with missing edges of weight zero. Some cut has nonzero coefficient, since the sum of the two singleton cuts minus the two-element cut is twice the corresponding edge coefficient. Choose the order with this U first. The positional linear form then has at least one nonzero coefficient. Choose disjoint ordered compact subpieces of positive measure for the vertices, which is possible by nonatomicity. Freeze every coordinate except one with nonzero coefficient. The scalar image has dimension ≥s≥2s−1. This proves the set version for every planar X. Finally let s approach a from below for the asserted bound. □
