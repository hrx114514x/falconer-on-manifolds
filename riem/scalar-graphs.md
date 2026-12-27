# Every scalar projection of a distance configuration

Here is a consequence of the common-parameter method which does not require positive pinned length. Work either in Euclidean space or in one sufficiently small chart of a smooth reversible strongly convex Finsler manifold, including Riemannian charts, with distance D. Let G be a finite simple graph with at least one edge. At vertex i take an independent random point X_i of law μ_i with ball exponent s_i>d/2. Supports may be assumed compact. Write

```math
                    Z=(D(X_i,X_j))_{ij\in E(G)} .
```

For **every** nonzero real vector c, the distribution of c·Z is absolutely continuous. In fact the map from the unit coefficient sphere to the densities is continuous in L¹. In particular the compact configuration set has projections of uniformly positive length in every line direction. The number of vertices, cycles and degrees are unrestricted. This is a claim about all one-dimensional projections, not full-dimensional volume in edge space.

For any compact E of dimension above d/2 we can take all the vertices at distinct points of E. Restrict a Frostman law of exponent above d/2 to separated compact pieces, one for each vertex, all inside the chart. The resulting positive lower bound for projected length can depend on E and G.

## 1. A local shifted-distance test

At an ordered pair x,y in separated small patches let v_x be the unit velocity at x pointing to y and v_y the converse. Write p_x and p_y for their norming covectors, so d_xD=−p_x, d_yD=−p_y. For C¹ functions f,g, at every pair satisfying

```math
                 1-df_x(v_x)\ne0,\qquad 1-dg_y(v_y)\ne0,                 \tag{1}
```

there is a small product neighbourhood to which the cone proof of [unrestricted.md §2](unrestricted.md) applies, for all shifts sufficiently close in C¹. We give the variable-coefficient details because only the Euclidean version of the incidence statement in that note was proved.

Use the parameter w of [geodesic.md](../geo_eikonal/geodesic.md) pointing from y to x. Then dφ(x,w)=−p_x and dφ(y,w)=p_y. On the two sides the phases are φ+f and φ−g, respectively. The differential of B_w has rank d−1 and its kernel is the unit characteristic direction. Thus (1) is precisely nonsingularity of the spatial maps (φ+f,B_w) and (φ−g,B_w). Shrink the patches and choose a cap on which the derivatives stay sufficiently close to the two central invertible matrices, so both maps are uniformly bi-Lipschitz by integration on coordinate segments. This is stable under small C¹ perturbations of f,g. In particular, on internal pairs whose positive stationary parameter is in that cap, the B coordinates agree and the shifted scalar difference is comparable in modulus to D. Its sign is fixed by continuity of the derivative along the characteristic. The opposite stationary sign is treated by transposing the two points. Keep the finite nested cone cutoffs of unrestricted.md on both transforms, including on duplicated single-side energies.

The projection test now uses the full scalar φ+f or φ−g in the anchor cell, as in [rough.md §§2–3](rough.md). The angular and frequency gradient bound follows from the bi-Lipschitz property, and the spatial shifts disappear in all positive angular derivatives. The suffix approximation replaces only the unshifted D to second order, carrying f or g without change. The last unknown centre in the graph count is confined by the same bi-Lipschitz property. On far displacements with a supported stationary point the shifted scalar is bounded below in modulus by a fixed multiple of the original distance. To see that the smaller phase need not be expanded in the noncomparable case, use the fixed upper Lipschitz bound of its shift and take the comparison ratio sufficiently large. The other parts of the stationary argument, the positive comparisons, and the payment are unchanged. In the exceptional tangent case the additional row in the mixed derivative test in [main.md §2](main.md) remains independent by (1); the proof using no derivatives on the second shift in [rough.md §4](rough.md) applies. All of this uses the same geometry and first-order bounds for nearby coefficients.

The conclusion on such a neighbourhood is absolute continuity. Moreover for fixed data the resulting densities depend continuously in L¹ on the two shifts under C¹ convergence there. Indeed the prepared restrictions in main.md may be chosen independently of the shifts, by the location of the supports alone. On each fixed such product restriction the unweighted shifted measures have uniform positive Besov order and bounds for all sufficiently close shifts, by using the unshifted smooth weight in the stationary argument and cancelling it by smooth separated coefficients at the outer step. In the classical mixed-rank regions the same holds by the squared Fourier shell bound. Their pushforwards converge weakly by uniform convergence of the shifts, and each fixed smooth frequency truncation then converges in L¹ by bounded support and the Schwartz tail. The uniform dyadic L¹ tail gives L¹ convergence of the densities. Pass to the full patch by discarding arbitrarily little mass in these decompositions. More explicitly, at any fixed error tolerance first take a finite disjoint union of products covering the required mass in the open transverse or mixed-rank neighbourhoods, using a fine grid; on the diffuse product use one fixed limiting coarse relation of mass close enough to full. The discarded mass bounds the variation error even before absolute continuity is established. Countable disjoint spatial pieces likewise follow by an arbitrarily small tail. This also explains why a rate of convergence of the shifts need not be assumed.

## 2. Avoiding characteristic directions with random neighbours

Fix c and any edge ij with c_ij≠0. Condition on all vertices other than i,j. Divide by c_ij and subtract the constant term. The scalar becomes

```math
 D(x,y)+f(x)+g(y),\quad
 f(x)=\sum_{k\ne i,j:\,ik\in E(G)}(c_{ik}/c_{ij})D(x,X_k)
```

and similarly for g at j. The functions are smooth off finitely many frozen points; coincidences have probability zero.

We prove (1) almost surely. If every other coefficient at i vanishes, this is immediate at i. Otherwise condition on X_i=x and all the other positions except X_j and one neighbour X_k with c_ik≠0. The putative equality is an incidence

```math
                           (a+bP)\cdot V=1,\qquad b\ne0,                 \tag{2}
```

where V is the unit initial velocity from x to X_j, and P the norming covector for the unit initial velocity from x to X_k. They are independent conditional on the fixed data. Each of their laws gives a cap of radius h mass O(h^{s_i'-1}) with i′ the corresponding neighbour. Indeed a cap pulls back to an O(h)-tube about a bounded geodesic, covered by O(1/h) balls. The Legendre map on each unit sphere is smooth bi-Lipschitz. In Euclidean space no patch restriction is needed.

Here is an elementary incidence lemma. Let two laws lie on strictly positively curved unit hypersurfaces in dual vector spaces of dimension d, with cap exponents α,β>0 such that α+β>d−2. They give zero product mass to (2). Otherwise restrict the P-law to an affine plane L of least dimension l on which the incidence has positive product mass. The intersection of its unit surface with L has dimension at most l−1, so α≤l−1 (a point cannot have positive mass). For a fixed V, positive P-mass in this incidence on L forces (2) to hold on all of L, for almost every such V. To justify the quantifier, first weight the P-law on L by the mass of its V-section. By minimality, this weighted law charges no proper affine subspace of L. Restrict the P-law to the set where the weight is positive; this loses no incidence mass. The restriction also charges no proper affine subspace, so every V with positive remaining section has the asserted identity. Such V annihilates the direction space of L. The intersection of its own unit sphere with that linear subspace has dimension at most d−l−1 (or is empty). Therefore β≤d−l−1, impossible. The dimension assertions follow by strict convexity and the regular level theorem, including a singleton at tangency.

Apply the lemma with α=s_k−1 and β=s_j−1, whose sum exceeds d−2. This proves the assertion at i. For j repeat with its own fresh conditioning. The events may be dependent; the union is still null. Fubini shows that for almost every frozen configuration (1) holds for almost all x,y. The local shifted-distance test now proves the absolute-continuity assertion. The same reasoning allows deterministic C¹ potentials at vertices with another nonzero free edge available in the application of (2), but they are not needed for the theorem.

## 3. Uniformity over all projections

For c_n→c on the unit coefficient sphere use the same pair ij with c_ij≠0 throughout a tail. For almost every fixed tuple of the remaining vertices, the noncharacteristic locus for c covers almost all x,y. On each compact product inside a small neighbourhood of that locus the normalized shifts for c_n converge in C¹ to those for c. Use a finite grid of disjoint products subordinate to the cover up to arbitrarily little mass, and the L¹ continuity in §1. Restoring translations and nonzero dilations tending to fixed values preserves L¹ convergence. Thus the conditional scalar laws converge in variation for almost every frozen tuple. Integrate by dominated convergence (variation distance at most two), or bound it using a countable dense family of unit continuous tests on a fixed compact interval. This proves the continuity assertion for the original laws.

Compactness of the coefficient sphere gives a compact family of densities in L¹, hence uniform absolute continuity of their integrals. Since each has mass one, no one of their supports can have arbitrarily small length. This proves the uniform projection claim. □

**Fixed vertices.** In Euclidean space [unrestricted.md](unrestricted.md) also gives the absolute continuity claim with any fixed number of prescribed vertices, provided at least one nonzero coefficient joins two free vertices. Indeed after freezing all other positions the two shifts are C¹ away from the fixed coincidences and the Euclidean exceptional incidence lemma there needs no randomness in the shifts. For general smooth reversible charts the closed unit theorem [unit-metric.md](unit-metric.md) in particular gives the perimeter with a prescribed vertex: for arbitrary fixed z and independent x,y of exponents >d/2 the law of D(z,x)+D(x,y)+D(y,z) is absolutely continuous. Both other terms are 1-Lipschitz by the triangle inequality. The same holds for signed sums of consecutive edge lengths of a polygon when two adjacent vertices are free and the adjacent external coefficients have magnitude no greater than the coefficient joining the two free vertices.

## An interval from two separated edges

Suppose the graph of **nonzero** coefficients contains an induced matching of size two, so that on four selected free vertices there are exactly the two selected nonzero edges. In Euclidean space allow all other vertices to be fixed arbitrarily at distinct points. Place the four free vertices in disjoint compact pieces of E of dimension above d/2 away from the fixed points. The scalar takes values containing an **open interval**, since the two contributions now vary independently and each has an absolutely continuous law by unrestricted.md. Indeed their compact image sets A,B have positive length. The convolution 1_A*1_B is continuous by translation continuity in L² and has strictly positive integral. Wherever it is positive, the sum belongs to A+B. Constant translations do not change the conclusion.

The same interval conclusion holds locally in the smooth reversible metrics for a graph of free vertices. Choose separated positive pieces for all of them. For almost every assignment of the other vertices, each of the two scalar laws on the selected edges is absolutely continuous by the conditional conclusion of §§1–2. No cross edge remains between these two contributions. For an equal-weight cycle with at least six vertices one can more simply choose two nonadjacent edges separated on each side by at least one fixed vertex, with no need to select generic positions for the other vertices. At each free end there is just one extra length to a fixed point, so unit-metric.md applies. Thus every such E realizes an interval of perimeters of labelled cycles with distinct vertices, even with the other cycle vertices fixed at any prescribed distinct locations in the chart. The cycles need not be embedded without crossings.
