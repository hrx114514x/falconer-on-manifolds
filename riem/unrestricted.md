# No size restriction on C¹ delays for Euclidean distances

This is an additional consequence of the methods in [main.md](main.md), [rough.md](rough.md) and [geodesic.md](../geo_eikonal/geodesic.md). In Euclidean space let μ,ν be two finite Frostman measures of exponents s,t>d/2 and let f,g be real C¹ functions on neighbourhoods of their respective supports. Then

```math
             (x,y)\longmapsto |x-y|+f(x)+g(y)
```

pushes the product to an absolutely continuous measure. Every positive product-measure relation gives a set of values of positive length. For compact supports of dimension >d/2 the value set supports a probability with power Fourier decay and an L^{1+δ} density for some δ>0. There is no bound on the size of the gradients. Our estimates need not be uniform as the functions vary.

## 1. The two exceptional incidence relations are null

Writing w=(x−y)/|x−y|, it suffices to discard

```math
             1+\nabla f(x)\cdot w=0\quad\text{or}\quad
             1-\nabla g(y)\cdot w=0.                                     \tag{1}
```

We prove something stronger: for **any** Borel choice of vectors V(x), the relation

```math
                   V(x)\cdot(y-x)=|y-x|                                  \tag{2}
```

has zero product mass. The proof uses s+t>d and t>1. The other orientation uses s>1 as well.

Suppose the mass is positive. Restrict the second variable to a connected analytic manifold patch N of smallest dimension k on which there is positive incidence mass. Such a dimension exists since ambient dimension qualifies. We can use countably many smaller coordinate patches; k≥t>1. Every proper analytic zero set on N carries zero incidence mass, by the countable lower-dimensional covering argument in norms.md. Restrict both measures to points with positive opposite fibre inside this product. In the second measure, every proper analytic zero set now has measure zero. Indeed if such a set had positive measure, its integral against the strictly positive fibre mass would be positive. Restricting away zero fibres does not remove any incidence mass. Thus for a positive mass of x, squaring (2) produces an identity for **all** y in N because the equality holds on a set of positive restricted second measure.

Work in the affine span of N, identified with ℝ^r, and split the first point as x=(p,w₀) in these and perpendicular coordinates. The identity just proved says that for some affine function L in this span and h=|w₀|²,

```math
                         |y-p|^2+h=L(y)^2\quad(y\in N).                   \tag{3}
```

Let V be the vector space of affine functions on N, of dimension r+1 by definition of the span. For nonconstant L satisfying (3), put W={m∈V:Lm∈V}. Choose a regular local level L=λ on N, of dimension k−1≥1, and take a small open patch of this level. It is contained in a Euclidean sphere by (3). Its affine span has dimension at least k: if it had dimension k−1, the patch would contain a relatively open subset of a positive-dimensional flat in a sphere. This is impossible. Restricting V to the patch therefore has rank at least k+1. Multiplication by L−λ sends W injectively into the kernel of this restriction, by analyticity on the connected N. Hence

```math
                                 \dim W\le r-k.
```


Regard (3) as equations on (p,h,L) in a finite-dimensional vector space. The tangent equations require

```math
                         -2(y-p)\cdot \dot p+\dot h=2L\dot L .
```

Thus the joint kernel projects injectively into W by taking the component $\dot L$, since the affine span is full. The set of solutions with L nonconstant is contained in countably many smooth patches of dimension at most r−k. Indeed at each solution take finitely many equations having the same differential rank there, then use an implicit minor and second countability. Project to (p,h). Lifting w₀ of given nonzero length adds at most d−r−1 dimensions, on countably many annuli separated from zero. Lifting at zero adds none. The resulting set of x has dimension at most d−k. If L is constant, p is unique if it exists: subtract the equations of two spheres on N and use the affine span. All such x have dimension at most d−r. Both bounds contradict s>d−k. This proves the asserted nullity and hence (1).

## 2. A local cone version of the two-shift argument

Use countably many small separated products off (1). At their endpoints use the phases

```math
              P(x,\omega)=x\cdot\omega+f(x),\qquad
              Q(y,\omega)=y\cdot\omega-g(y).
```

There is a fixed small cap U around the cross directions w, disjoint from its antipode, such that for each phase z·ω+F(z) on its own enlarged convex patch,

```math
                  |1+\omega\cdot\nabla F(z)|\ge c>0
                   \quad(\omega\in U),                                  \tag{4}
```

with constant sign. Moreover the gradients can be assumed uniformly close to the respective central gradients. Large Lipschitz constants cause fixed factors only.

For the projection bound (3) of rough.md use G on U and a fixed larger cap where (4) still holds. The transverse coordinate is B_ω(z)=π_{ω^\perp}z. The map in (1) of rough.md is uniformly bi-Lipschitz on each side: its linearization at the central gradient is invertible by (4), and the difference on a pair from that linearization costs the small gradient oscillation times the distance. This proves the Fourier kernel estimate on the cap, with all required angular derivatives; none of them require spatial derivatives of F. Use projection masks testing this actual shifted difference on the cell. For smoothing, all comparisons need only hold within U and its fixed buffer. Parallel masks use ordinary orthogonal projection. The scalar coordinate in the graph step is now the shifted phase, with the same bi-Lipschitz estimate; nonstationary arguments still use only angular and frequency derivatives.

Here are the details ensuring that only the indicated cone is needed throughout the recursion. Take nested closed caps U₀⊂int U₁⊂⋯⊂int U_J⊂U, one for each smoothing index of geodesic.md, with fixed positive gaps and all original cross directions in U₀. In a positive state at level i, on a single endpoint patch with function F, test ordered pairs (z,z′) with

```math
 w=(z-z')/|z-z'|\in U_i,\qquad d_F(z,z')=|z-z'|+F(z)-F(z')
```

and the ordinary good tests at w. The scalar d_F has constant sign and magnitude comparable to |z−z′| on all these pairs, by (4) along their segment. Insert a smooth angular factor equal to one on U_i and supported in the interior of U_{i+1}, and retain that factor together with the corresponding masks on inverse conversion. In a suffix step the stationary parameter changes by O(2^{a−p}), a quantity tending to zero by the grid choice p≥a+ceil(κN). The full product thus passes the next cone test as well as the original next mask tests. In a low-frequency step domination uses the same next-level cone. Neither argument needs positivity of d_F, only of the pushforward measure. The actual frequency integrals may have either sign, with the auxiliary unshifted |z−z′| weight.

The angular symbols after a high conversion retain the cone factor or its derivatives; all are supported in U_{i+1}. Never discard these fixed cone factors when removing reached masks in a positive angular energy. In a far step each stationary value is either d_F(z,z′) with w∈U_{i+1}, or −d_F(z′,z) with −w∈U_{i+1}. Thus either sign gives an admissible **ordered** pair after reordering, and binning compares the corresponding signed lengths consistently, since within the single-curve recursion F and its sign in (4) are the same. If displacements are very different, use a fixed ratio larger than twice (1+Lip F)/c for the nonstationary radial argument. Near, direct and high estimates are unchanged. At the first outer conversion the cone factor may be put into both transforms and retained upon duplication. Its C^j bounds are fixed constants at the chosen finite budget. The stationary expansions have exactly the unshifted spatial coefficients, as in rough.md. No full-sphere decay assumption for shifted projections is made.

This gives the prepared-pair conclusion of main.md for our shifted function. On tangent strata, after removing g by Cauchy–Schwarz in y, the adjoint kernel in §4 of rough.md has the requisite gradient lower bound by (4) on the radial line and the unshifted rank on the other directions. In detail, the linear map from a displacement h at the central x to

```math
        ((d_xD+df)h,\ \partial_x\partial_y D[h,\cdot])
```

in the submanifold coordinates has trivial kernel by (4). Continuity, the integral along the parameter segment and a sufficiently small patch give the same quantitative difference bound. Differentiating the kernel only in the integration variables y,τ is valid for C¹ f because f contributes a constant with respect to y. The rest of the proof of local absolute continuity uses exactly the countable decompositions of main.md. One positive-mass piece for compact sets gives the Fourier and integrability assertion (use the unweighted outer conversion from rough.md). □
