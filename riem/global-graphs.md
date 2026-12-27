# A cubic variation at minimizing conjugate data and global scalar configurations

We work on a complete connected smooth Riemannian or smooth strongly convex reversible Finsler manifold of dimension d≥2. There is no common-chart assumption. The rank calculation in [smooth-global.md](smooth-global.md) concerned **squared** lengths. For mixed derivatives of ordinary lengths, and hence for arbitrary endpoint shifts, one further issue is possible loss of the radial covector. Minimality excludes this loss.

## 1. A cubic identity

Use the notation X(y,p), Q(y,p), H(y,p) of [conjugate-pins.md](conjugate-pins.md). Write B=D_pX, C=D_pQ and K=ker B at a minimizing initial datum with distinct endpoints. For k∈K,

```math
                    (Ck)\cdot D_p^2 X[k,k]=0 .                         \tag{1}
```

Indeed vary the initial covector through p+tk, keeping y fixed. Write x(t),q(t),A(t) for the final point, final momentum, and energy H(y,p+tk). Put h(t)=x(t)−x(0) in a terminal coordinate chart. Here h(t)=O(t²). Repair the last part of the varied trajectory by subtracting h(t) times a smooth time cutoff supported in the terminal chart and equal to one at the final time. This keeps the starting point and restores the endpoint. The energy of the repaired path differs from A(t) by

```math
                           -q(t)\cdot h(t)+O(|h(t)|^2).
```

The first variation is the boundary term at the varied trajectory; the second derivative of the energy integrand is uniformly bounded on the short compact time segment away from zero velocity. The fixed minimizing geodesic also minimizes energy at unit time by Cauchy–Schwarz. Thus A(t)−A(0)−q(t)·h(t)≥−O(t⁴). By the action identity A′(t)=q(t)·x′(t), the left side equals

```math
           -\int_0^t q'(v)\cdot h(v)\,dv
            =-\tfrac16 t^3(Ck)\cdot D_p^2X[k,k]+O(t^4).
```

Both signs of t are allowed, proving (1).

## 2. Normalizing the momentum loses no rank

In the flat rank decomposition of [flat-conjugate.md](flat-conjugate.md) include **also** the ambient matrix B as a matrix-valued smooth function on the parameter patch, requiring its (d−c+1)-minors to be flat on the piece. The same derivative-hypersurface induction gives this property, recomputing the three restricted ranks at each restart. For every tangent variation in that parameter patch, the derivative of B sends K into im B. This follows by putting an invertible (d−c)-minor first and differentiating the complementary Schur complement, whose entries vanish to first order by the minors.

For the fixed-y tangent variations used in (2) of flat-conjugate.md, write U for the image of the initial momentum differential, of dimension m. It avoids K. In fact

```math
                          U\cap(K+\mathbb R p)=0 .                      \tag{2}
```

Suppose u=k+λp lies in U with k∈K. Along the variation giving u the initial base derivative is zero, so D_p B[u] sends K into im B, annihilated by C K by symplecticity. If k≠0 pair the result on k against Ck. The k term vanishes by (1). The p term is strictly positive before multiplying by λ:

```math
                 (Ck)\cdot (D_p B[p])k
                            =(Ck)\cdot H_{pp}(X,Q)(Ck)>0.
```

Indeed the velocity-rescaled endpoint X(y,ρp) is the time-ρ endpoint for p. Differentiating in p gives ρ B(y,ρp)=B_{\rm time}(ρ); the extra derivative term Bk vanishes. Apply the linearized Hamilton equations as in conjugate-pins.md §5. Thus λ=0. When k=0 test with any nonzero vector in K, available since c≥1, to reach the same conclusion. Finally U avoids K, proving (2).

Let L_h=√(2S_h) on smaller neighbourhoods, with S_h the corrected action of flat-conjugate.md. The ambient pin gradient along a fixed-h sheet is −p/√(2H). Its derivative along the source directions maps U, up to a positive scalar, by

```math
                        u\mapsto u-p\,H_p(u)/(2H).
```

The map has kernel ℝp and its image on U is disjoint from K by (2). It therefore has m-dimensional image there. Since K annihilates T_Y, the proof of the mixed rank estimate gives

```math
                 \operatorname{rank} (L_h)_{xy}|_{T_X\times T_Y}
                            \ge m+l-d+c .                              \tag{3}
```

The same neighbourhood uniformity holds. This needed only minimality at the central datum of each piece. The approximating nearby sheets need not be minimizing.

## 3. Shifted distances on the conjugate part

For s+t>d+1−c, the pinned absolute continuity result on conjugate pairs holds also for D(x,y)+f(x)+g(y) for **arbitrary bounded Borel** f,g on the two supports, even though the measured location of the length may be far from its initial position.

Indeed use precisely the success rules and labels of smooth-global.md for the **unshifted action**. Replace its scalar approximants on the restricted products by √(2hval_N)+f(x)+g(y). The square root is uniformly smooth on the fixed positive branch range. Successive changes and comparisons to the smooth candidate phases L_i have the same bounds as there. In each graph approximation keep f,g at the original points. At fixed frequency the factors from these functions have modulus one and the pin factor drops out. Pushing the complex weighted source measure to its graph coordinates gives total variation dominated by the ordinary projected law. In (3) the mixed minor uses the pin variables alone, so the shell estimate needs no frequency derivative of the multiplier. More explicitly use the slice proof of [rank-delays.md §1](rank-delays.md) at **fixed** frequency, integrating by parts in the pin coordinates alone with the mixed minor of rank r≥m+l−d+c. The source-slice bound is R^{m−r−s}, pin reproduction costs R^{l−t}, and integrating over the frequency interval costs R. This is the same R^{d+1−c−s−t} upper bound as before. The remainder of the sign approximation and L¹ summation proof is unchanged. Countable bounded restrictions allow finite real Borel shifts as well. This assertion is for the conjugate incidence only.

## 4. Global C¹ shifts and arbitrary fixed vertices

On nonconjugate products from [long-branches.md](long-branches.md) the two phases φ₁,φ₂ are defined on small endpoint patches. Apply [rank-delays.md](rank-delays.md) there for C¹ f,g. The exceptional rank argument is local in the **branch**: the velocity maps have radial kernels of dimension one, the transverse factor is the differential of the Legendre map, and the tangent exponential at either end is restricted to the chosen nonsingular log neighbourhood. At a fixed endpoint a single velocity restricts the opposite endpoint to a bounded smooth ray arc and hence a null set for exponent >1. The noncharacteristic cone proof uses the long phase only at the first stationary conversion, as in long-branches.md. Subsequent ordered internal lengths are short and the shifts are differences of the same C¹ function on that endpoint. Thus the full unpinned law of D+f+g is absolutely continuous for two exponents >d/2, by §3 on conjugate minimizers.

For arbitrary **fixed** vertices z, the function p↦D(p,z) can be used as a shift even at cut points. On any small compact patch away from z it admits upper supports with uniformly bounded covectors and uniform quadratic error. For each p, follow a minimizer from z to a short fixed distance before p, getting z′. Then D(z,z′)+D(z′,·) is a smooth upper support near p with equality there. By compact normal charts the last segment may have a common small length and the Hessian bounds are uniform. A Borel choice follows by compact localization and nested closed covers of possible last-segment directions, as in [nonsmooth-levels.md](nonsmooth-levels.md). Applying the two-order support inequality and Lusin and Whitney as in that proof, the distance function agrees with a C¹ function on each of countably many pieces covering any given marginal law up to null sets. A finite linear combination uses a common refinement, allowing either sign. Coincidences with fixed vertices are negligible.

Consequently for any finite simple graph on independent free vertices with ball exponents >d/2 and any additional fixed vertices, **every real linear combination of their pair distances having a nonzero edge between two free vertices has an absolutely continuous distribution**. Freeze all but the two free endpoints of such an edge and apply the result just proved, after rescaling by its coefficient. The additional shifts may include arbitrary C¹ vertex potentials. In particular the induced-matching interval argument in [scalar-graphs.md](scalar-graphs.md) applies with arbitrary fixed vertices globally. This asserts neither full-dimensional volume of the entire vector of distances nor the general pinned conjecture. □
