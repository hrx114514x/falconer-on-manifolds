# Pinned Fourier decay in dimension three for straight-geodesic metrics

This extends [high-max.md](../riem/high-max.md) and [spectrum.md](../geo_radial/spectrum.md) to local smooth strongly convex metrics on 3-manifolds that admit coordinates in which the short geodesics are straight lines as unparametrized curves. In particular this covers every constant sectional curvature Riemannian metric (central projection on a sphere or the Klein chart in hyperbolic space), in addition to Euclidean space. For Finsler metrics we require the norm at each point to be real analytic on its punctured tangent space; there is also a C⁴ neighbourhood of any ellipsoid norm for which no analyticity is needed. Smoothness in the spatial variable is enough. This includes the local result for every translation-invariant analytic strongly convex norm. The metric may be directed.

The conclusion here is positive Fourier dimension of a pinned distance set, not positive length. In the Euclidean special case the method and all exponents are the same as in high-max.md. The local input is its estimate (A) for s,t>3/2 on the prepared products; it is enough to take 1<u<2 with s+u>3 for the angular exponent. Its preparation and consequent pinned conclusion follow as in the last section there. In a projective chart tangent directions agree with the Euclidean chord directions up to fixed smooth bi-Lipschitz reparametrizations on each sphere. In particular the requisite one-dimensional great-circle nonconcentration follows just by covering it with caps, since u>1.

## 1. Frequency map and the exceptional angular set

Use the distance *from y to x*. Fix x and write F=F_x for the local tangent norm (use the reversed norm for the other orientation). Let e=(x−y)/|x−y|, r=|x−y|. First variation and straightness imply, for a displacement label z in the coordinates at x,

```math
 T_{x,z}(y)=d_xD\,z=dF(e)\,z,\qquad
 U_{x,z}(y)=-\nabla_y T_{x,z}(y)=r^{-1} d^2F(e)z,\qquad
 H_{x,z}(y)=\nabla_y^2T_{x,z}(y)=r^{-2}d^3F(e)[z,\cdot,\cdot].
```

Use Euclidean identifications of covectors in these formulas. All derivatives in y are taken at fixed x, so no derivative of F_x in the base variable occurs. Euler homogeneity yields

```math
 U\perp e,\qquad H e=-U/r.
```

In particular (U,T) determines z by a linear map with bounded left inverse, since the kernel of the first map is exactly the radial direction and dF(e)e=F(e)>0. All constants are uniform on the chosen separated compact patches. Derivatives of differences of the two phases on a fixed pin patch obey the same O_j(L) bounds as in high-max.md with L=|x−x′|+|z−z′|.

Use the following exceptional-direction test for a unit label z. With A=d²F(e)z, define the polynomial expression in the jet of F

```math
 J(x,z,e)=d^3F(e)[z,e\times A,e\times A].
```

It is not identically zero as a function of e on the sphere. At e=z the vector A is zero, but if e varies along a nonzero tangent v there, A has derivative −d²F(z)v by homogeneity, and the first nonzero term of J is quadratic, of coefficient

```math
 -d^2F(z)[z\times d^2F(z)v,z\times d^2F(z)v]<0 .
```

The strict inequality is transverse positive definiteness. For analytic F_x, at every e some angular derivative of J (including order zero) is consequently nonzero. Compactness in x,z,e gives a finite covering by fixed charts, each with a fixed derivative bounded away from zero, taking a directional derivative of pure order by polarization. Dependence on x need only be continuous in these jets. For the Euclidean norm, directly J=−(e·z)|e\times z|², whose zeros are simple or quadratic. For ellipsoid norms apply a fixed linear coordinate change, or use the nonzero transverse curvatures and the angular-map identity below. Thus for metrics C⁴-close to Euclidean, away from caps about ±z the first angular derivative is uniformly nonzero at small values of J. Inside those caps the symmetry for the Euclidean norm can instead be read as uniform definiteness of d³F(e)[z,\cdot,\cdot] on e^\perp, which persists even in the C³ topology. Hence there |J|≳|e\times z|² without requiring a fifth derivative. This establishes the claimed neighbourhood assertion after coordinate change.

Here is the quantitative consequence of finite order for an angular law with u-cap constant C_0, u>1. For small τ, directions with |J|≤τ have mass O(C_0 τ^c) for some uniform c>0, down to any resolution smaller than τ. On a chart of bounded derivatives with |∇J|≥τ^b on a portion, cover this portion by O(τ^{-2b}) squares of size c′τ^b. In each, a coordinate derivative has modulus ≳τ^b with constant sign; choose it the larger component at the reference point and c′ small, so the other derivative is bounded by a fixed multiple throughout that square. Hence the sublevel set there lies in an O(τ^{1−b})-strip about a Lipschitz graph, covered by O(τ^{2b−1}) balls of that radius. Its total cap cost over all squares is O(C_0 τ^{u(1−b)−1}), a positive power taking b>0 sufficiently small. On the complement use the same argument on a first derivative with threshold τ^b, decreasing the finite order by one. This terminates at a derivative bounded below. The near-ellipsoid polar caps use the direct quadratic bound above. This proves the consequence.

Off |J|≤τ, both |A| and the absolute value of d³F(e)[z,f,f] with f=(e×A)/|A| are bounded below by fixed powers of τ. The map
 e ↦ n=A/|A|
has Jacobian bounded below by a fixed power of τ there. Indeed its derivative along n has component −1 in the e direction by differentiating n·e=0. Its derivative along f has e component zero and f component d³F(e)[z,f,f]/|A|. By partition into O(τ^{-C}) small parameter patches of radius a sufficiently small power of τ (using the derivative lower bound and second derivative upper bounds), the map has an inverse Lipschitz inequality of cost O(τ^{-C}) on each. Thus pushing forward the restricted angular law by this map costs only τ^{-O(1)} in the u-cap bound, uniformly for each fixed x,z. Integrating in z preserves that assertion. For arbitrary bounded labels first discard |z|<τ and then test the unit label z/|z|. The small-label discard costs a power by the positive source slope in the corresponding uses of the two companion proofs. No lower bound on |T| itself is needed here.

## 2. Nonlinear estimate at a pair of nearly equal gradients

Suppose |z_i|≥τ and |J(x_i,z_i/|z_i|,e_i)|≥τ for i=1,2, and let U_i,H_i be evaluated at y. If |U₁−U₂|≤τ^C L, for sufficiently large fixed C, then H₁−H₂ has at least two singular values ≳τ^{C_1}L. The powers here and below depend only on the fixed metric and patch. Assume L>0. Write n=U₁/|U₁|. For each i, in the orthonormal frame (e_i,f_i,n_i) where n_i=U_i/|U_i| and f_i=e_i×n_i, the first row and column of H_i are (0,0,−|U_i|/r_i); the f_i,f_i entry c_i has |c_i|≥τ^{C_2} up to constants. Rotate the second frame by a rotation of size O(τ^{C−C_3}L) taking n_2 to n, and rotate the second matrix accordingly. This perturbs all entries by that error, retains its first-row formula and gives an exact common n. We can absorb these errors at the end. Use a sufficiently small product patch so e₁,e₂ make an acute angle; this persists after rotation.

If |sin angle(e₁,e₂)|≥τ^B L, the determinant of the compression of the difference to n^\perp is −c₁c₂ sin² angle(e₁,e₂), since both compressions are rank-one matrices c_i f_i⊗f_i. The claim follows from the O(L) upper bound on the difference. Otherwise the directions are O(τ^B L) apart. Put b_i=e_i/r_i. If |b₁−b₂|≥c_0L with a fixed small constant c_0, the e₁,n off-diagonal entry has size ≳τ^{C_3}L by the first-row formulas, taking B sufficiently large. The e₁,e₁ difference is O(τ^{2B}L²), since e₁ is perpendicular to n and deviates only in the f₂ direction within n^\perp. The e₁,n compression again suffices.

Finally if |b₁−b₂|<c_0L then |x₁−x₂|≲c_0L on the original patch, with the negligible rotation error included. The near equality of U's and the transverse invertibility of d²F imply that z₁−z₂ is within O(c_0 L+τ^C L) of a radial multiple of e₁ of magnitude ≳L. The compression of H₁−H₂ to e₁^\perp is, by Lipschitz dependence on x and homogeneity, this multiple times −d²F_{x₁}(e₁)/r₁² up to O(c_0L+τ^CL). Uniform transverse definiteness and a small fixed c_0 prove the assertion. Choose B first sufficiently large for the second case and then C sufficiently large to absorb both the first-case loss and all rotation errors. The two-dimensional stationary estimate (E) of high-max.md now applies with a fixed polynomial loss in τ^{-1}.

## 3. Insertion in the two tests

Use exactly the labels and spatial and frequency cells of spectrum.md §3 and high-max.md §3. The pin frequency vector in the positive-slope test is (−ρ U,T). A close match to another such vector forces its first component to be perpendicular to x′−y up to the matching error. Dividing by |U| and using U·(x−y)=0 puts x′ in the ordinary Euclidean slab about x with normal n as in spectrum.md (1). The first part of this note gives the required u-cap bound with τ^{-O(1)} loss for that slab law; the linear inverse for z supplies the further factor K^{-α}. The same argument without that extra factor applies to the history test. Here τ=K^{-ε_1} with ε_1 arbitrarily small, and the exceptional-direction mass estimate is used **before** oscillatory kernel bounds, as in high-max.md, with the subpower insertion loss chosen smaller than its positive saving. In replacing artificial centres by actual points for the slab estimate the threshold may be halved, since all centre errors are smaller powers and |z|≥τ is already imposed. For general gaps j>0 the hierarchy relation l=R^{-j}≪τ^C follows by choosing ε_1 after j. All negative powers left over in these two arguments are fixed before the final insertion loss is chosen.

This proves (B) and (C) of high-max.md, so its gap argument applies verbatim. No assertion here is made that a generic variable-curvature Riemannian chart can be straightened this way. For a translation-invariant norm all the statements apply globally after restricting to bounded separated patches and dilating. In a smooth Riemannian manifold of constant curvature the ordinary local projective models supply the required chart.

## 4. Dimension four and subunit or smooth delays

The same proof works in every dimension d≥3 when the cap exponent u>d−2 satisfies s+u>d and s>d/2, s+t>d with the hypotheses of high-max.md (A). In particular it gives the d=4 threshold s,t>2 by taking 2<u<min(s,t,3), as in the last part of that file.

Replace J by the determinant of the (d+2)-dimensional bordered matrix

```math
 \begin{pmatrix} d^3F(e)[z,\cdot,\cdot]&e&A\\ e^T&0&0\\ A^T&0&0\end{pmatrix}.
```

For A≠0 this is, up to sign, |A|² times the determinant of the compression of the first block to the subspace perpendicular to e and A. At e near the unit z that compression is uniformly definite by homogeneity as before, so J is not identically zero. Its sublevel estimate uses the same proof with O(τ^{-b(d−1)}) angular cubes and O(τ^{−(1−2b)(d−2)}) balls per cube. Choose b small using u>d−2. The Jacobian calculation uses the whole (d−2)-dimensional transverse compression in place of the scalar one. At two near-matching gradients make the small rotation of §2. The compressed symmetric matrices S_i on n^\perp have kernels spanned by e_i and smallest nonzero singular values ≥τ^{O(1)}. For D=S₁−S₂ write k=τ^{O(1)}|sin angle(e₁,e₂)|. We have |De₁|,|De₂|≥k, while e₁^T D e₂=0. Take row directions e₁ and the normalization of De₂, and column directions the normalization of De₁ and e₂. This gives a triangular minor of absolute determinant at least k². Hence the two largest singular values have product ≥k². As the original Hessian difference is symmetric, one may subsequently take the two eigenvectors of largest absolute eigenvalues to obtain a principal compression. The two remaining small-angle cases use the same proof as §2 with any transverse vector, and with the full e₁^\perp in the final case. The close-to-ellipsoid alternative also carries over: the transverse matrix is a small smooth perturbation of a scalar multiple of identity at fixed e,z, with its derivative in the coordinate e·z near zero uniformly definite after identifying the transverse planes smoothly. Its ordered eigenvalues are therefore strictly monotone there with common slope bounded away from zero and uniformly Lipschitz in the other parameters. The small determinant set lies in a union of O_d(1) thin Lipschitz graphs there. Near the poles use the |A|² factor as before.

The quantitative estimate survives a source delay f satisfying the strict subunit condition of [rough.md](../riem/rough.md), and arbitrary pin translations. In the local full-frequency test the scalar output component becomes T plus the rescaled difference of f. At fixed first source point, U determines the displacement modulo the radial line. On that line the magnitude of the increment in T exceeds the permitted variation of f by a fixed factor. In a small cone about that line the same estimate holds by norm equivalence and the local freezing of the oriented norms. This gives the required uniform inverse Lipschitz bound on displacements in the joint frequency test. One may always take the actual centre as the first source coordinate in each microscopic pair, to avoid moving a rough function. In the large-window test the pin frequency is fixed to a bin of width R^{-c}, so the extra term from f is a bounded separated phase handled by its power series. All y-derivatives of the pure-source part are zero.

For arbitrary C¹ f the same argument works on products away from the transversality failure 1+df_x v=0 at the signed unit tangent v. In dimensions 3 and 4 with u>d−2 such failures have zero prepared mass, since the intersection of the strictly convex indicatrix with a hyperplane is empty, a point or a smooth (d−2)-surface. On a fixed prepared piece the limiting angular laws charge no such surface: sum the power-small exception estimates to obtain angular exponent still >d−2 on countably many full-mass subpieces. The tangent strata, when present, may have directions inside a smaller smooth submanifold. On those pieces use the corresponding lower-dimensional rank test with the shifted scalar if transverse to its radial kernel. The unshifted or strict subunit versions require no such exclusion.

## 5. Improved exceptional exponent in dimension three

The preceding three-dimensional result holds for s>3/2 and t>max(1,3−s). Choose nonintegral u with
 max(3−s,1)<u<min(s,t,2).
The cap exponent is still above one, so the zero-set estimates in §1 and all the proofs in §§2–3 still work since s+u>3. The slope argument uses m(b)≥s b and s>3/2 on the source only, while the terminal contradiction requires just s+t>3. In preparing the laws the common angular exponent u is supplied by working down to a common ball exponent slightly larger than u and less than two. Curved plate removal at k=2 uses s,t>1; the mixed-patch and transverse cases follow as in [pinned.md §5](../geo_radial/pinned.md). The double-tangent shell estimate is O(R^{3−s−t}), again strictly decaying. The coarse-filter insertion is the one in [maximal.md §5](../riem/maximal.md).

Consequently, for every compact source of dimension a>3/2 in the specified patches, the set of pins yielding distances of Fourier dimension zero has dimension ≤max(1,3−a). For the Borel issue use compactness of the space of probability measures on a common bounded distance interval and closedness of support containment and every rational-frequency bound at a fixed power and multiplicative constant, as in the last paragraph of [high-max.md](../riem/high-max.md). Use a countable union over powers 1/n and integer constants. Take two disjoint compact source restrictions to treat possible overlap with the pin location. This includes Euclidean space, with the sharper exceptional bound 3−a throughout 3/2<a≤2. It is not an assertion of positive length at every such pin.
