# Positive Fourier dimension of pinned distances in every Euclidean dimension

The argument combines the estimates linked in Sections II–IV. The [frequency refinement](extra-frequency.md) sharpens the last even-dimensional bound.

**Theorem proposed here.** Let d≥2, S=d/2, E⊂ℝ^d compact, dim_H E=s₀>S. Put Δ_y(E)={|x−y|:x∈E}. Then

```math
 \dim_H\{y\in\mathbb R^d:\dim_F\Delta_y(E)=0\}\le S .
```

Thus there is a pin in E, and indeed outside an exceptional set of Hausdorff dimension at most S every pin works. The Fourier dimension conclusion means that a nonzero finite positive measure supported on the pinned set has Fourier transform O((1+|r|)^{-c}) for some c>0. It is not a claim of positive length at the pin.

Here are stronger bounds for the exceptional dimension:
* In d=2 the bound is 2−s₀.
* In odd d≥3 it is max(floor S,d−s₀).
* In d=4 it is max(1,4−s₀).
* In even d≥6 it is max(S−1,d−s₀) if δ=s₀−S satisfies δ²+(3+(S−1)/2)δ>1.

## I. From a shell estimate to the theorem

Work on separated bounded patches of a source probability μ of ball exponent s and a pin probability ν of exponent t. We can take exponents slightly below the desired dimensions; require s>S and t strictly above the bound with s in place of s₀. We will obtain a nonzero restriction of the pinned distance measure with power Fourier decay for ν-almost every pin. The two-dimensional case is given by [the planar proof](../geo_eikonal/planar-max.md), which uses the regularization and complementary tests in [maximal.md](maximal.md). Assume d≥3.

Choose a noninteger u<min(s,t,d−1) such that u>d−s. In the basic case s,t>S take u just above S. For the better bounds in odd dimensions take floor S<u<floor S+1 with u>d−s; in the additional even cases when t≤S take S−1<u<S with u>d−s. Set k₀=ceil u. Use the following prepared shell estimate:

```math
 \left|\iint e^{iR\rho(y)|x-y|} f(x)b(y)\,d\mu(x)d\nu(y)\right|
    \le(\mu\times\nu)(G^c)+O(R^{-\gamma}) .                              \tag{1}
```

Here R=2^N, 1≤ρ≤2 is any measurable selector, |f|,|b|≤1, G is a measurable relation. The hypotheses are that both ball bounds and the following cap bound have losses at most R^ε for a sufficiently small fixed ε>0, down to scale R^{-1}. At each fixed x the restricted distribution of unit directions to y in its G-section has cap exponent u. Both ε and γ are positive and can be fixed before the loss and exceptional mass exponents in the preparation are chosen. The proof of (1) is in II–IV below.

To use (1), decompose μ,ν into countably many smooth k₀-patch restrictions and diffuse measures as in [main.md](main.md). Both measures have exponents greater than k₀−1. For two diffuse pieces [plates.md](plates.md) gives decreasing coarse filters Γ_N with limit Γ of mass arbitrarily near one and power-small errors. The grid exponent ω can be chosen so dω<ε/8. Apply [the direction bootstrap](../geo_radial/radial.md) to a common ball exponent strictly between u and min(s,t,k₀); the only integer crossed is k₀−1. This gives G_N⊆Γ_N with power-small loss and angular bound with exponent loss ε/4 or smaller. For the k₀ used in d≥3 the common exponent may be taken >1. On products with a transverse end the full relation with power-small further deletions works by the calculation of main.md §2, using an intermediate exponent strictly between u and min(s,t). On double tangencies the classical estimate applies, since s+t>d≥k₀+1. In detail the source-to-(pin,frequency) mixed rank is k₀. The kernel after squaring and integrating in the smooth pin volume and normalized frequency is O_L((1+R|x−x′|)^{-L}) by nonstationary phase. Thus its average is O(R^{-s}); reproducing at pin frequencies O(R) costs R^{k₀−t}, then restoring the frequency measure costs R. See [pinned.md §5](../geo_radial/pinned.md). The resulting bound O(R^{k₀+1-s-t}) controls also the mean cube of the Fourier supremum on a slightly smaller shell since the transforms have uniformly bounded first derivative.

For a coarse filter write it as disjoint rectangles by partitioning one endpoint and grouping the section of the other. There are at most O(R^{dω}) rectangles; omit those of mass <R^{-ε/3}. Apply (1) to the normalized laws on the others and G_N, restoring their masses afterwards. All losses fit the permitted bound. The sum of the missing masses in (1) is the mass of Γ_N minus G_N on those rectangles, not the mass of the complement of Γ_N. It is power-small. Pass to Γ using the power approximation. By taking the supremum over pin weights and frequencies, using measurable choices among rational frequencies, we obtain for some γ′>0

```math
 \int\sup_{R\le |r|\le2R}
 \left|\int 1_\Gamma(x,y)e^{ir|x-y|}d\mu(x)\right|d\nu(y)\lesssim R^{-\gamma'}.
```

This implies power decay for almost every pin by Markov and Borel–Cantelli. Take a countable sequence of relations with limiting masses approaching one. For almost all pins at least one section has positive mass. Countable patch decompositions suffice. No claim of power decay for the unrestricted pinned measure is needed here.

For compact E the set of good pins is Borel: on a closed bounded pin box use probabilities on a common compact interval. Support in Δ_y(E) is a closed condition on the pair of pin and probability by Hausdorff continuity. The bounds C(1+|r|)^{-1/n} on all rational r also give a closed condition. Project the compact set and take a countable union over C,n and boxes. Hence if the exceptional dimension exceeded a specified bound, take s<s₀ close enough and a t-Frostman law on a compact subset of exceptional pins strictly above that bound. Cover the off-diagonal by countably many separated product patches, taking a positive source restriction on the other side. The preceding conclusion is a contradiction.

## II. What a failure of (1) would imply

The argument is by compactness in the exponents, not by fixing the loss ε ahead of all possible profiles. If no allowed ε,γ work, take both tending to zero and the offending R tending to infinity. The excess over the complement term is at least R^{-o(1)}. Use [macro.md §§2–4](../geo_radial/macro.md) to select pins lying within a fixed power-small neighbourhood of an affine k-plane P of minimum possible dimension along a subsequence, while retaining subpower excess. The pin labels include ρ. A smaller affine plane at any fixed power width has power-small pin mass. This is the only anti-concentration assumption in this argument apart from the cap bound.

Precisely, the source-position map Ψ exposes the components along P and, when k−1<u, the distance from P as an extra coordinate. In this latter case the source may be kept at distance R^{-o(1)} or greater, by the cap estimate and removal using signed excess. The number r of unexposed coordinates satisfies

```math
       0\le r\le d-\lfloor u\rfloor-2,\qquad r\le (d-2)/2,\qquad s>r+1 .
```

Indeed k≥t>u, so k≥floor u+1, and in the equality case its exposed dimension is increased by one. When k≥floor u+2 no increase is needed. This verifies the same construction also when t is below S in the asserted additional ranges. An equality r=(d−2)/2 is allowed by the two stationary estimates below. For d=3 one may instead use [high-max.md](high-max.md) directly since u>1 gives the required great-circle condition.

Classify points separately by the dyadic masses of (x,Ψ(x)) at pairs of depths and of (y,ρ) at common depths. Choose a class pair with subpower excess. Let m(v), J(v,w), H(c) be the limiting inverse log masses (in base R) of x, the exposed pair, and the joint pin, respectively. Thus m(v)≥sv, H(c)≥tc, and m(0)=H(0)=0. Call c active if at a=1−c every h∈(0,c] gives J(a,a+h)>m(a). On an interval free of active points, in the reflected source interval, at almost every depth one has m′≤r. On finitely many disjoint intervals covering all but arbitrarily little length each parent has subpower many exposed descendants. This follows by the Vitali argument of macro.md. Put

```math
                         E(c)=H(c)+m(1)-m(1-c)-dc .
```

The local collision estimate [spectrum.md §§1–3](../geo_radial/spectrum.md), used with the first-label tests of macro.md §4, gives E(c)≤E(j) at an active point for max(c/2,2c−1)<j<c. This is [macro.md §5](../geo_radial/macro.md), which uses the angular bound only for s+u>d and the two small-displacement exclusions. Thus E′≤0 almost everywhere on the closure of the active points. Adjoin 0 to that closure; it contains 1, by m(v)≥sv and s>r.

Consider a remaining gap (j,c). If E(c)>E(j), take a slightly larger positive j inside the gap and an active c at or slightly to the right of its right endpoint, retaining the strict margin. Write a=1−c, g=c−j, λ=R^{-a}, l=R^{-j}, K=R^g. All three depths a,j,g are positive. After an arbitrarily small decrease of s still satisfying the strict hypotheses we have

```math
 m(v)\ge s(a+g)-r(a+g-v)\quad(a\le v\le a+g),\qquad
 g\le\frac{d-s}{s-r}a .                                                \tag{2}
```

The strict excess now has the form

```math
                       H(c)-H(j)+m(a+g)-m(a)>dg.                         \tag{3}
```

The possible displacement of the right endpoint of the gap costs an arbitrarily small extra exponent in covering bounds, taken after the strict margin in (3).

## III. A volume bound on this gap

The ingredients are the exact conical and reflected phase calculations of [joint-history.md](../geo_radial/joint-history.md), with the parameter and mass interfaces in [macro.md §5](../geo_radial/macro.md). The weight of a displacement ball of radius 1/K inside a source cell of width λ is bounded by

```math
                              W=R^{m(a)-m(a+g)}
```

up to arbitrarily small exponent losses. A second source sample in this cell is written x−λz. After Cauchy–Schwarz in the pin, the phase is the **actual** difference

```math
             R\rho(|x-y|-|x-\lambda z-y|).
```

Smooth the joint pin cell of width l in all d+1 coordinates at relative scale K^{-1} for a squared volume estimate. Passing back to the conditional pin law costs at most K^{d+1}R^{H(j)-H(c)} times arbitrarily small losses. This is convolution with a smooth reproducing kernel since the normalized phase has frequency O(K).

The necessary averaged squared volume bound is K^{-1}W up to arbitrarily small exponent losses. For the two source anchors x,x′, distantly or nearly reflected displacements must be distinguished. In particular one cannot count the displacement variables as independent given their midpoints. The exact factorization in joint-history.md (6), the surviving narrow curves (11) and the remaining stationary gains (12) together bound the second displacement integral by W/(1+KlD) up to the allowed losses at D≈|x−x′|. This uses r≤(d−2)/2, including equality. The random inclined slicing of §6 there costs D^{-r}. A remaining necessary incidence condition has width K^{-1}+lD and is independent of that second displacement. The first-label cutoffs are made before integrating in the smooth pin volume and justified by small conditional-acceptance tests. In particular a missing part of G is charged once, with coefficient one. See macro.md §§4–5 and joint-history.md §6 for the order of integration.

The estimates of IV supply the needed weighted incidence bound. This gives K^{-1}W, as stated. After the reproduction cost the exponent of R is precisely

```math
                    dg-H(c)+H(j)+m(a)-m(a+g)<0,
```

which contradicts subpower excess. Thus E cannot increase over any gap. Integrating on the closed set and summing over the complementary gaps gives E(1)≤E(0)=0, contradicting s+t>d.

## IV. Why all dimensions fit the incidence estimate

The frequency-band variable in the incidence majorant is M=R^v≤K, and D=R^{-w}. Ignore bounded rounding factors. When MλD²≲1, use the linear slab estimate [spectrum.md (8)](../geo_radial/spectrum.md) with s+u>d. It gives D^{s−1}, summable against D^{-r}. For the other bands we have a≤v≤g and 2w≤v−a. There are two complementary estimates.

* [The angular and radial calculation](../geo_radial/angular-fio.md), (3) and (9), gives the squared cost

```math
       R^{(d-u)v-m(v)+\max(a,v-a)+o(1)}D^{d-2-u+s}
```

up to the arbitrarily small losses. It works whenever v≤(1+s−r)a because m(v)≥sv+(s−r)a and s+u>d, s−r>1. The annular D exponent after square root is strictly greater than r, since u≤s and either r<S−1 or u<s. The calculation of [pseudo.md](pseudo.md) is an independent way to bound these incidences in dimensions five and six when both exponents exceed S.

* At v>(1+s−r)a use [vertical.md](../geo_radial/vertical.md) and the two-variable sampling estimate [butterfly.md](../geo_radial/butterfly.md). The mixed derivative in the displacement z and the true second anchor x′ is invertible in the r retained normal variables by vertical.md (5). The whole x′ scale from w to v participates. It is essential not to restrict the oscillatory gain to the part after a. With the profile bounds in (2) this gives a band bound R^{v−G} up to arbitrarily small exponent losses, where

```math
  2G=m(w)+m(a+v-w)-m(a)+m(v)-r(v-w)-(d-r)(a-w)_+ .
```

The projected descendant bounds hold up to the final depths here, both no greater than a+g. In particular all the losses from the finitely many short intervals of parameter selection can be chosen smaller than the fixed margin. The input directions are restricted on the first label only, and the second anchor is restricted to the appropriate annulus and fixed cone, as required in that proof.

For clarity, letting z₀=s−r>1, substitution in this last expression gives

```math
  2(G-v-rw)\ge
       (r+2z_0-2)v-2(d-s)a + (s+d-3r)w \qquad (w\le a).
```

The coefficient of w is positive. At w≥a the slope in w becomes s−2r. On that segment the minimum is at w=a or w=(v−a)/2. At the latter endpoint the lower bound is

```math
 (r+2z_0-2)v-2(d-s)a+(d-r)a+(s-2r)(v-a)/2.
```

For z₀≥3/2 both ranges have positive margins as shown in vertical.md §4 using the weaker value S in place of s (the range r=1, z₀=3/2 needs the strict gap or is already covered by the first estimate). Equivalently, for all cases it suffices that

```math
        (r+2z_0-2)(1+z_0)>2(d-s).
```

Indeed at w≤a this is immediate; at w>a the last endpoint expression is increasing in v when s−2r<0, and this range requires v≥3a. At v=3a the endpoint is w=a, so the preceding comparison or substitution applies for 1<z₀≤2; if z₀≥2 use vertical.md §4 or the positive w=a bound when s−2r≥0. In the additional even-dimensional case the only new value is r=S−1. The sufficient test then reduces exactly to

```math
                  (s-S)^2+(3+(S-1)/2)(s-S)>1.
```

If s is larger it may be decreased while preserving s+u>d and this strict test. In d=4 and r=1 no high range is needed since g/a≤(4−s)/(s−1)<2. When r=0 the gap slope vanishes and g<a, and the linear slab estimate suffices. This verifies the claimed uses of the estimates, including the odd-dimensional asymmetric extension, for which r≤S−3/2 is unchanged.

The two families of bands therefore give the weighted estimate of joint-history.md §6 without the preliminary dimension limit in angular-fio.md (1). All conclusions concern positive Fourier dimension. The separate unpinned positive-length result in main.md does not use this more elaborate argument.
