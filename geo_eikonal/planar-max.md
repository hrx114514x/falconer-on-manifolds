# Maximal Fourier decay for planar pinned distances at the sharp dimension threshold

This strengthens the estimate in [maximal.md](../riem/maximal.md), using its §§1–4 as input. Work on separated compact patches in a common sufficiently small 2-dimensional smooth Riemannian or strongly convex Finsler chart (including the directed variants). The source μ and pin law ν have Frostman exponents s>1 and t>1. Then there is γ>0 such that

```math
 \int \sup_{R\le r\le 2R}\left|\int e^{irD(x,y)}a(x)\,d\mu(x)\right|d\nu(y)
 \lesssim R^{-\gamma}\qquad (|a|\le1).
```

The weight a is fixed inside the pin integral. Consequently for almost every pin the original unweighted pinned measure has power Fourier decay. By the same argument as in maximal.md, the shell estimate is uniform in the separated geometry and Frostman data. Every compact planar source E of dimension >1 has a pinned distance set of positive Fourier dimension at every pin outside a set of dimension ≤1 in the same chart. For the latter statement take a compact source subset of dimension >1 in a patch disjoint from the pins, and apply Frostman's lemma to any Borel exceptional subset of dimension >1. One may use two disjoint such source subsets and the union of the Borel exceptional sets where the Fourier decay of a fixed source measure fails. In Euclidean space separated bounded patches can be rescaled at will. This is a statement about Fourier dimension, not yet positive length.

## 1. The improved profile test

Use the contradiction setup of maximal.md §1 with u=1 for the two angular laws. As there, the integral has only *separate* bounded weights and the success relation G is used to bound discards. Write ρ∈[1,2] for the frequency selector h(y), η for the law of (y,ρ), and c for a normalized depth. After class selection the profiles are m(a) for x, M(j,c) for the pin together with its frequency at respective depths j,c. Set

```math
 A(c)=m'(1-c),\qquad H(c)=M(c,c).
```

Here 0≤A≤2 a.e., H is Lipschitz, H(0)=0, H(1)≥t, and crucially

```math
                    \int_b^1 A(c)\,dc=m(1-b)\ge s(1-b) \qquad(0\le b\le 1).       \tag{1}
```

The full lower envelope follows from the original Frostman bound, not from linearity of the profile. The mass and count estimates of maximal.md, after class selection, have loss R^{o(1)}. By (3)–(4) there, a sequence with no power cancellation must satisfy

```math
                 A(c)+H'(c)\le 2\qquad\text{a.e. where } A(c)>0.             \tag{2}
```

Indeed the second alternative rules out b≥1 wherever A>0 since B(p)=min(p,1) in dimension two. Then the first alternative gives (2). Here b is the derivative used in (3) there, unrelated to the endpoint in (1).

The new test is that, at every interior c at which m is differentiable at 1−c with A(c)>0,

```math
 H(c)\le M(j,c)+c-j \qquad \big(\max(0,2c-1)\le j\le c\big).                 \tag{3}
```

One can expose the angle of the pin as seen at an x-cell centre at much finer resolution than the spatial cell of the pin, because it is the *difference of angles* at two nearby pins which enters the Taylor remainder. We prove (3) below.

Let S be the closure of the c's in (3) in [0,1], including 0. The bound extends to S by continuity, and 1 belongs to S by (1). At almost every c in S, H′(c)≤2: apply (3) at c with j=c−h and use M(c−h,c)≤M(c−h,c−h)+h. Thus (2) holds almost everywhere on S including where A=0. On a complementary gap (a,b), A=0 a.e.; hence by (1)

```math
                  s(1-a)\le 2(1-b),
```

so 2b−1≤a. Apply (3) at b with j=a, obtaining H(b)≤M(a,b)+b−a≤H(a)+2(b−a). This gives the integrated version of (2) on each gap. Summing the countably many gaps and integrating on S gives s+t≤m(1)+H(1)≤2, the contradiction. The same proof works at s=1, t>1 *if* both angular preparations are available at exponent one.

## 2. Proof of the new test

Suppose (3) fails. By continuity fix j_0 strictly between max(0,2c−1) and c so it still fails. Minimize M(z,c)−z for j_0≤z≤c, and let j be a minimizer. Thus

```math
 j>\max(0,2c-1),\quad j<c,\qquad M(z,c)-M(j,c)\ge z-j\quad(j\le z\le c).          \tag{4}
```

Write a=1−c, α=A(c)>0, p=min(α,1)>0. Fix h>0 so small that 2h<c, h<c−j, h<a, h<j, and m(a+w)−m(a)=αw+O(\epsilon h) for 0≤w≤h. Here ε>0 is arbitrarily small relative to p. Put K=R^h. All R^{o(1)} errors are K^{o(1)}, and all subsequent fixed power discards may use K^{−ε}.

Use x-cells Q of depth a and joint (y,ρ)-cells P at depths (j,c), with the usual convention of rounding normalized depths multiplied by log₂R. Discard light parents below R^{-m(a)}K^{-ε} and R^{-M(j,c)}K^{-ε}, respectively, for total mass O(K^{-ε+o(1)}). Their normalized class conditionals are μ_Q and η_P. The rescaled x law on Q has ball exponent α down to K^{-1} with loss K^{O(ε)}. The y-marginal in P has ball exponent one from R^{-j} to R^{-c} with loss K^{O(ε)}, by (4) and the joint cell upper bounds with the same ρ-bin fixed. No conditional regularity of the selector itself is required.

Let x_Q denote the centre, and use a smooth angular coordinate θ_z(y) for the direction from z to y, choosing sufficiently small patches throughout. The orientation is chosen so that d_xD(z,y) is a smooth function p_z(θ_z(y)) on the signed dual unit circle. Angular coordinates are uniformly bi-Lipschitz on the patch. Consider the fine cap mass

```math
 \eta_P\{(y',\rho'): |\theta_{x_Q}(y')-\theta_{x_Q}(y)|\le C R^{-c}\}.          \tag{5}
```

For x∈Q,

```math
 |(\theta_{x_Q}(y')-\theta_{x_Q}(y))-(\theta_x(y')-\theta_x(y))|
 \lesssim R^{-a-j}=o(R^{-c}).
```

This uses the mixed derivative of the angle on separated patches and precisely j>2c−1. For fixed y,y′, the resulting condition at the actual x places the *reverse* direction from y to x in at most two caps of radii O(R^{-c}/|y−y′|). This is the local two-ray comparison in the radial argument, valid in the directed case with its two orientations. Average over all x with (x,y)∈G using the full normalized class, not an individual x-cell. By the opposite cap bound and the conditional one-ball estimate for η_P, summing dyadic annuli of |y−y′| gives

```math
 \int_{(x,y)\in G} (5)\,d\mu(x) \lesssim R^{-(c-j)}K^{O(\epsilon)+o(1)}
```

for each relevant (y,ρ), where Q varies with x. The comparison law η_P is independent of x. Thus in each Q×P one may restrict the pin side to points satisfying the bound (5)≤R^{−(c−j)}K^{C′ε}, losing at most K^{-ε+o(1)} globally on G if C′ is sufficiently large. Conditions at the cell centre make this an ordinary pin-side cutoff in each rectangle.

In each Q×P partition the pin factor by the angular coordinate θ_{x_Q} into bins of width R^{−(c−h)}. Only O(R^{c−h−j}) bins meet P. Remove bins with η_P mass less than R^{−(c−h−j)}K^{-ε}; their total relative mass is O(K^{-ε}). In the conditional law of each remaining bin, after the indicated pin-side cutoff, the angular displacement scaled by R^{c−h} has mass O(K^{-1+O(ε)}) on intervals of width C/K by (5), enlarging the fixed constant at its definition. Normalize by the full bin mass before the cutoff, so the law after cutting is a subprobability.

For a bin centre θ_0, projection of X=R^a(x−x_Q) onto the scalar p'_{x_Q}(θ_0)·X has an O(K^{-p+O(ε)}) bound on intervals of length C/K after another cutoff on the x side, at cost O(K^{-ε+o(1)}) on G in total. Indeed the kernel line is the ray tangent by Legendre duality. On the bin and Q it differs from the actual tangent at (x,y) by O(R^{-a}+R^{−c+h})=o(K^{-1}). Average the conditional mass of the corresponding tube through x, under μ_Q, over the full opposite pin law restricted to G. The α-ball bound and the angular one-cap bound give K^{-min(α,1)+O(ε)+o(1)} by annular summation, as in maximal.md §3. Markov's inequality now gives the stated cutoff; its test uses the fixed bin centre. In particular we have not taken any joint restriction by G within the oscillatory integral.

It remains to see the phase after these cuts. Fix a reference (y_0,ρ_0) for P and remove functions of just one side, subtracting the phase at x_Q and the x increments for that reference. Taylor expansion gives

```math
 R^{c} X\cdot\{\rho\,p_{x_Q}(\theta_{x_Q}(y))-\rho_0 p_{x_Q}(\theta_{x_Q}(y_0))\}
   + O(R^{1-2a-j}).
```

The Hessian **difference** is O(R^{-j}+R^{-c}), so this error is power-small by (4). Let T=R^{c-h}(θ_{x_Q}(y)−θ_0). Expanding the circle at θ_0 and removing the x-only linear term leaves

```math
 K \rho_0\, T\, p'_{x_Q}(\theta_0)\cdot X
   + R^c(\rho-\rho_0)p_{x_Q}(\theta_0)\cdot X
   + O(R^{-c+2h}+R^{1-2a-j}).
```

The second term has bounded coefficient and is separated in its variables; its exponential has an absolutely summable expansion in bounded separate factors by the exponential series. The first term is a one-dimensional bilinear form at frequency K. Use the final elementary bilinear estimate of maximal.md §4 with exponents p and 1 and the indicated small losses. Each conditional integral is O(K^{-p/2+O(ε)}) plus the power-small Taylor error. Sum using the full parent and conditional bin probabilities. All discarded portions have total product mass at most the mass outside G plus O(K^{-ε+o(1)}), since each step removes only that much on G. This contradicts the subpower excess and proves (3).

All comparisons are at fixed finitely many parameters chosen after the limiting profiles were extracted. No level-by-level replacement of x-dependent profiles inside the product integral is necessary. The fineness of the y frequency bin is exactly R^{-c}; using a coarser bin without its phase would lose this proof.

## 3. Stronger asymmetric theorem, sharp-range upper bound for exceptional pins

In fact it suffices that **s>1, t>0, s+t>2**. In particular outside an exceptional set of Hausdorff dimension ≤2−s the pinned images of any fixed s-Frostman measure on a separated compact source patch have power Fourier decay. For a compact planar E of Hausdorff dimension a>1, the set of pins whose distance set from E has Fourier dimension zero has Hausdorff dimension ≤2−a. The exponent in Fourier decay may depend on how far t lies above the exceptional threshold. The proof also covers directed smooth strongly convex metrics with the two orientations in [oriented.md](../riem/oriented.md).

The two directional hypotheses have different roles. For the direction of x as viewed at y we require cap exponent **one**, with arbitrary small fixed power loss after deleting a power-small set of pairs. For the direction of y as viewed at x we need only **some positive exponent v** with that property. Indeed in (5) the x averaging at the actual pin y uses the first condition. The x-variable projection uses the second, giving p=min(α,v)>0 rather than min(α,1), still sufficient. Likewise in the derivation of (2) of this note, the local tests in maximal.md use min(b,1) on the pin and min(α,v) on the source. The second cancellation test forces b<1 wherever α>0, then the first gives (2). The gap argument and contradiction are unchanged.

Here is a proof of the two different angular estimates including the deletion rate. We use a curved version of Orponen's radial-projection mechanism, in the common parameter of [geodesic.md §1](geodesic.md). For the weaker orientation the measured mass of a tube of width r around a bounded geodesic is O(r^{s−1}) under μ, by a covering with O(1/r) balls. The two-ray comparison, or the cap estimate for B from §1 of that proof, gives

```math
 \int \nu\{y':|\theta_x(y')-\theta_x(y)|\le r\}\,d\mu(x)d\nu(y)
 \lesssim_{v'} r^{v'}
```

for any 0<v′<min(s−1,t), by summing over dyadic distances |y−y′|. Delete pairs whose own r-cap has mass more than R^ε r^v at any dyadic r from R^{-1} to one, taking 0<v<v′. The loss is O(R^{-ε}). Recentring gives the desired cap bound for the remaining subprobability.

For the stronger orientation let ω be the angular parameter of the joining ray. Put B_ω(z)=∂_ωφ(z,ω) in a smooth unit frame of the circle, and let β_ω,γ_ω be the images of μ,ν respectively by this real-valued map. Choose numbers

```math
 \max(0,(1-t)/2)<q_1<q_2<\min(1/2,(s-1)/2).
```

Then

```math
 \int\|\beta_\omega\|_{H^{q_2}(\mathbb R)}^2\,d\omega+
 \int\|\gamma_\omega\|_{H^{-q_1}(\mathbb R)}^2\,d\omega <\infty.             \tag{6}
```

For the first term the gradient in (τ,ω) of τ(B_ω(z)−B_ω(z′)) for 1/2≤|τ|≤2 has magnitude ≳|z−z′|. This follows from the uniform nondegeneracy of both stationary points of Φ/D in §1 of geodesic.md: where ∂_ωΦ is small relative to |z−z′| its angular derivative is large. Higher derivatives are O_j(|z−z′|). The directed case uses normalization by Euclidean displacement and both stationary branches as in oriented.md. Smooth radial localization to |ξ|≍L and integration by parts in (ξ/L,ω) therefore give the unweighted squared integral O(L^{1-s}) by the ball estimate. Similarly obtain O(L^{1-t}) for γ. Summing the weighted annuli proves (6).

Let ψ≥0 be smooth compactly supported and ≥1 on a fixed sufficiently long interval about zero. Set β_{ω,r}=β_ω*ψ_r with ψ_r(v)=r^{-1}ψ(v/r). These smooth functions have uniformly bounded L¹ norms per ω and the averaged positive Sobolev bound of (6). In particular for some p>2,

```math
 \iint |\beta_{\omega,r}(v)|^p\,dv\,d\omega\lesssim1
```

uniformly in r. To check this use H^{q_2}↪L^P for 2<P<2/(1−2q_2), interpolate with L¹, and take p=3−2/P so that the P-norm occurs to power two. For A≥1 let g_ω=(β_{ω,r}−A)_+. The averaged squared L² norm of g_ω is O(A^{2-p}); its averaged squared H^{q_2} norm is bounded by (6), since positive-part truncation is a contraction in the fractional Sobolev difference seminorm. Interpolating these two bounds yields an O(A^{-c}) bound for the averaged squared H^{q_1} norm for some c>0. Consequently

```math
 \iint \beta_{\omega,r}(v) 1_{\{\beta_{\omega,r}>2A\}}(v)
              \,d\gamma_\omega(v)\,d\omega
 \le 2\iint g_\omega\,d\gamma_\omega\,d\omega
 \lesssim A^{-c/2}.                                                       \tag{7}
```

Use Sobolev duality and Cauchy–Schwarz in ω; for fixed r the continuous Lipschitz truncation can be smoothed first.

If the r-cap about the parameter w of (x,y) contains μ-mass >2Ar at y, then every ω within r of w satisfies β_{ω,r}(B_ω(y))>2A: for each such hit x′ we have B_{w'}(x′)=B_{w'}(y) for a parameter w′ within r of w, so |B_ω(x′)−B_ω(y)|≤C r. Choose the initial ψ accordingly. Integrate the indicator of this bad pair over |ω−w|≤r, dividing by 2r for small r. For each y,ω the contributing x's lie in |B_ω(x)−B_ω(y)|≤C r, hence have μ-mass at most r β_{ω,r}(B_ω(y)). By (7) the product mass of bad pairs is O(A^{-c/2}). Take A=R^{ε/2} and take the union over O(log R) dyadic radii. The cap recentering gives exponent one with loss R^ε and power-small deletion. This proves the stronger orientation and the assertion.

The condition on the angular fibres need hold only almost everywhere; delete entire null fibres if necessary. For arbitrary Borel subsets of pins, failure of a power bound for a fixed compactly supported measure is Borel by continuity and countable rational-frequency tests. Frostman extraction at every t>2−s proves the stated exceptional bound. For the set conclusion take s increasing to a and use the two disjoint compact source restrictions as at the start.

## 4. A rough source phase and arbitrary translations at the pins

The same conclusions hold with D(x,y)+f(x)+g(y) where g is any fixed Borel function on the pins and on the sources, for some fixed 0<δ<1,
 |f(x)−f(x′)|≤(1−δ) min{D(x,x′),D(x′,x)}.
The constants of the maximal shell estimate are uniform in f,g; the exceptional set may depend on f. Ignore g, which causes a modulus-one pin weight. Only two modifications are needed, because the angular laws used for the proof concern the original direction.

In the local tests of [maximal.md](../riem/maximal.md), write X for the rescaled source displacement and F(X)=R^a(f(x)−f_0), with f_0 the value at a fixed source point in the relevant cell. Its size is bounded. The first-order interaction gains the term KT F(X) from the selector increment T. The two components on the source side of the resulting bilinear form can be taken to be a fixed scalar projection transverse to the source tangent and
 d_xD(x_0,y_0)·X + F(X).
Together they are uniformly bi-Lipschitz on the rescaled support. Indeed near the tangent line the modulus of the unperturbed scalar difference is ≥(1−δ/4) times the smaller of the two frozen oriented norms of the difference, by Legendre duality on that ray and continuity on directions. The rescaled local distances are approximated by those norms to uniformly small relative error. Hence the perturbation cannot cancel this lower bound; outside that cone use the transverse projection. This preserves all source mass bounds in the two-dimensional test. In the one-dimensional test the central T term is a source multiplier and the residual phase after fixing the selector bin is bounded, with separated exponential series. One can use the same statement for an arbitrary fixed Lipschitz f when only the one-dimensional test is needed.

In §2 above the frequency bins already have width R^{-c}, so the variation of R(ρ−ρ_0)(f(x)−f_0) in the rescaled variables is bounded with an absolutely summable separated power series. The angular test and both Taylor errors are unchanged. Neither argument differentiates f or g. Consequently the planar maximal theorem and its asymmetric exceptional set estimate persist. They apply also to the unpinned and one-root graph argument in [graph-fourier.md](graph-fourier.md) when all shifts are Lipschitz and the source condition holds for each root edge (other endpoint shifts on free-free edges are absorbed as separate weights).

## 5. Critical-dimensional source, supercritical pins

One can include the endpoint **dim_H E=1** for the set conclusion, still with exceptional pins of dimension at most one. First let the source have ball exponent exactly one and pins t>1. Apply the asymmetric cap preparation of §3 with roles exchanged: at x the pin directions have exponent one with an arbitrarily small power loss after power-small deletion, by (6)–(7) of that section with source exponent t and opposite exponent one. To obtain the reverse direction estimate, compare two source points x,x′ seen from a pin y. A hit in an r-cap forces the reverse direction at x into caps of radius O(r/|x−x′|). Integrate on the previously good (x,y)'s and over an unrestricted independent x′. Annuli give O(R^ε r(1+log(1/r))) for the mean cap mass, by the source one-ball bound. Markov, summation and recentering give the second one-cap bound with any slightly larger power loss. All of §§1–2 apply: at a gap (a,b) the weak inequality 1−a≤2(1−b) still suffices.

If the compact source has dimension one but carries no measure of that exact exponent, the shell estimate is stable for s just below one when t>1 is fixed. Here is the quantifier argument. The profile contradiction proves the abstract shell bound uniformly for source and pin ball and good angular exponents (1,t,1,1), allowing losses R^ε down to scale R^{-1} for some fixed ε>0. For a fixed probability with source exponent s<1 sufficiently close to one the first ball condition holds at cost O(R^{1−s}). The pin-to-source angular estimate of the preceding paragraph uses t+s>2 and so still has an arbitrary positive power margin. The reverse cap calculation gives O(R^{ε/8} r^s(1+log(1/r))), hence can reach the permitted one-cap loss by choosing 1−s<ε/8 and Markov at an intermediate power. All fixed constants are absorbed for sufficiently large R. The simple replacement of r^s by R^{1−s}r is made only after the prior quantitative angular estimate; no uniform bound on the Frostman constant as s↑1 is needed. Frostman extraction for this s gives the result, taking t down to one. This includes strict subunit source delays. For unshifted Euclidean distance, for example, a compact one-dimensional source has a distance set of positive Fourier dimension seen from every pin outside a set of Hausdorff dimension at most one. It does not assert that a pin at the exact critical dimension can be found in that same source.

## 6. A subcritical range

Using the additional finite-scale [line-space estimate](../geo_radial/line-energy.md), the same conclusion holds for a source with
 1/√2<s<1,    t>3−2s².
Here one needs no sharp projection conjecture. Take u<s as close to s as necessary. Obtain pin directions with exponent one and the reverse exponent u by §5, since s+t>2. In the two local tests the transverse source exponent is min(A,1) and the transverse pin exponent at least min(b,u). Consequently at A>1−u the second test forces b≤u, so A+H′≤2. Where 0<A≤1−u use the history test below instead.

The history test is now H(c)≤M(j,c)+(2−u)(c−j) wherever A>0 and j≥max(0,2c−1). To see it, on a strict violation minimize M(z,c)−pz with p slightly above 2−u as in (4). In (5) use the line-space estimate at scale R^{−(c−j)} on the pin conditional law of dimension p, with opposite angular exponent u. Since p+u>2, its mean over the pin law and the full opposite x law on G is O(R^{−(c−j)}K^{O(ε)+o(1)}). The centre transfer still holds and the remainder of the one-dimensional argument is unchanged. A mean in both variables suffices for the Markov discard. On the closure of the active set this gives H′≤3−u a.e., so A+H′≤4−2u on this closure.

On a gap (a,b) with length L, use j=max(a,2b−1) and the trivial bound H′≤3 on [a,j]. By (1), j−a≤2(1−s)L: indeed if j>a then 2L≤(2−s)(1−a) and j−a=2L−(1−a)≤2(1−s)L/(2−s). Thus H(b)−H(a)≤[3−u+2u(1−s)]L. Taking u↑s, the maximum of 4−2s and 3−s+2s(1−s) is the latter since (2s−1)(1−s)>0. Integration would give s+t≤3+s−2s², a contradiction. This proves the maximal and exceptional-set conclusions, with exceptional dimension ≤3−2a² for a compact source of dimension 1/√2<a<1 by taking the source exponent up to a.

Keeping the sharper overhang already calculated improves this to
 2/3<s<1,    t>(6−5s)/(2−s).
Indeed the limiting gap coefficient becomes 3−s+2s(1−s)/(2−s), greater than the active coefficient 4−2s by (3s−2)(1−s)/(2−s). The integrated obstruction is therefore t≤3−2s+2s(1−s)/(2−s)=(6−5s)/(2−s). This also implies s+t>2 in the desired range, as needed for the first angular preparation. Thus in this range the exceptional exponent is at most (6−5a)/(2−a).
