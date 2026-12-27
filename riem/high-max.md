# Power decay at a frequency chosen separately at each pin in dimension three

We derive the full threshold s,t>3/2 for **positive pinned Fourier dimension** in Euclidean three-space. We use the setup and mass profiles of [maximal.md §§1–2](maximal.md), the gap argument of [planar-max.md](../geo_eikonal/planar-max.md), the hyperplane incidence and positive slope calculation in [spectrum.md](../geo_radial/spectrum.md), and the radial preparation of [main.md](main.md). The new step is the nonlinear estimate in §§2–3 below. It removes the restriction that the spatial pin cell must be sufficiently small to linearize the pin variable. We record the argument in any dimension d≥3 under the indicated angular assumption. It is a research proof, not an assertion of external validation.

**Local estimate.** Let s>d/2, s+t>d. Suppose μ,ν are two probabilities on fixed bounded separated patches in ℝ^d. Write e=(x−y)/|x−y|. On a pair set G assume the y measure at each fixed x, restricted to its G-section and pushed to e, has cap exponent u with s+u>d, and exponent κ>0 about linear hyperplanes. For fixed s,t,u,κ and sufficiently small ε and some γ>0 the following estimate holds at R=2^N:

```math
 \left|\iint e^{iR\rho(y)|x-y|}a(x)b(y)\,d\mu(x)d\nu(y)\right|
       \le (\mu\times\nu)(G^c)+O(R^{-\gamma}) .                         \tag{A}
```

Here the exponents s,t are ball bounds on the respective spatial measures; the ball, cap and hyperplane bounds are needed down to R^{-1} with constants at most R^ε. The selector 1≤ρ≤2 is arbitrary measurable, |a|,|b|≤1. No assertion is made at the endpoints s=d/2 or s+t=d.

## 1. Necessary profiles

Assume failure with ε,γ tending to zero and take the sequence and the restricted product probabilities of maximal.md §1. Denote the lifted pin measure on (y,ρ) by ν as well. We have a subpower excess over the mass outside G; all original probability bounds on these classes now have subpower loss. Use m for the source profile, M for the two-depth pin profile and

```math
 A(c)=m'(1-c),\qquad H(c)=M(c,c).
```

Then 0≤A≤d and

```math
 \int_b^1 A\ge s(1-b),\quad H(0)=0,\quad H(1)\ge t .
```

The positive slope estimate proved in spectrum.md §3 gives

```math
                       A(c)+H'(c)\le d
               \quad\text{a.e. on }\{A>0\}.                            \tag{B}
```

We will prove that at every c∈(0,1) where m is differentiable at 1−c with A(c)>0,

```math
 H(c)\le M(j,c)+(d-1)(c-j)
           \qquad\text{whenever }\max(0,2c-1)\le j\le c .              \tag{C}
```


The proof of this last statement is local in the choice of c. If it fails, take p>d−1 close enough to d−1 to keep the strict violation, and start the violating interval strictly above max(0,2c−1). Minimize M(z,c)−pz between that start and c. The minimizing j satisfies

```math
      \max(0,2c-1)<j<c,\qquad M(z,c)-M(j,c)\ge p(z-j)\quad(j\le z\le c).
```

Fix l=R^{-j}, K=R^{c-j}, a₀=1−c and α=A(c)>0. Divide the pins into cells P at depths (j,c); discard light cells as in maximal.md. The spatial conditional probability ν_P scaled by l^{-1} to unit size has the p-ball bound down to K^{-1}, with loss K^λ, for λ>0 as small as desired. In fact the frequency bin is fixed in forming these conditional estimates. Choose λ smaller than the power margins used below. By choosing the light-cell threshold R^{-M(j,c)}K^{-λ/2} the lost mass is power-small.

## 2. A nonlinear phase estimate

For source positions x and bounded vectors z define

```math
 T_{x,z}(y)=z\cdot e,\quad
 u_{x,z}(y)=|x-y|^{-1}P_{e^\perp}z,\qquad e=(x-y)/|x-y|.
```

Write u₁,u₂ for these vectors at two source labels (x,z),(x′,z′). The sign of the y-gradient is minus u. Let L=|x−x′|+|z−z′|. For all derivative orders the difference of the two T's has derivatives O_j(L) on a fixed enlargement of a pin patch.

At a point where both labels obey |u_i|,|T_i|≥η with 0<η≪1 and |u₁−u₂|≤c₀η^{C} L for a large absolute C, the y-Hessian of T₁−T₂ has at least two singular values ≳η^{C_1}L. We include details to cover labels arbitrarily close to one another. With r_i=|x_i−y|, b_i=e_i/r_i, v_i=T_i/r_i², the individual Hessian up to common sign is

```math
                 u_i\otimes b_i+b_i\otimes u_i+v_i(I-e_i e_i^T).
```

These parameters are bounded and |v_i|≳η. Position x and z can be recovered smoothly from (b,u,v) with bounded local constants, hence |b₁−b₂|+|v₁−v₂|≳L. Replace u₂ by u₁ and e₂ by its normalized projection to u₁^\perp, taking b₂ in this adjusted direction. This changes the displayed matrices and parameters by O(η^{C−1}L); the lower bound just obtained persists.

Write n=u₁/|u₁| and e₂=cos θ e₁+sin θ f in n^\perp with f⊥e₁, |f|=1. The e₁,f principal minor of the difference is −v₁v₂ sin²θ. If |sin θ|≥η⁴L this gives a minor of magnitude ≳η^{10}L². Otherwise, if |b₁−b₂| is at least a sufficiently small constant times L, its e₁ component has magnitude ≳L. The n,e₁ minor has off-diagonal square ≳η² L² and diagonal product O(η⁸L³). If |b₁−b₂| is smaller, |v₁−v₂|≳L and the n,f minor is (v₁−v₂)²+O(η⁸ L²). Thus a two-dimensional compression has a determinant of the asserted size. All entries of the difference are O(L). Taking C large absorbs the perturbation, proving the singular value assertion.

Let y₀ be the centre of P, ν_P in rescaled coordinates Y=(y−y₀)/l, and choose smooth fixed compactly supported cutoffs on a larger Y ball. Consider the integral against such a cutoff of

```math
 \exp\!\left(iK\rho_0\frac{(T_1-T_2)(y_0+lY)-(T_1-T_2)(y_0)}{l}\right),    \tag{D}
```

with 1≤ρ₀≤2. Write q=|u₁(y₀)−u₂(y₀)|, require |T_i|,|u_i|≥η at the centre and take η=K^{-ε₁} with ε₁ sufficiently small compared with j/(c−j). If q>C₀lL, with a fixed large C₀, integration by parts costs O_J((1+Kq)^{-J}) for every J since higher derivatives after division by Kl⁰ are O_j(lL). If q≤C₀ lL, the bound is

```math
                     O\bigl(\eta^{-C_2}(1+K l L)^{-1}\bigr).             \tag{E}
```

For L=0 use the trivial bound. Otherwise choose two fixed coordinate directions at the centre giving the preceding nondegenerate compression, and slice in the others. After dividing the phase by K l L the Hessian on those two directions is uniformly within O(l) of an invertible matrix of inverse norm O(η^{-C₁}); its higher derivatives are bounded. The two-dimensional stationary estimate costs only fixed powers of η^{-1}. To see this directly, the two-component gradient map increases distances by ≳η^{C₁} on the enlarged ball, so the area where it has norm ≤b is O(η^{-2C₁}b²). For K l L≥1 keep the region of gradient size ≤(K l L)^{-1/2} and integrate by parts three times on doubled gradient annuli above it, with normalized cost O((K l L b²)^{-1}) per step. This proves (E), without an inverse power of the separation of the source labels alone.

## 3. Using the estimate in the history test

Partition x into cells Q of depth a₀. For every nonlight Q draw x,x₂ independently from the conditional μ_Q, and set z=R^{a₀}(x−x₂). We use the law τ of (x,z) obtained by averaging with the **original class weights** μ(Q). Light cells are omitted. For some sufficiently small ε₁>0 as above, the law of z given x gives |z|≤K^{-ε₁/3} probability at most K^{-c₁} for some c₁>0. This follows by differentiability from

```math
 m(a_0+(\epsilon_1/3)(c-j))-m(a_0)
       \ \ge\ (\alpha\epsilon_1/6)(c-j).
```

Use threshold R^{-m(a₀)}K^{-λ/2} for light Q and choose λ small afterwards. In particular no lower bound on α uniform in the profiles is needed.

Within each Q×P first discard the x's whose conditional P-section of G has probability <K^{-λ′}, where λ′>0 is sufficiently small, chosen last. The total mass removed is at most the original mass outside G plus K^{-λ′}. This is an x-only cutoff in each product. Denote the resulting source weight by a_P, retaining modulus ≤1. Apply Cauchy–Schwarz first in the pin probability and the Q weights, then expand the squared source integral. The resulting bound for the squared modulus of the remaining sum is

```math
 \sum_P\nu(P)\int d\nu_P(y,\rho)\int
          a_P(x)\overline{a_P(x_2)}
            e^{iR\rho(|x-y|-|x_2-y|)}\,d\tau(x,z).
```

A harmless inequality rather than equality accounts for omitted cells. Crucially the absolute value is not taken inside the (x,z) integral. Up to a phase independent of (y,ρ) the exponent is

```math
 K\rho_0\frac{T_{x,z}(y)-T_{x,z}(y_0)}{l}
        + R^c(\rho-\rho_0)T_{x,z}(y_0)
        + O(R^{2c-1-j}+R^{-j}+R^{c-1}).
```

Indeed the first-order spatial Taylor remainder varies by O(R^{-2a₀}l) over the pin cell, and by O(R^{-2a₀-c}) after multiplication by the selector increment. Since j>2c−1 all errors are power-small. Expand the exponential of the second term in its power series, with summable coefficients and bounded separate factors after fixed rescaling. Thus it suffices to bound, uniformly over weights |w_P|≤1 vanishing on the omitted x's,

```math
 \sum_P \nu(P)\int |U_P(Y)|\, d\nu_P,\quad
 U_P(Y)=\int w_P(x,z)
           \exp\left(i K\rho_0 [T_{x,z}(y_0+lY)-T_{x,z}(y_0)]/l\right)d\tau(x,z).
```

Remove in this last expression all (x,z) failing |u|,|T|≥η at y₀. These are P-dependent cuts, **before** applying oscillatory estimates. The discarded mass is power-small: for z of size ≥K^{-ε₁/3}, failure forces the direction to a cap or a linear hyperplane neighbourhood of width O(K^{-2ε₁/3}) at each actual pin in P, as l≪η. Insert 1_G(x,y) at cost K^{λ′} for the nonnegative mass estimate, using the x-only cutoff. Apply the angular hypotheses at x, and use the small-z estimate above. Choose λ′ small relative to all these savings.

We claim, for smooth fixed cutoffs ψ≥0 on an enlarged Y-ball,

```math
            \sum_P\nu(P)\int \psi(Y)|U_P(Y)|^2\,dY
              \lesssim K^{-1+O_d(\epsilon_1)+\lambda'+o(1)}.              \tag{F}
```

Expand. Each pair contributes (D). At any actual pin in P the difference of the two u-vectors differs from its value at the centre by O(lL). Put n₁=u₁/|u₁| at the actual pin. If q≤b and lL≤C b then

```math
                        |n_1\cdot(x-x')|\lesssim b/\eta,
```

because u₂ is perpendicular to x′−y. With the first label retained, the map e↦n₁ has two inverse branches of Lipschitz constant O(η^{-1}) at fixed x,z, by the projection formula in spectrum.md. Thus after inserting 1_G for the first label only (cost K^{λ′}), the averaged mass of pairs with q≤b, lL≤C b is at most

```math
                  K^{O_d(\epsilon_1)+\lambda'+o(1)} b \qquad(1/K\le b\le C).
```

This is precisely spectrum.md (1), since x′ has marginal bounded by μ, and it also holds for large b by the trivial estimate. The bound holds for actual y averaged over P, with no requirement of angular estimates at the artificial centres. In the nonstationary case sum over doubled values of max(1/K,q) using J=3. In the other case sum (E) over doubled values of max(1/K,lL). The latter sum loses only O(1+log K) after cancellation of b. This proves (F).

Finally the rescaled smooth phase in U_P has all derivatives of positive order bounded before multiplication by K. After a fixed smooth cutoff its frequencies beyond C K have arbitrary power decay by integration by parts in Y. Reproduce the low frequencies with a Schwartz convolution and use the p-ball bound of ν_P as in maximal.md §4. Passing from the squared volume norm to the squared ν_P norm costs O(K^{d-p+λ}). Because p>d−1, first choosing ε₁ small relative to p−(d−1), then λ and λ′, gives a power saving. Cauchy–Schwarz proves that the sum of L¹ norms is power-small as well. This rules out the subpower excess and proves (C).

## 4. Finishing

Let E be the closure of the points in (C) together with 0. The point 1 is in E because m(a)≥sa for all a. For almost every point of E, H′≤d by (C) and M(j,c)≤M(j,j)+c−j. Thus (B) holds there even at A=0. On any complementary gap (a,b), A=0 almost everywhere. It follows that s(1−a)≤d(1−b), so 2b−1≤a. Apply (C) at b with j=a by continuity to obtain H(b)−H(a)≤d(b−a). Integrating over E and adding the countably many gaps gives s+t≤m(1)+H(1)≤d, a contradiction. This proves (A).

For d=3, s,t>3/2, choose an angular exponent slightly above 3/2 and below min(s,t,2). It gives the hyperplane condition at once because great circles have dimension one. The quantitative preparation, transverse case, and fixed-relation argument of main.md and maximal.md §5 apply. On the double-tangent stratum the mixed-rank pinned estimate in pinned.md §5 gives the strictly decaying squared shell norm and hence power decay of the supremum by the bounded first derivative, as explained in maximal.md. Therefore for compact sets above 3/2 a pinned distance set of positive Fourier dimension exists, indeed for almost every pin of a second such Frostman law. For an exceptional **set of pins** use a fixed compact source patch and the Borel condition of positive decay for one of countably many fixed source restrictions whenever the full measure conclusion is available. In the odd-dimensional diffuse case the good section may instead depend on the pin; the almost-everywhere assertion for each pair of measures uses disintegration and does not require a measurability assertion about the Fourier dimension of arbitrary sections.

**The same sharp upper threshold holds in d=4.** If s,t>2 take 2<u<min(s,t,3). Hyperplane avoidance is automatic from u since a great 2-sphere is covered by O(r^{-2}) caps of radius r. To prepare this higher cap exponent one needs to cross the integer 2 in radial.md. In this case use k=3 for plates.md, the smooth-stratum decomposition and the tangent argument, slightly decreasing s,t if necessary so that 2<s,t<3. The inequalities needed here are s,t>k−1 and s+t>k+1, both valid. Alternatively for dimensions three and four in Euclidean space there is a direct preparatory proof without smooth-stratum decomposition: decompose the pin measure into a part charging no affine hyperplane and countably many parts carried on hyperplanes. Apply the ordinary argument on pairs charging no hyperplanes, and the transverse or tangent argument on the remaining pairs. In particular for each d∈{3,4}, for every compact set of Hausdorff dimension >d/2 in Euclidean space there is a pin in it with pinned distance set of positive Fourier dimension.

A Borel exceptional-set formulation can also be justified without requiring a Borel choice of a measure on every section. For a fixed compact source E the set of pin locations for which a probability on the distances has power Fourier decay is Borel. On each bounded closed pin box, take probability measures on a fixed common compact distance interval. The support restriction to D(E,y) is a closed relation by continuity in Hausdorff distance, and the Fourier bound C(1+|r|)^{-1/n} for all rational r is closed for fixed integers C,n. Project this compact set to the pin box and take the countable union. Thus the bad set has dimension at most d/2, by applying the two-measure result to any higher-dimensional compact restriction of bad pins. To ensure separation one may use two disjoint compact source restrictions of dimension >d/2 and countably many product patches off the diagonal.
