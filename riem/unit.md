# Critical Lipschitz delays in the Euclidean distance problem

The following argument aims to replace the strict Lipschitz condition of [rough.md](rough.md) by the **closed** unit ball. It uses an additional geometric pruning, not a limit in the Lipschitz bound. This is a separate extension, not needed in [main.md](main.md) or [pins.md](pins.md).

**Claim.** For two s-Frostman probabilities in bounded patches of ℝ^d with s>d/2 and two real functions f and g of Lipschitz constant at most one on the respective supports, the distribution of

```math
                      |x-y|+f(x)+g(y)
```

has a density. On separated products in the diffuse case described below the prepared pieces have the same power Fourier and Besov conclusion as in main.md. On two compact sets of dimension greater than d/2 the value set has positive length. The functions need not be the restrictions of differentiable functions. The estimates do not assert a pinned length result.

## 1. A geometric pruning rule

Here the directions are Euclidean, and both signs of a direction are treated at once. Fix S=d/2, k=floor(S)+1, so d−k<S and k−2<S. On a bounded root cube take any function F of Lipschitz constant ≤1, extended if needed by the infimum of the distance cones. Fix a spatial length r=2^{-j} and a small number b>0. Use cells of side comparable to b²r, with a fixed common centre for each cell, and join a first (low) copy of a cell to a second (high) copy whenever their centres z,z′ satisfy

```math
       r/4\le |z-z'|\le4r,\qquad
       F(z')-F(z)\ge |z'-z|-C b^2 r .                                    \tag{1}
```

The constant C can be any fixed sufficiently large number accounting for cell diameters. We claim one may charge each edge to one of its two ends such that at **each** cell the union of 20b-caps about all its charged directions and their negatives has mass

```math
                        \lesssim L b^\delta                              \tag{2}
```

for every spherical subprobability giving balls of radius h≥b mass at most L h^S, for a fixed δ>0 depending only on dimension. The charge does not depend on this angular subprobability. Use both copies to define the excluded caps at a physical cell.

Choose a small τ>0 so that d−k+(k+1)τ<S. Iteratively remove a vertex whose remaining directions either have a b-net of size ≤b^{-S+τ} or all lie within C′b^τ of an affine (k−1)-plane, charging all remaining incident edges to it. The first condition costs O(L b^τ). In the second, the intersection of the unit sphere with the enlarged plate can be covered by O((b^{τ/2})^{-(k-2)}) balls of radius O(b^{τ/2}). Indeed after orthogonal projection onto that plane the squared radius relative to the closest point to the origin varies by O(b^τ), so the radial thickness is O(b^{τ/2}). If the closest point lies outside the sphere, use the same bound or an empty set. Thus (2) holds with some positive δ. These bounds persist under enlargements of the cap radii by any fixed factor.

Suppose a nonempty residue remains. At every vertex there are k+1 directions whose convex hull has k-volume ≳b^{kτ}, by successively choosing away from the affine span of the previous directions. It does not matter that the affine planes in this assertion may vary with the vertex. Choose one high vertex and a b-separated collection of more than b^{-S+τ} of its low neighbours' directions. Their low centres are separated by ≳br and all lie in a ball of radius 4r. Work in boundedly many patches of diameter ≤r/20, retaining a constant fraction in one patch. For such a low centre z let V_z be the convex hull of its directions **towards** its high neighbours. For any point y in that patch and v∈V_z,

```math
 F(y)\ \ge\ F(z)+v\cdot(y-z)-C_1|y-z|^2/r-C_1 b^2 r.                    \tag{3}
```

This follows for a vertex direction from F(y)≥F(z′)−|y−z′| and Taylor expansion at z, and then by convex combinations. For two low centres z,w in the patch and v∈V_z, u∈V_w, the two inequalities give

```math
                 (v-u)\cdot(z-w)\ge -2C_1|z-w|^2/r-2C_1b^2r .
```

For a reference point o of the patch put Z=(z-o)/r. Replace v by v+2C₁Z. The new graph satisfies the monotonicity inequality with error O(b²). Under the map (Z,V)↦Z+V, its squared distances are at least |ΔZ|²+|ΔV|²−O(b²). Use a sufficiently large constant times b separation in Z and in each translated convex hull, passing to a constant fraction of the centres by packing. Each hull contains ≳b^{-k+kτ} separated points by its k-volume. Their images in a fixed bounded d-ball are separated at scale b, so

```math
                  b^{-S+\tau}\, b^{-k+k\tau}\lesssim b^{-d},
```

contrary to the choice of τ. This proves the pruning rule. In particular the estimate is uniform in the local spatial mass distribution, even through intervals with no branching.

## 2. Additional masks

We describe precisely how to append the tests to the Euclidean case of [geodesic.md](../geo_eikonal/geodesic.md) with the changes in [rough.md](rough.md). Spatial depths are integers. Put R=2^N and use the parameters β,κ,σ and smoothing budget J from the transfer proof. Take a further fixed parameter 0<ε≪σ and write b=2^{-ceil(εN)}, L₀=2ceil(εN)+C_d, so the cells of §1 can be taken at depth j+L₀. Constants can absorb root diameters by allowing finitely many negative j at the top. Use (1) for every j with anchor j+L₀≤N, separately for either side; the rule for F also controls −F by reversing a pair. These tests refer to all cells, not just to one mass class.

At a level i=0,...,J require the test direction to be outside the charged caps of radius (10−i/J)b at a point's anchor cell. Use smooth even masks between successive radii as usual, identically one when the test holds and supported in the next good set. They have derivative bounds O_n(b^{-n}) for every fixed n. They are constant in the spatial variable on their anchor cell. Below one can use a slightly wider interval of radii between 5b and 15b for extra buffers. At cutoff depth t include **all** these extra tests with anchor ≤t, including at the two outer endpoints at t=N. The number of tests is O(N). Use a cap loss R^{ε′} in the radial preparation with ε′ much smaller than εδ. Formula (2) and the union bound give a power saving on the discarded mass at either end. For every fixed i, smoothing products gives angular derivative costs at most b^{-1} times a subpower per derivative. These costs fit the R^σ allowance of the original proof. Use no spatial derivatives of a mask.

The following observation is used repeatedly. If z,z′ have separation ≳2^{-t}b^{-2} with a sufficiently large constant, the relevant annulus has anchor ≤t. Suppose a direction ω is within b of ±(z−z′)/|z−z′| and

```math
                         |F(z)-F(z')|\ge (1-b^2)|z-z'|.
```

Then (1) applies at their anchors and at least one of the two extra tests fails even with radii 5b, since the shift of direction caused by changing to the cell centres is O(b²). In particular when both extra tests hold at ω, with the same buffers, either the transverse projection has size ≳b|z−z′|, or whenever the transverse projection is smaller than a sufficiently small multiple of b|z−z′| one has

```math
 |\,\omega\cdot(z-z')+F(z)-F(z')\,|\gtrsim b^2 |z-z'| .                   \tag{4}
```

The small constant in the transverse test ensures that the cosine loss is ≤b²/2. The same assertion holds with the sign of F reversed.

## 3. Scalar projection tests

At anchor depth p for a descriptor [p,t] of the original list test the *actual* projection ω·z+F(z), and its version with −F. Inside the full conditional probability on each p-cell use the extra mask product C_t(z,ω) through depth t, with a buffer making it identically one whenever all extra tests through t are passed at any required level with a b/2 perturbation, and supported where all of them pass at radius 5b. Use this in place of the unweighted conditional measure in both factors of the projected pair test. This is one test function of the direction per anchor; it is not a position-dependent endpoint substitution after forming a pair. The required threshold is

```math
 (1+i/J)\,2^{-(t-p)} R^{A_p-\min_{p\le j\le t}A_j+C_d\sigma}.
```


Here is the angular average justifying its discard estimate. Write H=2^{t-p}, rescale the cell to unit size and F by the reciprocal spatial scale after subtracting a constant. Write α for the resulting probability, with S-ball loss K down to H^{-1}. For an angular subprobability ξ as in §2 we have, at 1≤M≤H,

```math
 \int_{M\le|r|\le2M}\int \left|\int e^{ir(\omega\cdot z+F(z))}
                 C_t(z,\omega)d\alpha(z)\right|^2 d\xi(\omega)\,dr
       \ \lesssim K R^{\epsilon'+C_d\epsilon+o(1)} .                     \tag{5}
```

With angular volume, the kernel of the square and an enlarged smooth annulus has trivial bound O(M) for pairs closer than C b^{-2}/M. For others, the gradient in (r/M,ω) has size ≳M b²|z−z′| by (4) on the product of the mask supports. Higher derivatives are O_j(M|z−z′|). A fixed large number of integrations by parts outside this small diagonal, using the b^{-1} derivative bound and (4), gives O(K M^{1-S} b^{-C_d}R^{o(1)}) after annular summation in space. An explicit justification is to insert a smooth cutoff on the normalized gradient size ≥c b²/2 equal to one on the support. Integration by parts of fixed order >d costs a fixed power of 1/b. The small diagonal obeys the same integrated bound by the ball estimate. To replace angular volume by ξ, localize in angular charts as in rough.md §2. Reproduce at angular frequency M b^{-C} with a fixed sufficiently large C. Integration by parts on the complementary Fourier tail beats every required power of M and of b by increasing the fixed order, because angular derivatives cost O_j((M/b)^j R^{o(1)}). Passing to ξ then costs O(R^{ε′}(M b^{-C})^{d-1-S}). Where that resolution is finer than R^{-1}, use the R^{-1} cap bound and enlarge the exponent loss by another fixed power of b^{-1}, since M≤R. This proves (5), using d=2S.

A squared-sinc majorant and Markov as in rough.md give the required failure bound for the enlarged constant C_d. To transfer a good test to nearby directions, vary ω by O(2^{-(t-p)}R^{50σ}). All projection descriptors have length at least ceil(κN), so this is o(b). The scalar window enlargement is covered by W_{i+1} versus W_i, and the absolute error from varying the mask weights is at most 2^{-(t-p)}R^{50σ+O(ε)+o(1)} by their Lipschitz bound. This is paid by the increment of the threshold above, of size at least 2^{-(t-p)}R^{C_dσ}/J. Thus the projection test has an ordinary smoothed mask with the original derivative scale. All parallel tests remain unchanged.

## 4. Descent with the extra tests

For separate outer shifts f,g use phases z·ω+f(z) and z·ω−g(z), conjugating the second transform. Their angular oscillations have unchanged stationary points. Upon duplication of one endpoint the internal positive states may use either transpose of |z−z′|+F(z)−F(z′), as in rough.md. Use the weight of the original **unshifted** distance in inverse conversion, or remove it at the outer step by separation of the smooth coefficients. The supports of the masks are preserved under normalized angular differentiation.

A positive state on [a,t] uses the original list together with the extra tests through t at the same level. Its angular children keep the full extra list through the upper end of the retained base. One may simply retain all these short-scale factors even at reached anchors. They stay bounded with the derivative allowance in §2. In the angular graph estimate, for a fixed retained row choose the first unknown cell by the unchanged parallel test. Two candidates for the other unknown cell have their transverse and shifted scalar coordinates within O(T) of one another at the cap centre, with T=2^{-p}R^{30σ}, using the notation of geodesic.md §4. One may test these comparisons on actual witnesses in the respective cells. Changing from their own cap angles changes the **differences** by O(2^{-a} times the cap diameter)=O(T). If the witness separation were greater than a sufficiently large constant times b^{-2}T, their directions to one another would be within a small multiple of b of the cap centre up to sign. The cap diameter itself is then o(b), since the separation is O(2^{-a}), and the common angle passes the two extra tests with buffer. The annulus anchor has been reached in the sense of being no deeper than the base end, since that end is at least p. Formula (4) gives a contradiction. Thus the number of candidates is at most O((1+b^{-2}2^p T)^d), an allowed loss. The same proof applies to columns.

For the suffix step keep only actual pairs satisfying the parent conditions. On each p-cell product with a witness, the change of direction from the witness throughout the product is O(2^{a-p})=o(b). For each second endpoint appearing in retained pairs its C_t at the witness angle equals one. Thus the weighted projection test of §3 bounds fine bin squares on **the retained part** by the original estimate with the full product mass as coefficient, keeping the shift exactly as in rough.md. For recombination the full p-cell product satisfies the coarse list at the next level: all extra anchors through p are fixed on those cells and the angular variation is smaller than the buffer. Therefore the full product coarse masses may be used in the sum, exactly as required in the suffix proof. This explains why the anchor depth, and not only the size of an exclusion cap, matters. The low, high, direct and near cases are unchanged, with old extra factors retained on angular children. Include both signs in all the weighted scalar tests.

For a far step let d_+≥d_- be the two **unshifted** internal lengths. Here d_+≳2^{-v+2L_*} with L_*≥10σN as in the ordinary recursion. In particular all relevant extra tests for this pair are present. At any supported stationary coefficient the corresponding shifted critical magnitude is at least b²d_+ and at most 2d_+. If d_-<b²d_+/4 the other phase can be left unexpanded, and radial integration by parts gives arbitrary power decay, since 2^v b² d_+ is a fixed positive power of R. Otherwise expand both: the smaller length loses at most a factor O(b^{-2}) in its stationary parameter, which still leaves an arbitrary-power accuracy after increasing the order. Both stationary pairs impose the full child masks including the extra tests through v, since none were dropped. Their scalar lengths are nonnegative when ordered according to the stationary sign. The binning comparison applies between these two shifted length measures. The permitted length ratios and the stationary factors cost at most fixed powers of b^{-1}.

For precision in the unequal unshifted lengths choose the common child depth j so that the smaller length is between K_d 2^{-j} and 2K_d 2^{-j}, for a fixed large dyadic K_d. Permit separated positive states at this depth up to separation C K_d b^{-2}2^{-j}. Then a<j≤v−2L_*+2log₂(1/b)+O_d(1)<v. There are at most O_d(b^{-2d}) partners for each first cell and the inverse distance weight on such products is bounded above and below up to b^{±C_d}. The angular inverse coefficients with fixed-order spatial derivatives in rescaled cells remain bounded after extracting the leading weight, since the lower separation is unchanged. Thus the change to the low transition is at most b^{-C_d} for a dimensional constant, from domination of the positive measure. The same applies to the other finite normalization and counting losses. In particular this does not introduce R^{C_dσ} on low steps. There are at most O(1/σ+1/κ) total steps. After choosing β,κ,σ for the original proof take ε sufficiently small that O_d(ε/σ+ε/κ) is absorbed by the entry margin; only after that choose ε′ for the discard bound. Every other added power is absorbed by the original buffers. The outer approximation and dyadic summation now prove the claim on prepared products.

## 5. Euclidean exceptional pieces

For a diffuse product use main.md with k=ceil(d/2) when d is odd and its plate and directional preparation. In this Euclidean application it suffices to remove charged **affine** k-planes, because the exponential cones of plates.md are just such planes. In even dimensions no exception is needed. When one or both components lie on affine k-planes and one joining direction is transverse, the argument of main.md §2 gives the same preparation with full product. At double tangencies fix the pin y on its k-plane. Then x lies in that plane. Unless the two k-planes coincide this has zero mass by the diffuse assumption or the dimension bound k−1. If the planes coincide, restrict all variables and both Lipschitz functions to that lower-dimensional Euclidean space. The strict inequality s>k/2 still holds. Induction proves the result, with no need to invoke the rank calculation for differentiable shifts. In dimension two there is no lower-dimensional exception. On disjoint supports with arbitrary positive masses use countably many separated compact patches. The diagonal has product measure zero. This completes the argument.
