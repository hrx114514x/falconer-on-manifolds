# Two arbitrary Lipschitz endpoint perturbations

This adds a degree of freedom to [main.md](main.md) and [critical.md](critical.md). Take the smooth **reversible** metric D of either of those statements. On each of the two supports allow an arbitrary real function satisfying

```math
 |f(x)-f(x')|\le (1-\rho)D(x,x'),\qquad
 |g(y)-g(y')|\le (1-\rho)D(y,y') ,\qquad 0<\rho<1 .
```

The functions are unrelated, and neither has to be differentiable. Then the local absolute-continuity and dimension estimates hold for

```math
                       D(x,y)+f(x)+g(y).
```

Positive-mass regular pieces above the threshold have the same dyadic L¹ and Fourier power bounds, with some positive exponent. All estimates on each fixed separated product in the proof are uniform in the two functions, after subtracting their values at fixed base points (only translations). In particular the value set of two given compact supports of dimension >d/2 has length bounded below by a positive constant **simultaneously** for all such perturbations, for fixed ρ and sufficiently small common chart.

## 1. The changed phases

Use the phase φ in [geodesic.md](../geo_eikonal/geodesic.md). The two transforms now use φ(x,ω)+f(x) and φ(y,ω)−g(y) respectively, with the second one conjugated in the outer conversion. Write φ+F for either. In all cases B_ω=∂_ωφ is unchanged. At angular stationary points the single-side phase difference has critical values

```math
               F(z)-F(z')\pm D(z,z').
```

The absolute values are comparable to |z−z′|. In particular for fixed ω the map

```math
            z\longmapsto(\phi(z,\omega)+F(z),B_\omega(z))
\tag{1}
```

on this side is uniformly bi-Lipschitz. Indeed if the B-difference is small relative to |z−z′| then the parameter lies close to one of the two stationary points, and the unshifted φ-difference has modulus at least (1−ρ/2)D by the angular estimates of geodesic.md. Otherwise use the B-difference itself. Functions on just the supports may be extended to the chart with the same bound by taking the infimum of F(x)+(1−ρ)D(x,z).

Inverting stationary phase on the external product is unchanged: the added factors are independent of ω and can be multiplied onto both sides of the pointwise inverse expansion. Retain the **unshifted** distance D for the prefactor D^{−(d−1)/2}. To prove regularity for the unweighted image, absorb D^{(d−1)/2} into the smooth separated coefficients there. There is no assertion that the new external scalar distance is positive or bounded away from zero. Its image lies in a fixed compact interval after translation.

For the internal recursion of one side use two types of positive count, with scalar functions

```math
             D(z,z')+F(z)-F(z'),\qquad D(z,z')-F(z)+F(z').
\tag{2}
```

These are transposes. Both are bounded below by ρD. Their angular parameter at the positive stationary point is unchanged, their respective transforms have shifts F and −F, and conjugation together with ω↦−ω permits either sign within the same argument. Equivalently take maxima over both signs on the entire single-curve recursion. For a positive count the internal auxiliary weight is (2^a D)^{−(d−1)/2} at depth a, still bounded above and below. Every stationary order uses derivatives in ω, never in the rough functions. In particular all coefficient separations use the unshifted smooth stationary phase.

## 2. Projection testing for a Lipschitz graph

This is the one place where replacing a spatial derivative by a derivative of F would be invalid. We use a different test. On an anchor cell Q at depth p define

```math
              G_\omega(z)=\phi(z,\omega)+F(z).
```

Test the probability of |G_ω(z)−G_ω(z′)|≤W_i(t) in the full conditional product on Q for both signs of F. This includes the usual unperturbed case. Denote the scalar in the mass profile by u (u=d/2 above threshold), let b=d−2u≥0 and θ=1−b. The required projection probability is at most

```math
       2^{-\theta(t-p)}R^{A_p-\min_{p\le j\le t}A_j+O_d(\sigma)} .
```

As before H=2^{t-p}, and write λ for the rescaled conditional probability, supported in a bounded set and u-Frostman down to H^{-1} with loss K. The angular law ξ is u-Frostman with loss L down to H^{-1}. Use the rescaled phase G(z,ω)=2^p[G_ω(c_Q+2^{-p}z)−G_ω(c_Q)]. For 1≤M≤H we have

```math
 \int_{M\le |r|\le 2M}\int
   \left|\int e^{irG(z,\omega)}\,d\lambda(z)\right|^2 d\xi(\omega)\,dr
            \lesssim KL\,M^{d-2u}.                                      \tag{3}
```

First use surface measure in place of ξ and a smooth enlarged radial cutoff, with smooth angular cutoffs on a finite cover. At a pair z,z′ the gradient in (r/M,ω) of the phase difference has norm ≳ M|z−z′| by (1), and all positive-order derivatives in these variables are O_j(M|z−z′|). Uniformity follows by the rescaling, since the angular derivatives of the difference never see F. Repeated integration by parts bounds the resulting kernel by C_J M(1+M|z−z′|)^{-J}. This gives O(K M^{1-u}) by annular summation.

On an angular chart of dimension d−1 localize the inner integral by a fixed smooth cutoff. Its angular Fourier transform, for each such r, is O_J((1+|η|)^{-J}) when |η|>C M, by nonstationary phase, uniformly in λ. In this calculation angular derivatives of G of all positive orders are bounded, which is why the value at c_Q was subtracted. Reproduce the low frequencies by a smooth Fourier multiplier at scale M; the error is O_J(M^{-J}) for any J. Cauchy–Schwarz in convolution and the ball bound for ξ cost at most C L M^{d−1−u} in the squared norm when passing from the angular volume to ξ. Multiplying these two bounds proves (3).

Summing dyadic annuli and using the squared-sinc majorant at tolerance O(H^{-1}R^{500σ}) proves the asserted projection test outside the usual exceptional set by Markov's inequality. The angular variation of the tested difference is O(2^{-p}) per radian because F cancels from angular derivatives. All mask smoothing and derivative bounds thus persist. The functions tested depend on the conditional law in the cell and on ω, not on which point of the cell is the witness.

## 3. Oscillation and the descent

In a suffix reduction the positive state is (2), at separation comparable to 2^{-a}, with 2p>a+t. For the unperturbed D the variation in the second variable on its p-cell differs from −φ(y,w_*) plus a constant by O(2^{a−2p}), using the witness angle and Taylor expansion of D and φ. The rough shift in this variable is retained **exactly**. Thus the scalar condition is a translated projection window of §2. Coarse grouping is valid by Lipschitz continuity of (2). The same masks occur in both orientations. The low and high frequency reductions use positivity and the inverse expansion of §1.

In the graph estimate use the same angular constraints and replace φ by φ+F in the scalar constraint at the appropriate endpoint. Moving a centre costs O(2^{-p}) by Lipschitz continuity. The count of the last unknown uses (1); a derivative of F is not used. The graph bound and the removal of reached factors therefore stay valid. The near bound is unchanged. In the far bound, split according to the unshifted D lengths. If their ratio exceeds 4/ρ, either critical value of the larger phase dominates the modulus of the smaller phase by a factor of two. Otherwise they are comparable with constants depending on ρ. The stationary gains still use D and the scalar radial integral now compares two lengths of the types (2). For each choice of signs use the corresponding positive counts after transposing either inner pair if needed. Cauchy–Schwarz in bin indices permits different positive measures, so the two length functions need not coincide. All list, coefficient and potential comparisons survive, without a new scale loss. This proves both descents with the same outer preparation as before.

## 4. Tangent components

In §3 of main.md let f(u),g(v) denote the restrictions in submanifold coordinates. Cauchy–Schwarz first in the v probability at fixed radial frequency removes g(v). In the integral of the squared inner u transform against dv dτ, compare the phase differences

```math
 \tau[D(x(u),y(v))-D(x(u'),y(v))+f(u)-f(u')].
```

Their gradient in (v,τ) still has norm ≳|u−u′|. Indeed the differences of the v-derivatives already control displacement transverse to the single radial kernel at the base pair. In a sufficiently narrow cone about this kernel the unshifted distance difference has modulus ≥(1−ρ/2)D(x(u),x(u′)), by first variation, continuity on directions, and shrinking the neighbourhood. This statement holds uniformly for all distinct u,u′ there by the first-order expansion along their joining coordinate segment and the local norm approximation to D. All higher derivatives in the integration variables are bounded by a constant times |u−u′|. Therefore the integral against dv dτ is O(R^{-s}) directly by nonstationary phase and the Frostman bound in u, with no spatial smoothing of f. To pass from v volume to the v probability, only frequencies O(R) are needed by nonstationarity in v of the inner integral before taking its square. A smooth reproducing convolution as in §2 costs O(R^{k-s}). Restoring dr contributes R and yields R^{k+1−2s}, exactly as before.

The test failures and power estimates are uniform in f,g. In the above-threshold case choose a fixed separated patch and positive relation Γ from main.md, independently of f,g. The pushed mass is fixed and the density bounds are uniform. Hölder thus gives the uniform length assertion. In the critical argument a large common starting depth can be used, though the retained set K is allowed to depend on the functions. □
