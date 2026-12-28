# Lean formalization: local Falconer argument

The manuscript and its Lean development have different statuses. A checked
reduction with a hypothesis about the distance pushforward is **not** a proof
of that hypothesis or of the manuscript's Falconer theorem. In particular, an
assumption of absolute continuity, a Fourier shell estimate, or a prepared
pair does not verify the corresponding research step.

## Build and checked scope

The project is pinned to Lean/mathlib **4.19.0**. From this repository root:

```sh
lake exe cache get
./scripts/check-lean.sh
```

The check builds the project and rejects any transitive axiom other than Lean's
standard `propext`, `Classical.choice`, and `Quot.sound` in its public theorems.
A theorem's explicit hypotheses are not thereby discharged.

- [Geometry](Falconer/Geometry.lean) and [Localization](Falconer/Localization.lean):
  intrinsic distance images, compactness, Lipschitz invariance of source
  dimension, countable separated rectangles, and an exact-dimension compact
  local piece. A bi-Lipschitz chart is not used to replace the intrinsic metric.
- [Frostman](Falconer/Frostman.lean), [MeasureEndpoint](Falconer/MeasureEndpoint.lean)
  and [StrictReduction](Falconer/StrictReduction.lean): restriction and
  atomlessness from ball growth, absolute-continuity gluing, removal of a
  positive weight, and a single strict compact-set implication from a Frostman
  existence input and the separated-patch analytic bound.
- [CommonPhase](Falconer/CommonPhase.lean), [Descent](Falconer/Descent.lean)
  and [Threshold](Falconer/Threshold.lean): differential identities for a
  candidate phase, penalized-minimum widening, potential compensation and
  iteration, plus the parity and mixed-rank exponent arithmetic.
- [ShellInverse](Falconer/ShellInverse.lean) and [ShellScales](Falconer/ShellScales.lean):
  inverse coefficients in a noncommutative operator ring, cancellation of the
  truncated products, support and order of the remaining coefficients, and
  the numerical power savings in (A)/(B), conditional on their analytic inputs.
- [AngularProfile](Falconer/AngularProfile.lean) and [GraphBound](Falconer/GraphBound.lean):
  endpoint normalization, the finite cap-profile sum, row/column weighted
  bounds, and an integer grid fiber count. They do not establish the
  geometric pruning or oscillatory integration-by-parts hypotheses.
- [GaussianMultiplier](Falconer/GaussianMultiplier.lean): proved the
  one-dimensional **quadratic stationary-phase expansion** against an
  integrable continuous amplitude with integrable Fourier transform, bounding
  the error by its weighted Fourier moment. The proof includes the damped
  Fourier pairing, the uniform multiplier bound, removal of damping on both
  sides, and the scalar Taylor estimate.
- [GaussianFiniteDimensional](Falconer/GaussianFiniteDimensional.lean):
  extends the pairing and explicit remainder to definite quadratic phases
  in any finite-dimensional real inner-product space, for either sign.
  For a Schwartz amplitude the order-`J` remainder is bounded in terms of
  `L¹` norms of input derivatives through order `2J + dim + 1`. Turning
  the actual geodesic phase into such quadratics and transporting the amplitude
  bounds uniformly, with the off-stationary contribution, remains to be done.
  This does not assert (A).
- [FourierJets](Falconer/FourierJets.lean): identifies the entire
  truncated stationary-phase Fourier polynomial with the corresponding
  finite local jets at the critical point, including all signs and constants.
- [FourierSeparation](Falconer/FourierSeparation.lean) and
  [SeparatedShellL2](Falconer/SeparatedShellL2.lean): separate a smooth
  spatial coefficient using Fourier inversion and a finite frequency
  weight. The normalized coefficient has a finite derivative bound; the
  two endpoint factors need only be bounded and measurable. The scalar
  radial L² estimate then follows from Cauchy–Schwarz and Tonelli.
  Applying the bounds uniformly to the actual angularly differentiated
  coefficients and completing the shell estimate remain separate.
- [CompactParametricIntegral](Falconer/CompactParametricIntegral.lean)
  and [ParametricFourier](Falconer/ParametricFourier.lean): every finite
  parameter derivative passes through the compact spatial Fourier integral
  and the parameter-independent weight. The corresponding Schwartz
  derivative budget gives a frequency-uniform bound; the actual angular
  coefficients still require uniform control of that spatial budget.
- [CapPacking](Falconer/CapPacking.lean) and
  [WitnessGraph](Falconer/WitnessGraph.lean): a separated angular-sphere
  half-cap net has bounded full-cap overlap by ambient Haar packing.
  Given the witness-containment and inverse-Lipschitz phase-box inputs,
  a retained graph degree is bounded by the parent and integer-grid counts.
  [SmoothCaps](Falconer/SmoothCaps.lean) gives a normalized smooth
  partition with that overlap and proves the unnormalized ambient bumps
  obey the expected δ⁻ⁿ bounds. [CapDenominatorJets](Falconer/CapDenominatorJets.lean)
  controls the derivative sum using only centers whose closed caps contain
  the evaluation point. [NormalizedCapJets](Falconer/NormalizedCapJets.lean)
  proves the same δ⁻ⁿ bounds for the normalized ambient weights at
  half-cap covered points, in particular on the sphere. [GnomonicJets](Falconer/GnomonicJets.lean)
  controls chart jets uniformly under rotations, and [ScaledChartJets](Falconer/ScaledChartJets.lean)
  gives the sharp normalized cap bounds in these coordinates, including
  complex one-coordinate derivatives along unit-speed affine chart lines.
  The separate geometric inputs to the phase and graph bounds remain open.
- [DividedDifference](Falconer/DividedDifference.lean): a joint smooth
  extension of normalized scalar increments divided by the norm of a vector
  increment at zero scale, assuming a nonzero first-order vector denominator.
  The proof includes preservation of joint smoothness by integration over
  the unit interval. The identification of the denominator with the actual
  geodesic distance is separate.
- [ExponentialZoom](Falconer/ExponentialZoom.lean): a smooth coordinate
  exponential with identity velocity derivative has a smooth zoom through
  scale zero and the flat addition model as its limit. Every fixed fiber
  derivative converges uniformly on compact sets. These lemmas are
  formulated for a supplied smooth coordinate map; the manifold chart is separate.
- [NormalZoom](Falconer/NormalZoom.lean): for supplied smooth foot and
  normal fields, the scaled normal-ray map is jointly smooth with the stated
  flat model. Its derivative in foot and time converges uniformly on compact
  angle/foot/time sets. Sufficiently small scales share an image ball with
  a unique preimage in the prescribed source ball for each angle. The
  Riemannian fields and their geometric hypotheses remain separate.
- [QuantitativeChart](Falconer/QuantitativeChart.lean): a derivative bound
  relative to an invertible linear reference yields a parameter-uniform
  common image ball with unique preimages. Fiber derivative closeness gives
  smooth local inverses that agree with the chosen joint inverse on a common
  open target. The same inverse-Lipschitz bound controls the distance from a zero of a gradient in a pole chart, once that
  chart's derivative bound has been proved.
- [NormalChartDifferential](Falconer/NormalChartDifferential.lean): the local
  inverse of a jointly smooth parameter-preserving map retains the parameter.
  For an invertible normal chart, orthogonality of the transported foot
  directions and unit time speed identify the differential of signed time
  with the metric covector of the final velocity. Constructing that chart
  and obtaining orthogonality by first variation on the manifold remain open.
- [AngularChart](Falconer/AngularChart.lean): exact inverse-chart substitution
  with the absolute Jacobian, smooth zero extension of an interior-supported
  amplitude, and packaging as a Schwartz function. Composition and
  multiplication by a controlled density preserve the scale exponent.
  The actual geodesic chart and its uniform derivative bounds are not provided.
- [WeakCompact](Falconer/WeakCompact.lean): probability measures on a compact
  Hausdorff Borel space are weakly compact. Eventual bounds on open sets pass
  to one limit simultaneously. The finite Frostman measure construction
  supplying those bounds is still missing.
- [GraphPairing](Falconer/GraphPairing.lean): the row/column Schur bound applies
  to finite complex edge pairings with coefficients of modulus at most one.
  The geometric degree bounds for the actual graph remain separate.
- [NonstationaryBoxes](Falconer/NonstationaryBoxes.lean): conditional
  one-coordinate integration-by-parts bounds transfer to a product box by
  Fubini, preserving the decay factor up to the transverse volume.
- [Nonstationary](Falconer/Nonstationary.lean): integration by parts for a
  variable phase with a nonzero derivative and the exact quotient rule for
  its transformed amplitude; both variable and linear phases have iterated
  identities, and the one-step variable and iterated radial estimates are
  quantitative. Uniform control of the angular amplitude derivatives in a
  family of curved charts still has to be derived.
- [Dyadic](Falconer/Dyadic.lean): weighted tail integrability from shell
  estimates, `L¹/L∞` interpolation, `Lᵖ` summability, and density uniqueness
  from equality on bounded-continuous tests. The shell estimates and the test
  identity for the actual distance pushforward are not supplied here.
- [ConnectedCase](Falconer/ConnectedCase.lean): an unconditional positive-length
  result when the source contains a preconnected subset with two distinct points.

## Target and dependency order

Start with the **strict, Riemannian, compact-set** conclusion of
[the main argument](riem/main.md): for a compact set of Hausdorff dimension
strictly greater than \(d/2\), its intrinsic geodesic distance set has
positive Lebesgue measure. A coordinate-Euclidean distance is not a
substitute. The compact-set result uses a localized positive submeasure;
it does not require the global all-pairs result. The critical-dimension,
Finsler, pinned, and global claims are separate targets.

| Layer | What has to be provided | Manuscript location |
| --- | --- | --- |
| Metric and measure endpoint | Compactness and measurability of the distance image; a nonzero absolutely continuous pushforward carried there implies positive Lebesgue measure. Localization also needs a countable chart cover, Hausdorff dimension under locally bi-Lipschitz coordinates, and a Frostman measure of exponent \(d/2<s<\dim_H E\). | [Main, claim and final paragraph](riem/main.md) |
| Geometric preparation | Produce separated positive patches and the quantitative pair-filter input below. Count the coarse grid cells and control both orientations and discarded mass. In the smooth-patch branch split into transverse and tangent pairs, with a separate mixed-rank and oscillatory-integral argument for the latter. | [Main, §§1–3](riem/main.md), [plate removal](riem/plates.md), [radial bootstrap](geo_radial/radial.md) |
| Common phase | Construct the eikonal parameter on a larger normal box. Prove the phase-difference bound by \(D\), stationary values \(\pm D\), uniform nondegeneracy for the normalized phase, and the two-cap small-gradient bound. Prove uniform bi-Lipschitz control of \((\phi,\partial_\omega\phi)\). | [Transfer, §1](geo_eikonal/geodesic.md#1-a-single-parameter-for-both-endpoints) |
| Direction tests and masks | Regularize each law into dyadic classes, prove the conditional projection and centre-count bounds, then construct nested smooth angular masks. Track losses and derivatives with constants independent of depth. | [Transfer, §2](geo_eikonal/geodesic.md#2-direction-tests) |
| Shell and graph estimates | Prove expansion and inversion with uniform remainders (A), then B-coordinate graph pruning and row/column incidence bounds (B). Keep angular smoothing separate from bounded measurable spatial factors. | [Transfer, §§3–4](geo_eikonal/geodesic.md#3-curved-shell-conversion) |
| Descent and shell gain | Encode the positive and angular states, all six transition bounds, termination, potential payment and the two-profile outer recombination (E/F). The far transition must return to the genuine short distance. Reinsert the pair filter without losing the resulting positive exponent. | [Transfer, §§5–6](geo_eikonal/geodesic.md#5-recursion-and-return-to-the-same-distance) |
| Analytic limit | Construct the weighted pushforward and prove the bandpass result below. Remove the weight only on a separated bounded range where it is bounded above and away from zero. Besov regularity and pointwise Fourier decay need their own verified estimates. | [Transfer, §6](geo_eikonal/geodesic.md#6-payment-and-the-original-two-endpoints), [Main, §1](riem/main.md), [BIY Lemma 12.4](https://arxiv.org/pdf/2611.14867v1#page=100) |

## Interfaces to keep explicit

**Prepared-pair input.** Fix \(R=2^N\), probabilities on two separated
compact patches, and a positive-product-mass Borel relation \(\Gamma\).
Specify the quantifier order on the cutoff losses. For each sufficiently
large \(N\), the rectangle filter \(\Gamma_N\) is constant in the
partitioned endpoint on at most \(R^\xi\) cells; the sections in the other
endpoint need not be cells. Require the symmetric-difference mass with
\(\Gamma\) and the mass of \(\Gamma_N\setminus G_N\) to be \(O(R^{-c})\)
for some single \(c>0\). For almost every pin in **each** orientation,
require the corresponding unnormalized \(G_N\) fibre direction law to
satisfy the \(O(R^\sigma r^{d/2})\) cap bound at all
\(R^{-1}\le r\le1\). This does not follow just from the Euclidean
positive-distance theorem. The radial step invokes the straight-tube
incidence theorem of [Ren, Theorem 1.8](https://arxiv.org/pdf/2309.04097#page=4)
after linearization on the contact interval, not on an entire curved ray.

**Fourier-to-density input.** For a fixed finite measure \(\lambda\) and
approximants \(\tau_N\), prove both
\(\|\lambda-\tau_N\|_{\mathrm{TV}}\lesssim 2^{-eN}\)
and
\(\int_{2^{N-1}\le |r|\le 2^{N+1}}
|\widehat{\tau_N}(r)|^2\,dr\lesssim 2^{-\gamma N}\).
Use a smooth frequency partition whose \(N\)th multiplier is supported
inside the verified shell. The convolution of the error with this
bandpass has \(L^1\) norm \(O(2^{-eN})\) and \(L^\infty\) norm
\(O(2^{(1-e)N})\). For \(1<p\le2\) with \(1-1/p<e\) the error's
\(L^p\) norm therefore decays. For the approximant, use the shell \(L^2\)
estimate on each bounded interval. Summing in local \(L^p\) and
identifying the limit against test functions yields local absolute
continuity. Compact support gives a global density. This convergence
statement still needs the construction of the \(\tau_N\); neither the
TV bound nor the shell bound follows from the measure endpoint.

## Distinct later targets

- [The critical argument](riem/critical.md) uses a different angular exponent,
  a triangular-frequency majorant and comparison of nested positive
  measures. Its conclusion at equality is Hausdorff dimension one, **not**
  positive Lebesgue measure. It does not follow by taking a limit of the
  strict case.
- [The long-branch argument](riem/long-branches.md) needs a distinct
  long nonconjugate branch construction. The recursive oscillatory
  estimates within each endpoint patch still use short distance.
- [The smooth global argument](riem/smooth-global.md) treats conjugate
  branches using mixed rank, approximation and coherent finite selection.
  It also uses a separate polynomial sign-pattern estimate. Neither global
  argument is needed for the compact-set local reduction.
