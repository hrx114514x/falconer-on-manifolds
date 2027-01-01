# Lean formalization: local Falconer argument

## Final checked endpoint (31 December 2026 UTC)

The Lean 4.19.0 / mathlib 4.19.0 build and standard-axiom audit of the final
proof checkpoint passed for 10,346 theorem declarations. The canonical
compact Riemannian positive-length endpoint is
[`Falconer.intrinsic_falconer_actual_finrank`](Falconer/ActualIntrinsicFalconerFinal.lean).

For finite-dimensional real inner-product model space of dimension d ≥ 2,
a connected second-countable Hausdorff charted manifold with the explicit
smooth positive symmetric chart-metric and tangent-pullback hypotheses of
the declaration is equipped with the actual intrinsic path-infimum metric.
Every compact set K with Hausdorff dimension strictly greater than d/2
has a pair-distance image of positive Lebesgue measure. The endpoint has
no additional prepared-pair, Ren, stationary-phase, shell-energy or
absolute-continuity hypothesis. Its reported transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

**Scope:** This is a successful Lean check of that exact formal statement,
not independent mathematical acceptance or a check of every claim in the
manuscript. Finsler, pinned, Besov/Fourier-decay and arbitrary-product
distance-measure conclusions are not asserted here. Independent review
should check that the explicit chart-metric, tangent pullback and admitted
path hypotheses faithfully cover the intended textbook Riemannian theorem.

## Reproduce and review

Use Lean 4.19.0 and the pinned mathlib v4.19.0 dependency. The original
proof patch is based on Git commit `6ce1a3de740b0ff88590d20d8f9921e4152f835a`
and its SHA-256 is
`259cd9bc450a34c155bd4bb1bc134f0f296203af6f771a2c04303be2e57c9f1b`.
This review copy changes documentation only, not Lean proof sources.

From a clean checkout of that base, apply the chosen cumulative patch
after `git apply --check` succeeds. Then run:

```sh
lake exe cache get
./scripts/check-lean.sh
cat > ReviewEndpoint.lean <<'EOF'
import Falconer.ActualIntrinsicFalconerFinal
#check @Falconer.intrinsic_falconer_actual_finrank
#print axioms Falconer.intrinsic_falconer_actual_finrank
EOF
lake env lean ReviewEndpoint.lean
```

For a further kernel replay, build the version-matched
[lean4checker v4.19.0](https://github.com/leanprover/lean4checker/tree/v4.19.0)
and run `lake env /path/to/lean4checker --fresh Falconer.ActualIntrinsicFalconerFinal`.
This is a suggested additional check, not a reported completed check; it
replays declarations using Lean's own kernel, not a different checker.
A separate mathematical review should compare the exact statement and
definitions with textbook Riemannian structures, including the path
class and chart-to-tangent metric interface.

## Historical development notes

The sections below are chronological checkpoints, with their then-current
limitations; statements that the final endpoint was still unresolved are
historical, not the current status.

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

- [ActualGraphRouting](Falconer/ActualGraphRouting.lean) classifies
  each whole cell-cap edge exactly once into null incidence,
  radial rejection, first angular rejection, second angular rejection
  or retained. Equality at the threshold is retained. The actual
  weighted null incidence cancels the four-factor complex integral,
  including with extra radial/angle holding parameters, and the
  retained classification agrees with the genuine phase/gradient
  adjacency condition. The discrete routing never becomes an
  indicator differentiated in an oscillatory integral.
- [ActualBScaleBudget](Falconer/ActualBScaleBudget.lean) proves both
  branches of the capped angular aperture, the physical drift,
  normalized slope costs and common contraction $C R^{-26\sigma}$,
  including the half-threshold radial case. Arbitrary polynomial
  counts and mass losses are absorbed by fixed sufficiently high
  integration order on the rejected side only.
- [ActualRejectedAngularDrift](Falconer/ActualRejectedAngularDrift.lean)
  and [ActualRejectedRadialDrift](Falconer/ActualRejectedRadialDrift.lean)
  use a spatial mean-value bound on the actual phase difference and
  mixed derivative, not the two independent phase jets. They prove
  the center-to-actual drift with one physical parent separation
  factor, fixed signed axis margin, true scalar slice derivative
  and all positive-order normalized slope jet bounds, and exact
  paired radial center-sum floor.
  [ActualGraphRejectionIntegral](Falconer/ActualGraphRejectionIntegral.lean)
  gives the actual radial slice integration with a fixed smooth
  compact shell cutoff, automatic derivative endpoints and joint
  integrability of bounded measurable held factors. The angular
  bound permits the radial frequency to vary on the shell without
  changing the signed axis. [ActualGraphCapAmplitude](Falconer/ActualGraphCapAmplitude.lean)
  and [ActualGraphCapRejection](Falconer/ActualGraphCapRejection.lean)
  supply genuine gnomonic density, cap cutoff and complex endpoint
  symbol derivative budgets at the single angular scale; cap
  support strictly inside the slice gives zero on endpoint
  neighborhoods. This yields the corresponding rejected angular
  box estimate with explicit signed-slope and joint-integrability
  hypotheses.
- [ActualRetainedEnergy](Falconer/ActualRetainedEnergy.lean)
  instantiates the retained degree bound using the candidate's own
  non-null incidence witness and the smaller swapped endpoint
  degree, and uses the nonnegative cap partition to one before
  maximum child energy. The normalization exponent is exact
  including the four child weights, row count and radial ratio.
  [ActualGraphEnergyAssembly](Falconer/ActualGraphEnergyAssembly.lean)
  combines the normalized retained energy and one arbitrary-power
  discarded label loss. No count of caps enters the main bound.
  The full specialized (B) still needs the exact measure transport
  from selected spherical caps into these angular boxes and the
  actual prepared direction-test and count hypotheses.
- [ActualShellGeometryWord](Falconer/ActualShellGeometryWord.lean)
  identifies the same actual jointly smooth inverse coefficients
  in the fixed angular coordinate after translating the moving
  stationary center; replaces their support with the common finite
  word table, proves the exact original Leibniz identity, and
  transports the true positive sphere cutoff and chart density.
  Explicit measurable Hilbert-product embeddings have dimension
  2d. The cap/density/word/normalized-distance power coefficient on
  a separated compact rescaled collar is extended exactly and
  Fourier-separated with a uniform multiplier bound. This is the
  actual geometric coefficient specialization of (A); the final
  finite-list recombination with the original measures, phase
  and normalization still needs to be joined to the shell theorem.

- [ActualFrameSphereInverse](Falconer/ActualFrameSphereInverse.lean)
  gives the actual positive-frame sphere inverse insertion with the
  original angular words, including exact equality on the entire
  cap, inactive frame zero integrals, and finite frame recombination
  under the same critical graph. The compact Schwartz bump is only
  a proof device, not another selector.
- [ActualRescaledShellCoefficient](Falconer/ActualRescaledShellCoefficient.lean)
  proves the separated rescaled parameter map smooth even at zero
  cell scale, the exact second endpoint identity, positive normalized
  distance ratio and its smooth real powers on the separated region;
  geometric coefficients are extended by zero only after a smooth
  cutoff. The genuine compact coefficient has smooth angular and
  jointly continuous, uniformly bounded normalized Fourier multipliers.
  [ActualWordProductBudget](Falconer/ActualWordProductBudget.lean)
  proves the exact ordered Leibniz word expansion, total word length
  at both endpoints at most 2j, normalized individual derivative
  budgets, exact smooth-coefficient separation and conjugation of the
  entire complex second factor.
- [ActualEmbeddedShellPairing](Falconer/ActualEmbeddedShellPairing.lean)
  gives exact joint angular/spatial weighted Fourier separation for
  two arbitrary measurable endpoint embeddings and bounded endpoint
  factors. [ActualWeightedFourierEnergy](Falconer/ActualWeightedFourierEnergy.lean)
  obtains the squared finite separation-measure mass factor and
  the precise independent-angle product energy of the modulated
  endpoints, including measurable joint kernels and true finite
  measure integrability. [ActualSeparatedDerivativeAssembly](Falconer/ActualSeparatedDerivativeAssembly.lean)
  combines the actual compact geometric pair integrals after the
  derivative budgets have been normalized, without differentiating
  either endpoint mask. The finite derivative list uses an explicit
  cardinal-squared bound and the same positive Fourier measure.
- [ShellPhysicalRadial](Falconer/ShellPhysicalRadial.lean)
  proves the exact physical distance and radial scaling split,
  the actual normalized finite-product-measure error bound and
  arbitrary radial squared error gain $R^{-T}$ from pointwise
  contraction, including model cell mass and shell length losses.
  [ActualPhysicalShellAssembly](Falconer/ActualPhysicalShellAssembly.lean)
  assembles the radial weighted main squared energy and a single
  residual with the proper physical shell normalization and the
  cutoff majorizing one on the shell. The fully specialized (A)
  theorem still requires joining these interfaces to the actual
  frame partition and normalized derivative families for each
  selected separated cell with uniform geometric support.
- [ShiftedIntrinsicCollars](Falconer/ShiftedIntrinsicCollars.lean)
  removes the artificial centered-chart premise from the intrinsic
  metric topology and dimension construction. It uses the original
  chart centered at its actual coordinate, with a genuine shifted
  first-exit margin, chart lift and local comparison, and shifted
  phase calibration and signed-ray infimum. Smooth positive tangent
  metric and chart pullback assumptions remain explicit.

- [CenteredChartSchwartz](Falconer/CenteredChartSchwartz.lean)
  constructs a compact centered-chart Schwartz symbol with a separate
  fixed-support plateau containing the entire actual cap pullback, not
  just its critical point. Every local jet agrees with the original
  complex angular amplitude and the uniform amplitude/derivative scale
  is retained. [JointDistanceInverse](Falconer/JointDistanceInverse.lean)
  identifies the actual joint parameter derivative table exactly with
  its frozen fiber table; its normalized inverse coefficients extend
  smoothly and compactly, with the correct leading unit and order 2j.
  [UniformDistanceInverseWords](Falconer/UniformDistanceInverseWords.lean)
  proves uniform finite angular jet bounds of precisely those inverse
  Schwartz operators.
- [ActualDistanceInverseInsertion](Falconer/ActualDistanceInverseInsertion.lean)
  proves the actual centered positive-cap change of variables and
  exact weighted antidiagonal cancellation; it also constructs a
  sphere representative matching on the gnomonic chart without
  requiring a smooth global ambient extension. With the positive
  Gaussian coefficients and uniform error from
  [ActualDistanceGaussianBudget](Falconer/ActualDistanceGaussianBudget.lean),
  [ActualDistanceInverseGaussian](Falconer/ActualDistanceInverseGaussian.lean)
  obtains the finite normalized inverse insertion error without an
  independent cancellation or expansion premise.
  [ActualCenteredInverseError](Falconer/ActualCenteredInverseError.lean)
  specializes this to the genuine smooth forward/inverse chart,
  compact parameter family, positive critical ratio, actual cutoff,
  density and inverse word coefficients. The resulting normalized
  error is bounded by $C A (W^2/\lambda)^{j+1} W^{n+2}$ for input
  centered Schwartz jets through $4(j+1)+n+1$, $\lambda=f h$,
  $W^2/\lambda\le1$, and with no division by the parameter weight.
  The full shell Fourier recombination, sum over physical cells, and
  comparison with the original distance measure remain open.
- [ActualSpatialFourierBudget](Falconer/ActualSpatialFourierBudget.lean)
  proves the actual compact smooth spatial representative of angular
  derivatives, uniform derivative bounds for the normalized Fourier
  multiplier from mixed jets, and exact separated weighted inversion.
  Endpoint masks are not differentiated. [ProductLatticeWeight](Falconer/ProductLatticeWeight.lean)
  supplies a summable product lattice weight with exact endpoint
  splitting, independent of the continuous radial separation proof.
- [IntrinsicCollarConstruction](Falconer/IntrinsicCollarConstruction.lean)
  derives uniform positive quadratic speed bounds from the genuine
  positive tangent metric and continuous chart pullback. The earlier
  centered-chart version is superseded by the arbitrary-center
  shifted-chart construction above.

- [ActualPositiveCapExpansion](Falconer/ActualPositiveCapExpansion.lean)
  gives the actual **positive-only** cap expansion in distance frequency,
  with separate uniform amplitude and jet budgets and exact parameter
  weight factorization, including zero weights. Neither the negative cap
  nor the remote contribution is treated as part of this selector.
  [ActualInverseWordExtension](Falconer/ActualInverseWordExtension.lean)
  extends smooth finite inverse-word families by a compact parameter
  cutoff, preserves their order, local equality and frozen Schwartz action,
  and proves uniform jet bounds for fixed finite order.
  [ActualInverseChartWords](Falconer/ActualInverseChartWords.lean)
  reads the distance-normalized frozen differential word series from the
  actual smooth forward and inverse centered angular chart, identifies
  its positive scalar leading density and exact evaluation on Schwartz
  symbols, and proves the plateau-weighted low-order cancellation. The exact
  [ActualInverseRemainder](Falconer/ActualInverseRemainder.lean) finite
  inverse-insertion cancellation and positive Gaussian fiber remainder
  control shell losses once the requisite coefficient bounds and geometric
  identifications hold. The full shell separation and summation remain open.
- [IntrinsicMetricTopology](Falconer/IntrinsicMetricTopology.lean)
  constructs the actual intrinsic path metric from a covering family of
  controlled metric collars on a connected manifold, proving path existence,
  separation, compatibility with the original topology and local Hausdorff
  dimension comparison. Producing that cover from an arbitrary smooth
  Riemannian structure and calibrating the manifold distance still need proof.
- [ActualConditionalProjection](Falconer/ActualConditionalProjection.lean)
  proves the projected pair event bound by squared sinc, exact triangular
  Fourier energy and the scaled reciprocal-frequency estimate; the
  conditional frequency ball-mass and spatial Fourier smoothing reductions
  have the required geometric-sum exponent. The direction law cap-mass and
  spatial Fourier smoothing hypotheses are not yet discharged.

- [ActualNearWholeExpansion](Falconer/ActualNearWholeExpansion.lean)
  now proves a uniform **actual whole-sphere two-sign finite stationary
  expansion**, with a finite parameter partition, genuine translated
  inverse angular charts, one common positive critical value $h$ on the
  compact parameter family, uniform upper/lower positive bounds for $h$,
  zero contributions outside each parameter support and the full absolute
  remainder $C r^{-n/2-J'} W^{2J'+n+3}$ in positive chord frequency
  $r\ge1$ (here $n=d-1$, $J'$ is the first omitted order).
  [ActualNearAmbientJets](Falconer/ActualNearAmbientJets.lean) carries
  the supplied original ambient sphere jets through both actual caps;
  the negative cap uses the reflected complex symbol without conjugation.
  [ActualWholeSphereSplit](Falconer/ActualWholeSphereSplit.lean) and
  [ActualNearExpansionAssembly](Falconer/ActualNearExpansionAssembly.lean)
  supply exact finite partition identities and common remainder comparison
  for the near and previously verified remote integrals.
  [ActualPhysicalFrequency](Falconer/ActualPhysicalFrequency.lean) and
  [ActualNearDistancePolynomial](Falconer/ActualNearDistancePolynomial.lean)
  convert all actual finite Gaussian coefficients to the physical
  distance convention $D=P h$, $\lambda=rD$ on the separated region.
  Each sign has phase $e^{\pm i\lambda}$, with the order-$k$ coefficient
  multiplied by $h^{n/2+k}$, exactly, and a common distance-frequency
  remainder. This requires the explicit calibration equality $D=P h$
  and ambient symbol derivative bound; the complete inverse shell
  estimate (A) and final theorem do not follow merely from this expansion.
- [ActualUnweightedLeading](Falconer/ActualUnweightedLeading.lean) proves
  true unweighted inverse-chart density strictly positive and bounded
  below on compact collars, exact parameter cutoff factor on the
  larger target ball, factorization of all Gaussian words and finite
  traces including zero weights, and unweighted smooth inverse-word
  recurrence/cancellation. The strengthened
  [UniformMorseAngularSplit](Falconer/UniformMorseAngularSplit.lean)
  retains the genuine positive critical classification and exact
  $\chi(p)\beta(v)$ factorization on the full inverse collar.
  No division by the parameter weight is used. The one-sign selector and
  centered inverse insertion are treated above; the final shell Fourier
  recombination and error summation remain to be assembled.
- [IntrinsicPathConcat](Falconer/IntrinsicPathConcat.lean) constructs
  the actual half-time piecewise smooth join and proves exact additive
  length under quadratic tangent scaling, including repeated cut times.
  The intrinsic path infimum now satisfies the triangle inequality for
  nonempty path families without a supplied join premise. A metric-space
  instance preserving the original topology is constructed under explicit
  global path-existence, separation and topology-basis hypotheses.
  Actual first-exit length lower bound holds also for an endpoint outside
  the larger chart ball.
- [ActualDirectionalOccupancy](Falconer/ActualDirectionalOccupancy.lean)
  proves the dyadic two-cap aperture and profile exponent arithmetic,
  finite shell cap mass sum, diagonal-inclusive directional Markov loss,
  occupied count from mass ratios, forward angular fibre transfer and
  conditional rescaled Frostman loss. Model occupancy and direction-law
  Frostman hypotheses remain explicit; the second projection test and
  smooth mask construction still need proof.
- [ActualRemoteUniformDecay](Falconer/ActualRemoteUniformDecay.lean) now
  proves the uniform **actual whole remote sphere integral** estimate
  $C_J (W/(W+|r| |d|))^J$ for the normalized segment phase and the
  genuine weighted remote cutoff on a compact parameter family in
  dimension at least two. The coefficient is independent of the parameter,
  symbol, sign, frequency and scale $W\ge1$ under the explicit ambient
  symbol jet budget $\|D^i a\|\le W^i$ on the sphere through order $J$
  and the previously constructed common positive remote gradient floor.
  Integrability follows from continuity on the compact sphere. The
  finite-frame integral transport and exact angular density are in
  [ActualRemoteSphereIntegral](Falconer/ActualRemoteSphereIntegral.lean);
  [ActualRemoteAxisProduct](Falconer/ActualRemoteAxisProduct.lean) constructs
  unit-axis product Lebesgue coordinates with Euclidean transverse ball,
  large-box containment and small-support endpoint strips (including a
  zero-dimensional transverse factor).
  [ActualRemoteJetBudget](Falconer/ActualRemoteJetBudget.lean) preserves
  the scale-sharp symbol derivative budget and controls true phase jets
  by compactness. [ActualRemoteSphereDecay](Falconer/ActualRemoteSphereDecay.lean)
  joins these to actual signed-frequency repeated IBP, requiring phase
  smoothness only on the larger ball, with the zero-frequency branch
  handled directly. No oscillatory exponential is differentiated into
  the amplitude. This closes the remote analytic estimate with stated
  symbol hypotheses, not the full stationary expansion or (A).
- [ActualNearUniformBudget](Falconer/ActualNearUniformBudget.lean) proves
  actual inverse-fiber amplitude support in a fixed compact product,
  smooth joint zero extension and a uniform scale-sharp $CS^j B$
  derivative budget from the supplied original chart-symbol derivatives
  at transported points. The exact inverse determinant is discharged
  from the genuine smooth inverse collar.
- [ActualRetainedWitnessCount](Falconer/ActualRetainedWitnessCount.lean)
  controls disjoint occupied cells by enclosing mass, proves the exact
  finite parallel-test mean and Markov bound including the diagonal,
  uses the actual two-cap incidence to bound means, and connects
  anchored nonzero masks and positive incidence to the retained grid
  witness count. The direction-measure shell exponents, actual mask
  construction and graph energy sum remain open.
- [IntrinsicPathAlgebra](Falconer/IntrinsicPathAlgebra.lean) constructs the
  constant and reversed piecewise smooth intrinsic paths, including
  repeated breakpoints, and proves length preservation under sign-even
  tangent quadratic cost, path-infimum symmetry/nonnegativity for
  nonempty path families and diagonal zero. Triangle inequality is
  reduced to a path concatenation premise, now constructed above.
- [ActualRemotePartition](Falconer/ActualRemotePartition.lean) turns the
  genuine compact weighted remote angular support into finitely many
  fixed gnomonic frames and axes, with a positive slope on the **entire**
  larger closed parameter/angle product ball. Smooth product plateau
  cutoffs and telescoping weights sum to the remote amplitude exactly;
  localized support is strictly inside its own chart (radius $r/3$),
  even if the angle support is empty or disconnected. No reciprocal
  partition denominator is used. The actual sphere-measure and slice-IBP assembly is now above.
- [ActualNearCapExpansion](Falconer/ActualNearCapExpansion.lean) verifies
  exact full-sphere weighted positive and negative cap Gaussian integrals
  with opposite signed quadratic frequencies, no conjugation of the
  reflected symbol, a smooth compact target amplitude with genuine inverse
  determinant and exact zero extension, the actual zoom segment phase
  identity including collision, and the finite Gaussian directional-word
  expansion with explicit amplitude Fourier/jet remainder bound.
  [UniformMorseAngularSplit](Falconer/UniformMorseAngularSplit.lean) retains
  the smooth forward inverse collar needed for this amplitude density.
  The near chart jet budget, original ambient-symbol transfer and whole-sphere direct expansion are now above; inverse shell summation remains open.
- [IntrinsicLocalComparison](Falconer/IntrinsicLocalComparison.lean) proves
  lower Euclidean displacement bounds for every global intrinsic competitor,
  even those leaving the chart, by chart prefix and first exit. A genuine
  lifted straight segment gives the upper bound. Thus the scaled intrinsic
  path infimum is bounded between $m\|v-u\|$ and $B\|v-u\|$ on a ball with
  radius less than a third of the chart radius. For metrics normalized at
  the center the constants are $1/2$ and $2$. If the ambient metric equals
  the intrinsic path-length infimum, the restricted coordinate chart and
  its inverse are Lipschitz and preserve Hausdorff dimension. This last
  metric compatibility is explicit, not a construction of a metric instance.
- [ActualRetainedGrid](Falconer/ActualRetainedGrid.lean) constructs translated
  orthonormal cubic lattice centers and proves coordinate inverse Lipschitz
  control, injectivity and the actual shifted phase-box lattice cardinal
  bound $16^d(1+\tau/h)^d$. Exact dyadic parent count and same-parent diameter
  are valid also for negative lattice indices. The actual parallel-test
  witnesses, masks and graph summation still need assembly.
- [ActualRemoteDecay](Falconer/ActualRemoteDecay.lean) gives the direct
  fixed-box absolute integral bound, uniform signed frequency
  $C_J(W/(W+|r||d|))^J$ decay including zero frequency and collision, endpoint
  strips from strict support, local smooth extension of the phase derivative
  on a collar, and finite box summation. The fixed-box IBP is used in the actual sphere estimate above.
- [ActualShellInverseFamily](Falconer/ActualShellInverseFamily.lean) derives
  joint smoothness of the finite-word actual frozen Gaussian coefficient
  inverse recurrence, finite common word support and operator order at
  most $2j$. The leading weight need only be nonzero on the open collar.
  Under the supplied compact product cutoff support it gives a common
  fixed spatial support and one Fourier separation constant for all
  coefficient words at fixed derivative order. Shell rescaling and
  remainder estimates remain to be supplied.
- [TwoCapGradientGrowth](Falconer/TwoCapGradientGrowth.lean) proves the
  uniform linear angular gradient growth near the two genuine criticals,
  with bounded chart derivative and near-negative-identity Hessian on
  convex fixed caps and a flat tangent gap on the complement. This is
  valid at zero signed displacement. [ActualTwoCapScaling](Falconer/ActualTwoCapScaling.lean)
  differentiates the exact signed segment identity; the physical B-covector
  difference norm is the physical chord times the normalized gradient norm.
  [ActualTwoCapIncidence](Falconer/ActualTwoCapIncidence.lean) therefore
  verifies the two caps of chord radius $C\tau/\|x-y\|$ for distinct
  physical endpoints with angular difference at most $\tau$, including
  a specialization to the actual smooth coordinate metric phase.
  [ActualIntrinsicRay](Falconer/ActualIntrinsicRay.lean) proves short-ray
  containment by first exit, using unit speed and metric lower bound only
  inside the calibration ball, and constructs an actual local phase whose
  critical gap is the infimum over the global piecewise-C¹ manifold paths
  under the supplied tangent metric pullback. The signed segment identity
  transfers the normalized stationary value, including reversed and equal
  times. [ActualIntrinsicTwoCap](Falconer/ActualIntrinsicTwoCap.lean) combines
  both estimates for **one and the same** actual normalized phase and
  intrinsic path-length infimum, rather than independent witnesses. The
  metric/measure structure of the final theorem still needs instantiation.
- [ActualRetainedMixed](Falconer/ActualRetainedMixed.lean) derives compact
  mixed angular-spatial derivative bounds and physical same-parent drift
  $CR\delta$; combines them with the actual right-endpoint scalar-angular
  inverse bound 4 to give the retained graph degree estimate. The grid
  and parallel-test counts remain explicit. This is not the full (B).
- [ActualMorseAngularCutoff](Falconer/ActualMorseAngularCutoff.lean) constructs
  actual smooth compact positive-chart cutoff and its reflected negative
  cutoff, with parameter-weighted support in the genuine inverse compact
  image, zero outside parameter support, disjoint hemisphere vanishing,
  and exact local plateaux. The remote support of a compact weighted
  piece has uniform positive angular gradient floor with no division by
  the parameter weight. [UniformMorseAngularSplit](Falconer/UniformMorseAngularSplit.lean)
  assembles this for every piece of the actual finite parameter partition,
  retains exact Morse formula and compact inverse-target support for near
  terms, and takes one common positive gradient floor for the closures of
  all weighted remote supports over the full compact parameter family.
- [ActualMorseCoefficient](Falconer/ActualMorseCoefficient.lean) verifies
  joint smoothness of actual translated inverse fiber determinant and
  density, with nonsingularity derived from the genuine inverse equation;
  local exact weighted operator-word table evaluation and smooth freezing
  along the moving stationary graph. Explicit compact angular/spatial
  product cutoff support allows global smooth zero extension and uniform
  Fourier angular-word separation. The actual inverse recurrence and near/remote
  local integral estimates are now above; the full shell error and (A) remain open.

- [UniformFrameThresholds](Falconer/UniformFrameThresholds.lean): for a
  compact family of unit-displacement segments in a convex coordinate
  domain, the joint smooth flat-limit phase with radial invariance and
  oddness admits one uniform zoom threshold, finitely many independently
  fixed angular frames, and a positive critical point in an interior cap.
  The Hessian estimate on the entire closed cap can be made as small as
  any prescribed positive tolerance; the ambient sphere has exactly the
  positive point and its antipode, also at zero segment length.
  [FixedFrameMorseWitness](Falconer/FixedFrameMorseWitness.lean) gives
  a jointly smooth unique positive stationary branch and exact negative
  quadratic angular chart on a full open parameter collar, with a
  parameter-preserving inverse, compact image and smooth forward germ.
  The strict closed-ball Hessian bound extends to an open parameter
  collar by compactness. [UniformZoomMorse](Falconer/UniformZoomMorse.lean)
  assembles these collars from the uniform finite-frame classification,
  identifies local positive branches with the actual sphere maximum
  critical graph over the compact family, and supplies a finite smooth
  parameter partition compactly supported in the exact Morse collars.
  [ZoomRemoteGap](Falconer/ZoomRemoteGap.lean) proves uniform gradient
  nonvanishing on compact remote supports given the two angular plateaux,
  plus a unit slice direction attaining the actual tangent gradient norm.
  The actual angular cutoff construction and uniform remote estimate are now above;
  the full actual two-sign stationary expansion is above; inverse shell summation remains to be verified.
  [FixedFrameStationaryDistance](Falconer/FixedFrameStationaryDistance.lean)
  shows that a single genuine cap maximum is a stationary witness, gives
  the normalized value bounds $1-\eta$ and $1+\eta$, and transfers its
  positive value to the calibrated coordinate length infimum, including
  signed and zero displacement. This retains the same maximum, not a
  separately chosen phase. The metric calibration premises are explicit.
- [IntrinsicLengthBridge](Falconer/IntrinsicLengthBridge.lean) constructs
  concrete globally continuous, finite piecewise-C¹ manifold competitors
  with tangent-speed integrals. Every chart-contained prefix admits an
  exact coordinate reading, including repeated breakpoints; its scaled
  cost is bounded by the whole path length. A smooth coordinate path
  lifts to a one-piece global competitor with exact scale conversion.
  Given a metric pullback, unit calibration, exit margin and a contained
  signed-time unit-speed local ray (including reversed and equal times), the infimum over global piecewise-C¹ path lengths is
  the calibrated phase gap. This does not yet instantiate the intrinsic
  distance used in the final metric/measure theorem.
- [ActualRetainedGeometry](Falconer/ActualRetainedGeometry.lean) constructs
  the joint actual phase and angular Riesz covector, compares its spatial
  differential to the flat linear map uniformly on compact sets, gives
  the quantitative inverse bound 4 and physical phase-box diameter at
  most $8\tau$. This controls the actual scalar/angular inverse in (B),
  not the complete witness substitution, graph degree or recursion.
- [ActualShellBridge](Falconer/ActualShellBridge.lean) derives the joint
  smooth angular differential-word coefficient and uniform normalized
  spatial Fourier coefficient bound using compact spatial support and
  compact angular parameters. Actual inverse stationary coefficient
  construction with common support and full summation remains an input
  to (A).

- [FlowLocal](Falconer/FlowLocal.lean) closes the real local ODE
  construction on the pinned toolchain. Superposition on continuous paths
  is smooth in sup norm by compact-range derivative control; the implicit
  solution is smooth on a common open collar with one uniqueness
  neighborhood. Signed time rescaling, including zero, identifies
  the fixed-endpoint evaluation and gives its exact ODE derivative.
  [CoordinateSprayFlow](Falconer/CoordinateSprayFlow.lean) instantiates this
  for the concrete Christoffel field of a positive smooth coordinate
  metric. [MetricLocalExp](Falconer/MetricLocalExp.lean) constructs the
  normalized exponential, proves its zero section and initial velocity jet,
  and extends it while retaining the same jointly smooth signed spray
  family, with exact evaluation at both positive and negative scaled times.
  [MetricNormalRay](Falconer/MetricNormalRay.lean) converts a small admissible
  initial velocity into the physical unit normal parametrization and gives
  exact scale-back to the ambient chart.
  [MetricAmbientInverse](Falconer/MetricAmbientInverse.lean) derives the
  common inverse from the smooth positive inverse metric and bounds the
  admissible initial data uniformly over compact nonzero directions.
  [MetricInverseRayFamily](Falconer/MetricInverseRayFamily.lean) identifies
  the scaled inverse-chart target with the corresponding point on the
  actual jointly smooth unit-speed signed geodesic.
  [ActualMetricPhase](Falconer/ActualMetricPhase.lean) applies the Gauss
  first variation along affine lines through inverse data. This supplies the
  physical spatial covector and unit-angle footprint of the same actual
  signed phase. [MetricFootprintInjective](Falconer/MetricFootprintInjective.lean)
  proves uniform foot injectivity on sufficiently small balls by comparison
  with the identity at the flat scale.
- [CoordinatePhaseInfimum](Falconer/CoordinatePhaseInfimum.lean) verifies
  equality of the signed phase gap with a path-cost infimum over coordinate
  C¹ competitors, given same-ray endpoints and an exit margin. The ray
  itself is reparametrized to the unit interval, including reversed and
  coincident times. Competitors that leave and reenter the outer ball
  are bounded by their first-exit prefix.
  [ActualCriticalValue](Falconer/ActualCriticalValue.lean) derives the
  exit margin from normalized metric speed bounds, identifies the same
  foot at an angular critical point, and proves the absolute critical
  phase equals the C¹ coordinate path infimum for both endpoints in a
  common inner ball. [ActualAngularExtrema](Falconer/ActualAngularExtrema.lean)
  proves the signed extrema are actually attained on the unit sphere.
  The common inverse respects positive radial reparametrization and reversal;
  the sphere maximum is an ambient local maximum, so ordinary Fermat
  criticality applies. The global path-space bridge below now treats
  supplied metric pullbacks and calibrated paths; the final intrinsic
  distance instantiation remains separate. A single smooth inverse-time family
  now supplies all sufficiently small calibrated zooms; the zoom can be
  selected after estimating derivatives of that same family.
- [ActualZoomJets](Falconer/ActualZoomJets.lean) retains the smooth
  unscaled inverse time through zero coordinate zoom. Its full joint
  angular and spatial jets converge to the flat phase on compact collars.
  [NormalizedSegmentPhase](Falconer/NormalizedSegmentPhase.lean) factors
  the signed phase difference exactly as displacement times a jointly
  smooth integral, including zero displacement. [ZoomSegmentJets](Falconer/ZoomSegmentJets.lean)
  proves the flat comparison and uniform convergence of its fixed-order
  jets on compact segment parameters without assuming smooth distance.
  [AngularFlatSeparation](Falconer/AngularFlatSeparation.lean) quantifies
  the flat off-cap lower bound. [AngularHessianCap](Falconer/AngularHessianCap.lean)
  provides uniqueness and localization conditional on chart Hessian
  and gradient comparisons. [ZoomAngularGradient](Falconer/ZoomAngularGradient.lean)
  supplies the off-cap angular gradient lower bound on compact segment
  parameters. [GnomonicCapCoordinates](Falconer/GnomonicCapCoordinates.lean)
  verifies coverage of a hemisphere by a transverse frame onto the
  orthogonal hyperplane, small chord-to-coordinate radius, and the
  chart-to-ambient gradient comparison. [ZoomGnomonicHessian](Falconer/ZoomGnomonicHessian.lean)
  bounds the positive-cap Hessian's operator-norm error from −Id by
  1/2 on compact families of orthogonal frames. [StationaryBranch](Falconer/StationaryBranch.lean)
  constructs a smooth locally unique branch once a critical point with
  that Hessian bound is given. [ZoomStationaryValue](Falconer/ZoomStationaryValue.lean)
  relates an ambient angular critical value to coordinate path length,
  including zero segment displacement. These results do not yet assemble
  the global two-cap localization and smooth distance denominator.
- [ChartPiecewiseCalibration](Falconer/ChartPiecewiseCalibration.lean)
  combines a first exit in a partial chart with finite piecewise
  calibration. Only the prefix up to the coordinate sphere is needed;
  the rest of the path may reenter. [IntrinsicChartSpeed](Falconer/IntrinsicChartSpeed.lean)
  verifies inverse-chart tangent recovery and the exact positive scale
  for per-piece integrals and finite sums under a supplied metric
  pullback identity. The concrete global piecewise-C¹ path-space bridge is verified above
  under its explicit hypotheses; the final metric instantiation remains.
- [FrostmanFiniteTree](Falconer/FrostmanFiniteTree.lean) turns a strict
  Hausdorff dimension inequality into finite atomic approximants of one
  positive total mass at every depth of a supplied subdivision tree.
  The lower capacity bound uses one clipped fixed-scale Hausdorff outer
  measure, even when unrestricted Hausdorff measure is infinite. The
  allocation is carried by occupied cells and has exact sibling masses
  for disjoint cells. [FrostmanGridLevel](Falconer/FrostmanGridLevel.lean)
  uses half-open cubes so boundary points are assigned once and bounds the
  number of intersected level cells by $7^d$.
  [FrostmanCompactGrid](Falconer/FrostmanCompactGrid.lean) assembles the
  finite approximations, compact weak limit and ball estimates into a
  probability carried by a compact subset of finite real coordinate space
  with the product sup metric, for every nonnegative exponent strictly
  below its Hausdorff dimension. [FrostmanEuclidean](Falconer/FrostmanEuclidean.lean)
  transfers the result to the Euclidean metric, including the closed-ball
  estimate used by the measure endpoint.
- [MetricAngularFootprint](Falconer/MetricAngularFootprint.lean) transports
  the Gauss pairing back to the foot. It proves fixed-angle transverse
  orthogonality and derives the angular footprint given the inverse-time
  identity and spatial phase covector. A derivative-error bound suffices
  for the footprint to be injective on a convex foot set.
- [ForwardAngularCap](Falconer/ForwardAngularCap.lean) reduces angular cap
  masses to physical direction caps, at either endpoint, using only the
  corresponding local forward Lipschitz bound and the direction incidence
  identity. No global inverse of the direction map is needed.
- [RegularizedRadius](Falconer/RegularizedRadius.lean) and
  [RadialLength](Falconer/RadialLength.lean): for a classical radial chart
  satisfying radial Gauss and the speed identity, the smoothed radius gives
  the full metric-length lower bound for paths staying in the chart, including
  paths with visits to the center. [NormalFirstExit](Falconer/NormalFirstExit.lean)
  and [NormalBallMinimum](Falconer/NormalBallMinimum.lean) extend the lower
  bound to paths that leave and re-enter an inner ball, and to a real
  path-cost infimum realized by a radial competitor. Linking these to the
  manifold's actual admissible path space remains separate.
- [FlowPrimitive](Falconer/FlowPrimitive.lean) and
  [FlowPathEquation](Falconer/FlowPathEquation.lean): on the real continuous
  path space over the signed unit interval, the primitive has operator norm
  at most one. At zero scale, the residual has identity derivative in the
  path slot. A supplied smooth superposition gives a local family of exact
  integral-equation solutions, smooth at the parameter center; the primitive
  converts each integral solution into the rescaled ODE. The modules above
  supply the actual superposition and signed time consistency.
- [CoordinateMetricInverse](Falconer/CoordinateMetricInverse.lean),
  [CoordinateKoszul](Falconer/CoordinateKoszul.lean), and
  [KoszulGauss](Falconer/KoszulGauss.lean): finite-dimensional positive
  coordinate metrics have smooth positive inverse operators and smooth
  Christoffel fields. For jointly smooth families solving their coordinate
  spray, the squared speed is conserved and the velocity–variation pairing
  satisfies the scalar Gauss equation. The signed-time integral gives
  constant normal pairings, including nonzero initial pairings, and the
  radial affine law. [NormalAngularTransport](Falconer/NormalAngularTransport.lean)
  recovers the inverse signed-time covector and angular foot contraction from
  the endpoint identities. Constructing the spray flow on this toolchain,
  matching it with the common inverse chart, and proving local minimization
  remain separate steps.
- [LocalExponentialExtension](Falconer/LocalExponentialExtension.lean),
  [CompactRayPath](Falconer/CompactRayPath.lean),
  [CompactPartialJet](Falconer/CompactPartialJet.lean), and
  [CompactLocalInverse](Falconer/CompactLocalInverse.lean): a smooth
  bounded-input map extends a local coordinate exponential without changing
  its zero section or initial velocity derivative. Uniformly over a compact
  family the entire signed physical ray stays in the agreement ball, and the
  scaled normal chart recovers the original local exponential. On a smooth
  collar the flat identity forces uniform smallness of the spatial derivative
  error, yielding a joint inverse on a target ball of radius S/4 with preimages
  in the closed ball of radius S/2 and uniqueness in the open ball of radius S.
  The local exponential and positive smooth inverse metric are still inputs;
  this does not prove short-ray minimization or the eikonal identity.
- [MovingMetricNormal](Falconer/MovingMetricNormal.lean),
  [AmbientNormalChart](Falconer/AmbientNormalChart.lean),
  [UniformChosenInverse](Falconer/UniformChosenInverse.lean), and
  [CompactFiberJets](Falconer/CompactFiberJets.lean): given a smooth positive
  inverse metric field and a smooth coordinate exponential, the fixed
  ambient source represents every moving hyperplane using its orthogonal
  foot and signed time. The normal has metric length one; the scaled chart
  is the identity at zero scale, keeps the origin fixed, and is unchanged
  on reversing direction. Uniform fiber closeness gives a single jointly
  smooth inverse on a common open target with a strict preimage margin.
  A compact collar gives uniform convergence of all fixed finite fiber
  jets, including the first operator norm. These are conditional on the
  coordinate exponential and metric inputs and on supplying the working
  domains; they do not establish the actual Riemannian eikonal or distance.
- [AnnularPhaseGradient](Falconer/AnnularPhaseGradient.lean),
  [PhaseCoordinateInterface](Falconer/PhaseCoordinateInterface.lean),
  [FlatPhaseMap](Falconer/FlatPhaseMap.lean),
  [PhaseMixedVariation](Falconer/PhaseMixedVariation.lean), and
  [InverseChartJet](Falconer/InverseChartJet.lean): the radial extension at
  unit directions has an ambient tangent gradient, and its contraction is
  exactly the gnomonic-axis derivative at the center. The flat scalar–angular
  map has lower norm factor 1/2; spatial derivative error at most 1/4 gives
  inverse Lipschitz factor 4. A cap chord stays in the annulus, and the
  two-stage mean-value estimate gives both the spatial and angular factors
  in mixed variation. First inverse derivatives inherit a quantitative
  perturbation bound. The common actual normal-ray chart and its uniform
  low-order closeness to the flat map under rescaling remain geometric
  obligations; none of these estimates assumes they have been constructed.
- [SelectedAngularEdge](Falconer/SelectedAngularEdge.lean),
  [GnomonicAperture](Falconer/GnomonicAperture.lean), and
  [AngularAmplitudeProduct](Falconer/AngularAmplitudeProduct.lean):
  the selected angular chart alone is changed to a product box with
  one gnomonic density. A chordal cap of radius η ≤ 1/2 has coordinates
  of norm at most (8/7)η; the axis interval of radius 3η leaves both
  endpoints in neighborhoods of zero amplitude. The selected four-factor
  product has scaled jets given individual factor budgets. A conditional
  signed slice bound is uniform down to the shell's lower frequency; the
  other angle and radial factors are not differentiated. The actual signed
  phase derivative and uniform symbol jets on the enlarged domain are
  still inputs, not facts about the real geodesic phase proved here.
- [IntegratedEdgeKernel](Falconer/IntegratedEdgeKernel.lean),
  [SpatialPairing](Falconer/SpatialPairing.lean) and
  [WeightedKernel](Falconer/WeightedKernel.lean): pair-of-pairs Fubini
  transfers an already integrated oscillatory estimate at fixed four points
  to a product of four child transforms. The factor is exactly the product
  of four raw cell masses, even for null cells. The conjugated characters
  have the row-minus-column phase. Joint integrability follows from
  bounded measurable finite-support kernels, not spatial smoothness.
  On radial rejection the scalar perturbation need only hold where the
  angular multiplier is nonzero. The actual geodesic phase and uniform
  local symbol estimates are not constructed by this transfer.
- [IntegratedGraph](Falconer/IntegratedGraph.lean),
  [RejectedRadial](Falconer/RejectedRadial.lean) and
  [RawEdgeMass](Falconer/RawEdgeMass.lean): the (B) energy inequality under
  explicit per-edge error and retained degree inputs. The exact disjoint
  partition splits the transforms; the squared complex norm expands into
  retained and rejected coefficients. The retained bound sums the partition
  before child energies, and rejected coefficients are bounded *after*
  integration. Failed scalar tests yield a radial slice bound for either
  sign; failure routing has separate inactive, two angular and scalar
  branches. Summing errors proportional to four raw masses needs no
  quadruple count after the child normalizers cancel. Deriving each full
  product-integral error for the actual phase, establishing uniform geometry
  and prepared-symbol bounds, and obtaining the manuscript's exponents remain
  open in Lean.
- [ActiveIncidence](Falconer/ActiveIncidence.lean),
  [RetainedAdjacency](Falconer/RetainedAdjacency.lean) and
  [GraphEnergy](Falconer/GraphEnergy.lean): actual §4 condition (C).
  Positive weighted squared symbol mass supplies a cell–cap witness, while
  zero mass cancels the whole weighted transform by angular-first Fubini.
  Same-parent difference transfer and inverse phase coordinates are explicit
  geometric hypotheses. Fixing one endpoint yields the shifted scalar box
  at the other; swapping endpoints takes the minimum degree bound and
  symmetry supplies column bounds. Summing the angular weights before
  estimating cap-independent child profiles does not cost the number of caps.
  This does not yet construct the needed real phase or derive the full (B).
- [CapMixedDifference](Falconer/CapMixedDifference.lean),
  [GraphAffineJets](Falconer/GraphAffineJets.lean),
  [SignedGraphRejection](Falconer/SignedGraphRejection.lean), and
  [GraphSliceBudget](Falconer/GraphSliceBudget.lean): the angular jet
  difference retains the same-parent separation, as does its angular drift.
  A failed center norm test selects one signed orthonormal axis. A supplied
  uniform slope floor and angular budgets give rectangular rejection for
  either sign without a zeroth-order upper bound on the normalized slope.
  [RetainedPhaseBox](Falconer/RetainedPhaseBox.lean) supplies the shifted-box
  diameter and graph inverse-distance premise from derivative closeness.
  Instantiating all uniform geometry and amplitude hypotheses for actual
  cell-cap edge integrals, and concluding the full (B), remain open.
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
- [NormalizedSegmentOdd](Falconer/NormalizedSegmentOdd.lean) extends
  antipodal oddness of the actual normalized angular segment across
  zero separation and localizes a positive maximum to its preferred
  cap from quantitative C⁰ flat closeness; it does not yet give a
  global unique stationary pair or the full distance-phase derivative bounds.
- [OffCapAxisCover](Falconer/OffCapAxisCover.lean) produces a finite cover
  of a compact off-cap parameter set with one fixed signed direction
  per product neighborhood and a common positive derivative floor.
  [OffCapProductBump](Falconer/OffCapProductBump.lean) constructs the
  corresponding cutoff with a collar, while [OffCapPartition](Falconer/OffCapPartition.lean)
  sums the local integrals exactly and controls the norm by the sum of
  their bounds. [RemoteAngularBox](Falconer/RemoteAngularBox.lean) uses
  scalar IBP and product Fubini with either fixed derivative sign and
  frequency-independent phase jets, and [OffCapOrder](Falconer/OffCapOrder.lean)
  pays for stationary-phase normalization by a fixed number of extra
  scalar integrations. [ZoomAngularTangent](Falconer/ZoomAngularTangent.lean)
  proves exact radial invariance through collision and transfers a
  nonzero tangent angular gradient to a gnomonic chart axis.
  The complete product-box localization of the
  actual rescaled off-cap integral, with all uniform symbol budgets,
  is not yet proved here.
- [RieszHessian](Falconer/RieszHessian.lean) identifies real second
  differentials and fiber gradient derivatives as self-adjoint
  endomorphisms and converts the averaged Taylor form to their inner
  product. The actual critical branch still has to be recentered
  and instantiated in the common local Morse argument.
- [MorseChartJets](Falconer/MorseChartJets.lean) applies the composition
  and product bounds at each order separately. If a symbol costs `A^j`
  at order `j`, the transformed symbol with fixed chart and density
  factors still costs `A^j`, not the largest available-order scale.
  [MorseExtendedAmplitude](Falconer/MorseExtendedAmplitude.lean) packages
  this into one compactly supported smooth zero extension with a common
  constant up to the requested order. [MorseFourierBudget](Falconer/MorseFourierBudget.lean)
  then bounds the Fourier moment from the support volume and amplitude
  jets, and inserts that bound into the signed quadratic expansion.
  The actual parameter family's common compact inverse neighborhoods
  and uniform geometry bounds remain to be supplied.
- [MorseLeadingWeight](Falconer/MorseLeadingWeight.lean) proves smoothness
  of the inverse determinant density on nonsingular charts and a uniform
  positive floor for the leading coefficient on compact parameter pieces.
  The two signs have the same normalized Gaussian modulus. The actual
  gnomonic zoom Hessian estimate now provides arbitrary positive
  tolerance by shrinking the cap and zoom, as the square-root chart needs.
- [MorseMomentBridge](Falconer/MorseMomentBridge.lean),
  [MorseWordPullback](Falconer/MorseWordPullback.lean), and
  [DirectionalWordTable](Falconer/DirectionalWordTable.lean): the signed
  Gaussian multiplier coefficient is an exact sum of length-2j derivative
  words. Weighted pullback on an open inverse chart expands it in the
  original symbol with smooth table coefficients, including inverse-chart
  curvature. [FrozenMorseMoment](Falconer/FrozenMorseMoment.lean) identifies
  the resulting frozen operators on Schwartz symbols from local germ
  agreement, and [FrozenWordInverse](Falconer/FrozenWordInverse.lean) verifies
  inverse cancellation and the 2j order filtration. Constructing these
  inputs uniformly for the actual stationary branches, localizing the
  inverse operators, and deriving the full estimate (A) remain open.
- [MorseInverseCollar](Falconer/MorseInverseCollar.lean),
  [MorseTargetBump](Falconer/MorseTargetBump.lean), and
  [MorseTargetAmplitude](Falconer/MorseTargetAmplitude.lean): a joint
  parameter-preserving inverse restricts to a fixed product collar. A
  Gaussian target-space bump yields a compactly supported pulled-back
  cutoff and a fixed compact amplitude support with uniform angular jets.
  [MorseRemoteGap](Falconer/MorseRemoteGap.lean) obtains a gradient floor
  if the two supplied plateaus cover all critical points.
  [GnomonicCapExpansion](Falconer/GnomonicCapExpansion.lean) checks the
  real sphere measure cap expansion with exact signed word coefficients
  and derivative-based remainder; [MorseCapSplit](Falconer/MorseCapSplit.lean)
  combines two cap errors and a remote error. Instantiating these inputs
  on a finite actual critical-branch cover and the full (A) remain open.
- [ZoomMorseWitness](Falconer/ZoomMorseWitness.lean) constructs a local
  jointly smooth positive Morse collar for the actual zoomed phase at
  an admitted stationary point, using local recentering and a strict
  convex-cap Hessian budget. [GnomonicCriticalWitness](Falconer/GnomonicCriticalWitness.lean)
  obtains a positive stationary witness from compact-sphere maximization
  and the flat C⁰ comparison. [ReflectedMorseCap](Falconer/ReflectedMorseCap.lean)
  changes only the angular sign and reuses the same chart density and
  inverse; the reflected symbol is not conjugated.
  [MorseParameterCover](Falconer/MorseParameterCover.lean) supplies compact
  chart-local smooth parameter weights. A complete uniform two-cap
  expansion with the actual off-cap decay and shell estimate remains open.
- [FixedDirectionCover](Falconer/FixedDirectionCover.lean) gives finitely
  many fixed tangent frames with open directional patches and compact
  Hessian control in each fixed frame.
  [TangentChordGap](Falconer/TangentChordGap.lean) proves direct angular
  nonstationarity on the chordal complement, including its boundary.
  [AngularStationarityBridge](Falconer/AngularStationarityBridge.lean)
  identifies coordinate criticality with the actual ambient gradient.
  [ZoomTwoCriticalGraphs](Falconer/ZoomTwoCriticalGraphs.lean) classifies
  all critical points as a supplied unique positive chart root and its
  antipode under the uniform flat error and cap fit. Positive roots
  agree on overlaps. [FixedFrameZoom](Falconer/FixedFrameZoom.lean)
  obtains actual flat comparison and a positive witness for independently
  varying angle and displacement direction, including collision. Full
  uniform stationary phase, the shell bounds and main theorem remain open.
- [RecenterMorse](Falconer/RecenterMorse.lean) translates the first and
  second fiber derivatives along a supplied smooth critical branch and
  constructs a Morse chart from the centered scalar family and its
  center Hessian. The actual zoom family still needs a common critical
  branch cover, plus inverse and cutoff controls on the enlarged sets.
- [LocalSmoothCutoff](Falconer/LocalSmoothCutoff.lean) extends a locally
  smooth germ by a bump on its open domain without making a global
  assertion about the original phase or inverse.
- [SegmentHessianTaylor](Falconer/SegmentHessianTaylor.lean) establishes
  the exact segment Taylor representation at a critical point, including
  the factor 1/2, symmetry, and perturbation control for the averaged Hessian.
  [LocalOperatorSquare](Falconer/LocalOperatorSquare.lean) constructs a smooth
  local operator square root near the identity and proves self-adjointness
  by uniqueness. [DefiniteMorseLocal](Falconer/DefiniteMorseLocal.lean)
  combines this with a parameter-preserving fiber inverse to obtain an
  exact local quadratic normal form for a supplied symmetric averaged
  operator close to the identity.
- [DefiniteMorseIntegral](Falconer/DefiniteMorseIntegral.lean) transports
  the quadratic expansion through a supplied inverse chart.
  [GnomonicMorseIntegral](Falconer/GnomonicMorseIntegral.lean) includes the
  nonzero inverse determinant and the actual angular gnomonic density,
  with signed half-frequency and leading value at the origin.
  [SmoothMorseExtension](Falconer/SmoothMorseExtension.lean) extends an
  amplitude that vanishes outside a compact subset of the open chart.
  These steps do not yet instantiate one family of actual critical
  angular charts or establish the uniform transformed jet budgets for (A).
- [GaussianScale](Falconer/GaussianScale.lean) makes the exact Gaussian
  prefactor norm and the explicit frequency power in the quadratic
  remainder available for both signs. This is still a fixed quadratic
  integral, not a variable-phase stationary expansion.
- [CompactSchwartzAmplitude](Falconer/CompactSchwartzAmplitude.lean)
  gives actual compact smooth coefficients as Schwartz amplitudes and a
  shared frequency-uniform bound from common spatial L¹ jet budgets.
  [ConjugatedFourierPair](Falconer/ConjugatedFourierPair.lean) fixes the
  second endpoint's modulation sign under conjugation and proves scalar
  Fubini over frequency and angle; bounded joint measurable profiles give
  the required integrability. [JointFourierCoefficient](Falconer/JointFourierCoefficient.lean)
  gives joint parameter-frequency continuity from fixed compact support.
  [SeparatedAngularL2](Falconer/SeparatedAngularL2.lean)
  combines angular Cauchy–Schwarz with the finite-frequency-measure radial
  L² average, costing the squared frequency mass and bounded coefficient
  factor. These are coefficient-separation tools for (A), not verification
  of the actual inverse stationary-phase coefficients or of (A) itself.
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
  [AngularSlice](Falconer/AngularSlice.lean) converts a failed center test
  into a signed lower bound on an enlarged convex slice box given the
  mixed derivative budgets; the gnomonic axis has exactly the prescribed
  tangent at zero. [ConeDensity](Falconer/ConeDensity.lean) computes axial
  cone volume by Haar scaling and Tonelli. [GnomonicMeasure](Falconer/GnomonicMeasure.lean)
  identifies the full open-hemisphere chart pullback of Mathlib’s sphere
  measure, with density (1+‖z‖²)^(−d/2), and supplies its complex-amplitude
  integration formula and bounded local jets. The actual phase’s mixed
  derivative budgets remain open. [ReciprocalIBPJets](Falconer/ReciprocalIBPJets.lean)
  controls reciprocal jets without an upper bound on the phase derivative.
  [IBPAmplitudeJets](Falconer/IBPAmplitudeJets.lean) constructs all the
  successive endpoint-vanishing amplitudes and tracks their jet costs.
  [RejectedAngularSlice](Falconer/RejectedAngularSlice.lean) then proves
  arbitrary-order (W/(|r|τ))^J decay on a whole angular box, conditional on
  the slice mixed phase-jet, amplitude, and localization hypotheses.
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
strictly greater than $d/2$, its intrinsic geodesic distance set has
positive Lebesgue measure. A coordinate-Euclidean distance is not a
substitute. The compact-set result uses a localized positive submeasure;
it does not require the global all-pairs result. The critical-dimension,
Finsler, pinned, and global claims are separate targets.

| Layer | What has to be provided | Manuscript location |
| --- | --- | --- |
| Metric and measure endpoint | Compactness and measurability of the distance image; a nonzero absolutely continuous pushforward carried there implies positive Lebesgue measure. Localization also needs a countable chart cover, Hausdorff dimension under locally bi-Lipschitz coordinates, and a Frostman measure of exponent $d/2<s<\dim_H E$. | [Main, claim and final paragraph](riem/main.md) |
| Geometric preparation | Produce separated positive patches and the quantitative pair-filter input below. Count the coarse grid cells and control both orientations and discarded mass. In the smooth-patch branch split into transverse and tangent pairs, with a separate mixed-rank and oscillatory-integral argument for the latter. | [Main, §§1–3](riem/main.md), [plate removal](riem/plates.md), [radial bootstrap](geo_radial/radial.md) |
| Common phase | Construct the eikonal parameter on a larger normal box. Prove the phase-difference bound by $D$, stationary values $\pm D$, uniform nondegeneracy for the normalized phase, and the two-cap small-gradient bound. Prove uniform bi-Lipschitz control of $(\phi,\partial_\omega\phi)$. | [Transfer, §1](geo_eikonal/geodesic.md#1-a-single-parameter-for-both-endpoints) |
| Direction tests and masks | Regularize each law into dyadic classes, prove the conditional projection and centre-count bounds, then construct nested smooth angular masks. Track losses and derivatives with constants independent of depth. | [Transfer, §2](geo_eikonal/geodesic.md#2-direction-tests) |
| Shell and graph estimates | Prove expansion and inversion with uniform remainders (A), then B-coordinate graph pruning and row/column incidence bounds (B). Keep angular smoothing separate from bounded measurable spatial factors. | [Transfer, §§3–4](geo_eikonal/geodesic.md#3-curved-shell-conversion) |
| Descent and shell gain | Encode the positive and angular states, all six transition bounds, termination, potential payment and the two-profile outer recombination (E/F). The far transition must return to the genuine short distance. Reinsert the pair filter without losing the resulting positive exponent. | [Transfer, §§5–6](geo_eikonal/geodesic.md#5-recursion-and-return-to-the-same-distance) |
| Analytic limit | Construct the weighted pushforward and prove the bandpass result below. Remove the weight only on a separated bounded range where it is bounded above and away from zero. Besov regularity and pointwise Fourier decay need their own verified estimates. | [Transfer, §6](geo_eikonal/geodesic.md#6-payment-and-the-original-two-endpoints), [Main, §1](riem/main.md), [BIY Lemma 12.4](https://arxiv.org/pdf/2611.14867v1#page=100) |

## Interfaces to keep explicit

**Prepared-pair input.** Fix $R=2^N$, probabilities on two separated
compact patches, and a positive-product-mass Borel relation $\Gamma$.
Specify the quantifier order on the cutoff losses. For each sufficiently
large $N$, the rectangle filter $\Gamma_N$ is constant in the
partitioned endpoint on at most $R^\xi$ cells; the sections in the other
endpoint need not be cells. Require the symmetric-difference mass with
$\Gamma$ and the mass of $\Gamma_N\setminus G_N$ to be $O(R^{-c})$
for some single $c>0$. For almost every pin in **each** orientation,
require the corresponding unnormalized $G_N$ fibre direction law to
satisfy the $O(R^\sigma r^{d/2})$ cap bound at all
$R^{-1}\le r\le1$. This does not follow just from the Euclidean
positive-distance theorem. The radial step invokes the straight-tube
incidence theorem of [Ren, Theorem 1.8](https://arxiv.org/pdf/2309.04097#page=4)
after linearization on the contact interval, not on an entire curved ray.

**Fourier-to-density input.** For a fixed finite measure $\lambda$ and
approximants $\tau_N$, prove both
$\|\lambda-\tau_N\|_{\mathrm{TV}}\lesssim 2^{-eN}$
and
$\int_{2^{N-1}\le |r|\le 2^{N+1}}
|\widehat{\tau_N}(r)|^2\,dr\lesssim 2^{-\gamma N}$.
Use a smooth frequency partition whose $N$th multiplier is supported
inside the verified shell. The convolution of the error with this
bandpass has $L^1$ norm $O(2^{-eN})$ and $L^\infty$ norm
$O(2^{(1-e)N})$. For $1<p\le2$ with $1-1/p<e$ the error's
$L^p$ norm therefore decays. For the approximant, use the shell $L^2$
estimate on each bounded interval. Summing in local $L^p$ and
identifying the limit against test functions yields local absolute
continuity. Compact support gives a global density. This convergence
statement still needs the construction of the $\tau_N$; neither the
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

## Positive-measure recursion: additional checked components

The positive low-band cutoff now has an actual fixed smooth nonnegative
majorant and a squared-sinc collision kernel. Its energy bound uses the
unshifted collision of the same finite distance law with a scale-independent
constant. Tested positive restrictions are dominated by the original law.
For the suffix case, half-open floor bins, translated-bin comparisons and
Cauchy–Schwarz give cross-law collision bounds; the same projected endpoint
law can be integrated over the actual pair of first endpoints. These use
explicit linearization and translation bounds, rather than assuming the
translated collision is unshifted.

The descriptor block union, clipped inner margins, canonical tie anchor,
nested descriptors, finite depth minimum and Lipschitz potential now have
checked implementations. Suffix, high and direct profile payments and
counting bounds are conditional on the corresponding admissible charges.
The actual radial shell bump yields arbitrary-order inverse-frequency decay,
including either sign and unbalanced distances. The resulting weighted
cross-collision bound is checked for actual finite distance pushforwards.
Near lattice degrees, per-step exponent accounting and outer far
normalization are also checked.

These are components of the recursion, not a proof of all six analytic
transitions. Prepared-pair geometry, uniform phase/stationary-phase estimates,
actual transition selection and charge maps, common positive mask nesting,
scale-normalized recombination and the final density endpoint must still
be composed and discharged for the manifold problem.

## Curved direction masks and original-fibre deletion

The direction tests now use an explicit width gap at consecutive levels.
A fixed occupied-centre family and a fixed full conditional pair measure
are preserved under the angular buffer. Approximate witnesses suffice
even if the good set is nonclosed or not known to be measurable.
A radial smooth bump depending on squared chord distance is integrated
over the open doubled-radius neighborhood of the good set on the actual
Euclidean angular surface law. Its denominator is independent of the
sphere point by orthogonal invariance and positive by the half-cap
plateau. The exact gnomonic density yields an actual uniform cap ratio
between radii r and r/2. A smooth ambient extension with a fixed
denominator has all angular-order bounds with only inverse-radius powers:
differentiate the fixed radial kernel, integrate its local cap support
before dividing by the denominator, and construct the orthogonal frame
at every sphere point. The mask equals one on the earlier good set;
its nonzero jets imply the next-level parallel/projection test under
the stated drift and width-gap estimates. Product and reached-anchor
bounds charge only the actual derivatives, and removal of a reached
anchor takes place after the squared modulus.

The first directional mean now includes the actual clamped lattice
annulus selection, self term and truncated cap bound. The second
directional mean connects the full original conditional collision to
positive squared-sinc Fourier averages, radial ball mass and a finite
dyadic annular decomposition; the spatial Fourier smoothing and energy
estimates remain explicit hypotheses. Exceptional mass is paid using
the original opposite prepared fibre before restriction to an opposite
class. Finite descriptor/class unions and both orientations give
deletion estimates with no reciprocal opposite-class mass. Construction
of the prepared fibres and full common-scale analytic transitions still
remain necessary for the manifold theorem.

## Actual finite-scale projection Fourier estimate

The two spatial Fourier assumptions in the earlier projection-direction
mean are now discharged for a normalized finite spatial probability with
fixed bounded support. The cosine/sine carrier matches the actual radial
projection by the real inner-product identity. The Gaussian Fourier
transform and finite-measure Fubini give an exact positive pair-kernel
identity; a Gaussian majorizes the local four-bandwidth frequency ball.
The finite-scale spatial Frostman estimate is applied only to radii at
least the inverse bandwidth, with probability used above radius one.
A summable annular bound yields the local (K B^{d-S}) energy.

A fixed compact smooth cutoff equals one on the spatial support.
Schwartz Fourier inversion and finite-measure Fubini give the
convolution identity and weighted Cauchy–Schwarz smoothing; the
radian convention is converted with its actual dimensional Jacobian.
The uniform inverse-polynomial convolution bound uses a maximal
separated unit-ball cover, the actual radial pushforward unit-ball
mass, and a complementary dyadic Haar tail. Its local exponents cancel
at (2S=d); the total radial mass controls the far tail. The actual
half-open truncated radial shell law supplies all mass and support
bounds. Tonelli, finite shells, and Markov give a bound with no
extra spatial Fourier hypotheses, assuming the prepared direction law
has the prescribed cap bound and the spatial law has the prescribed
finite-scale Frostman bound. A single positive bandwidth may be
chosen at the level of the original tolerance: its inverse is
(2/H+2w/a), including exactly zero tolerance; low frequencies pay
only the total mass.

The shared full-anchor test family now includes the same original
conditional law at every descriptor and recursive level. Concrete
finite descriptor sets, monotone inclusion, signed support,
finite-anchor lookup measurability, normalized mask products and their
jets, and positive-law dominance have checked implementations.
The prepared-pair and directional cap inputs themselves still need
construction in the geometric setting, as do the remaining actual
(A)/(B) transitions and the full manifold distance bridge.

## Finite analytic regular classes and independent radial witness trees

The finite weighted mesh regularization now has actual bottom-up label
construction from original leaf mass bins and occupied child counts.
Final extensions preserve an earlier group inside each retained parent.
In particular, the original child counts preserve their factor-two bin.
The weighted branching-product estimate and original-mass normalization
now apply to the concrete final-label leaf subsets under compatible
mesh ancestor addresses; occupied fine nodes identify original leaves.
Finite label count, light leaf/class deletion, exact original class
mass recombination, and affine mesh slope/interpolation are also checked.

An actual half-open cube conditional probability uses the actual
anchor-cell mass, not its model mass. A constant-size grid cover,
including the finest admissible radius, yields the finite-scale
Frostman ratio; rescaling gives a probability with fixed bounded
Euclidean support. The A-profile bound supplies the required loss.
The profile ratio is still a premise for that spatial grid theorem.

Independently, radial witness deletion uses the full original masses
in every child. The low child-mass and low class-density exclusions
pay a finite union bound while preserving the original comparison
laws. A Lipschitz curve tube has an actual finite cover and starting
s-1 cap exponent for the actual opposite restricted pushforward,
conditional on the geometric tube inclusion. Hit children satisfy a
full mass sum via pointwise witnesses, not a measurable choice;
iteration through selected levels, measurable local scores and Markov
are checked. The all-scale wrapper includes common input loss,
geometric deletion sums, measurable intersections, larger-radius
subprobability bounds, exact adjacent dyadic enlargement and
increasing-exponent closure. The deep straight-tube incidence gain,
curved contact interval geometry, and prepared pair construction
themselves are not yet discharged.

## Concrete dyadic cells and radial contact selection

The analytic labels now act on the actual finite subtype of terminal
dyadic addresses. Mesh ancestor addresses are literal list prefixes,
with injective terminal address and compatible coarsening. The physical
frontier has exactly (2^{dN}) cells; its half-open carriers form a
measurable disjoint partition, and deleting all light terminal cells
costs at most (R^{-2}) in the original measure. Physical branching
counts at any mesh gap have the dimension bound (2^{d(b-a)}).
The actual class restriction has exactly the original leaf mass sum
in any intermediate or mesh cell. Distinct labels are disjoint and
their union covers the original retained leaf family. The normalized
branching estimate now applies directly to that actual class measure.
Prefix-mass monotonicity supplies intermediate-depth bracketing; the
actual lower anchor and upper descendant profile bounds yield the
projection-ready conditional measure, with the two endpoint losses
added once. Establishing the full joint profile hypotheses across all
scales and linking prepared cap laws to the projection mean remain
separate tasks.

The independent radial ancestry profile uses original cube masses
rather than analytic bottom-up labels. Its finite minimum of cones
is monotone and dimension-Lipschitz, inherits the Frostman lower
bound, and approximates original sampled log masses with explicit
child-loss slack. Actual sampled log-bin classes are measurable
and disjoint; their original mass is an exact sum, and all members
satisfy the original ancestor mass bracket. Compact minimization
selects the two continuous contact scales with quantitative margins,
then actual integer floor depths retain strict ordering, slope
bounds and the Taylor margin including the finest depth. The assembled
version selects these integer contacts directly from original
positive normalized masses, conditional on the original child
and Frostman bounds.

The outer contact score is measurable; Tonelli, annular cap and full
conditional source estimates telescope to the same power at every
annulus, and the innermost ball requires no sub-finest cap estimate.
Markov pays the deleted original pair mass without class inverse
normalization. A fixed-witness Taylor expansion and transverse
singular-value hypothesis give the middle projected-ball inclusion,
whose radius has controlled relative error after rescaling.
High-score projected centers are covered by a strict finite count
of enlarged equal-radius balls, whose inverse images under a
continuous linear projection are parallel tubes. The curved two-cap
inclusion is checked given the actual same-ray comparison endpoint
and quantitative inverse direction bound. These are explicit
conditional geometric inputs: existence and estimates for the full
geodesic maps, Ren's straight-tube theorem, the prepared cap law,
joint recursion, and final intrinsic distance density argument
remain unresolved. No main theorem is claimed.

## Odd-dimensional coarse plate preparation

Finite half-open depth tables now represent actual pairs of coordinate
cells. Each first-side cell has one measurable row section (the union of
its surviving opposite cells), so the row count is at most 2^(d*j), not
the count of individual rectangles. Product measure is the exact row
sum. Refining all surviving pairs to the next depth does not change the
physical set. Boolean differences at one depth equal actual disjoint
deleted relations; the two orientations retain separate labels.

A finite greedy row trace chooses a genuine plate certificate for a
realized incidence pattern, removes all currently surviving hit cells,
and terminates when every pattern has mass at most the threshold. The
actual removed cell sets are pairwise disjoint, the original mass sum is
exact, and the count is at most the reciprocal threshold in each row.
Half-open original cell mass, actual whole-cell band cover, and
representative-pin and whole-cell widening transfers are checked with
explicit geometric premises. Simultaneous row selection and transpose
then handle the two orientations; the second deletion preserves every
first-orientation bound.

The removed fibre inequality m <= M + sqrt(e) now holds for original
measures by integrating the ordered-pair gap event, without a measurable
reference-plane choice. Tonelli and Cauchy-Schwarz give original pair
payment, and the finite certificate-pair union count gives the
transverse mass factor. Compact-support diffuse smallness gives a
common positive band width uniformly for compact parameter families
under zero mass of each exact band. The initial enlarged batch count,
strict exponential margin, common late-stage floor depth, geometric
loss tail and positive retained mass are checked with their hypotheses.
The actual measurable coarse relation at floor(omega*N) is decreasing,
has the same limiting set as all stages, actual row count at most
2^(d*omega*N), power-small excess mass under the late stage bounds, and
the actual all-radius directional plate mass estimate including the
finest radius.

For transverse geometry, the actual orthogonal-projection gap yields a
unit normal from one plate with a quantitative tangent component to the
other. The actual frozen normal-plus-row-plus-common-kernel coordinates
give the inverse estimate O(Delta^-1), and the frozen nonlinear box
diameter follows from the quantitative Taylor error. Actual finite
source and free-coordinate target grids give the transverse Frostman
exponent s-k+1-(s+d)*alpha and its relaxed bound. The actual radial
direction's distance to the kernel of the projected logarithmic
derivative, and band widening on moving a pin, follow from the stated
radial identity, singular estimate and uniform separation premises.

This establishes finite-grid and measure-theoretic parts of the odd
dimensional coarse preparation. The smooth geodesic charts and uniform
geometric estimates for the actual plate maps, verification of all
stage deletion bounds on those maps, and the initial diffuse versus
smooth-patch branches still need to be joined. This coarse relation is
not the later fine directional cap law; Ren's straight-tube incidence
gain and the full Riemannian Falconer theorem remain open.

The independent analytic regular-class lane now computes the actual
root-normalized branching log profile, including the exact product and
split identities, physical dimension slope, pairwise mesh mass ratio,
and intermediate occupied prefix with loss J+1 plus dimension times
the mesh gap. The next step is to assemble the conditional spatial law
and the prepared directional law in the actual projection inequality.

A dependent stage-sequence construction also starts from the physical
full depth-zero table, refines one level at a time, chooses actual
two-orientation greedy traces, and stores all certificates and original
mass bounds. Its stage tables have the correct depth, nested physical
sets, and distinct oriented events. It is thus possible to instantiate
the coarse table limit on a concrete sequence, once geometric
certificate-intersection and cap-transfer premises are verified.

### Moving tangent labels, delayed preparation, and the smooth-patch branch

The same small signed spray exponential now has a smooth joint inverse
in the base and endpoint variables. `MetricLogCollar` constructs the
triangular first derivative at zero and the inverse collar with both
fiber derivative identities. `MetricRayReverse` proves actual reverse
flow by ODE uniqueness and shrinks to a reverse-safe open neighborhood.
`MetricLogRayAssembly` uses a single Exp/Log/Ray family, keeps signed
scaled states in the chosen inverse chart, identifies the reverse
logarithm and proves the true terminal logarithmic radial derivative.
These are coordinate results; identification with intrinsic distance
requires the local minimizing argument.

`PlateProjectionFormula` proves the fixed-size self-adjoint projection
onto the kernel of the normal-projected derivative, including invertible
Gram, quantitative coercivity and distance to the kernel.
`PlateProjectionBorel` proves smoothness on the nonsingular domain,
global Borel measurability, and finite labelled gap relations.
`PlateProjectionBridge` identifies that matrix label and its operator
norm gap with the actual kernel projection, not a separately chosen
moving frame. `PlateLogUniform` derives uniform spatial jets and inverse
norm bounds by compactness once the actual separated collar is fixed.
`PlateReverseCluster` supplies earlier-row cluster mass from the actual
radial inverse, cap drift and reverse log widening premises.

`PlateTransverseEvents` constructs the two original half-open deletion
relations with the chosen finite trace labels, exact per-endpoint
certificate counting, measurable pair gaps, Tonelli square-root
payments, and orientation reversal. `PlateStageStart` starts with the
full product through the prescribed depth, makes no earlier deletions,
and records exact initial enlarged-batch label sets, disjoint orientation
loss, original mass, and a conditional positive coarse limit. The
actual quantitative transverse intersection and initial/late geometric
payments still have to be instantiated jointly for the fixed charts.

`SmoothPatchDecomposition` proves the maximal countable measurable
patch union, disjoint restrictions and diffuse residual, and glues the
four products of patch/residual measures without renormalizing.
`FrostmanPatchNull` derives absolute continuity with respect to
Hausdorff measure of the Frostman exponent directly from the ball law;
lower-dimensional smooth parametrizations and countable covers are
therefore null. `SmoothPatchRank` proves the actual angular Hessian
and radial-plus-angular rank statements from the stated geometric
identifications. `SmoothPatchEnergy` obtains the clipped kernel moment
from the original Frostman law by a dyadic estimate, and proves the
finite dyadic cap-deletion budget conditional on the two-point ray
proximity inequality in the manuscript. The local transversal chart
and actual two-point ray estimate remain separate steps.

`MetricRadialCalibration` proves the radial potential comparison
without differentiating at its zero set, using the first or last zero
along each path. `MetricRadialIntrinsic` applies this to actual global
piecewise manifold paths, including exit and reentry, and gives the
exact intrinsic length infimum for a lifted curve with the calibrated
cost. The required pullback, local radius/exit margin and unit
differential law must be verified for the chosen metric and ray.

`RegularProjectionClassLaw` constructs the consistent piecewise mesh
profile, actual occupied-prefix bounds and exact anchor-normalized
restricted coordinate probability. It feeds the resulting conditional
Frostman law and the prepared angular cap law into the normalized
projection estimate on that same measure. The cap law, Ren's straight
gain, full stationary phase and the full A/B recursion remain open;
the main Riemannian Falconer theorem is not yet proved.

`MetricLogGauss` proves the fixed-base Gauss endpoint derivative by
integrating the actual initial-velocity variation of the coordinate
spray; the speed conservation law makes the terminal covector unit.
`MetricLogRadiusCollar` instantiates it on a jointly smooth inverse
exponential collar, establishes continuity of the nonnegative log
radius at zero, the true off-zero metric differential and exact original
ray cost. `MetricLogSmallBall` proves a common shrinkage of the product
neighborhood, so that every scaled exponential state remains in its
collar, the path stays inside the larger competitor ball, and the
radius is bounded by the exit margin.

`MetricLogIntrinsicLocal` joins those results without an extra
minimality hypothesis: under the given smooth symmetric positive
coordinate metric and its intrinsic tangent pullback, it constructs
one smaller closed coordinate product ball and a smooth logarithm
whose metric radius equals the scaled global piecewise intrinsic
length infimum for every pair in that ball. The proof chooses the
larger competitor ball before shrinking the product, handles the
singular pin by radial calibration, and uses the actual lifted spray
ray for equality. The coordinate radius therefore has the intended
length interpretation in this local setting. Applying this to the
final separated phase charts and all prepared directional laws,
and the remaining analytic estimates, are separate obligations.

### Shared metric collar and charged-patch two-point geometry

`MetricLogShared` constructs the intrinsic log and reversible signed ray
in the same actual smooth inverse chart, retaining the spray equation,
Gauss radius law, reversal and radial derivative, and the intrinsic
length identity (under the coordinate metric pullback).
`MetricLogRayShift` proves the signed shifted-ray equation by ODE
uniqueness, including equal endpoint times, and obtains a uniform small
source ball for all shifts with both times in [0,1] by compactness.
`SmoothPatchLogBounds` and `SmoothPatchMetricBounds` give uniform
exponential/logarithm Lipschitz bounds on larger product balls, positive
radius at distinct points, compact metric norm comparison, and one
smaller support ensuring all longer-radius initial vectors and
contracted states and their endpoints stay in those collars.

`SmoothPatchTwoPointCaps` proves normalization estimates for the actual
metric speed, without a choice of tangent frame; the unnormalized log
can pass through the origin. `SmoothPatchRayCollinear` derives the
signed collinearity from the same actual shift and local inverse.
`SmoothPatchTwoPointUniform` establishes the genuine geometric core of
riem/main.md section 2, equation (1): with the same signed smooth
exponential/logarithm and positive symmetric metric, it chooses one
uniform smaller ball and constant such that close directions at y
toward distinct x,x' force an antipodal cap at x of radius
C r / dist(x,x'), for y distinct from both. The longer radius sets the
initial velocity, both times lie in [0,1], and the proof does not
differentiate a normalized direction across the pin.

`SmoothPatchDirectionKernel` differentiates the logarithm recovered
as radius times direction and proves the joining-line kernel from
the genuine inverse derivative and Gauss law. `SmoothPatchDirectionActual`
instantiates this for the actual smooth metric-normalized log;
`SmoothPatchInverseLipschitz` proves uniform transverse-chart inverse
bounds by a fixed injective derivative and a segment mean value
argument, not merely pointwise rank. `SmoothPatchChartAmbient` transfers
the bound to ambient patch points using the smooth chart itself.
`SmoothPatchDirectionBorel` provides the zero extension of the
actual direction from an open off-diagonal collar. `SmoothPatchCapMass`
and `SmoothPatchSupportedEnergy` prove the clipped two-ball Frostman
estimate (including zero radius, coincident points and large-radius
regime) and integrate on the original laws, with geometry required
only on their separated supports. `SmoothPatchActualEnergy` connects
that supported bound to the actual Borel metric-direction extension.
The remaining charged-patch work includes assembling the transverse
neighborhoods into a countable cover, the tangent-equality and
rank-locus chart constructions and oscillatory estimate, and attaching
the directional deletion to the prepared pair law. The uniform
pointwise two-point estimate itself no longer assumes collinearity,
a derivative bound on the singular normalization, or an abstract
two-point geometric hypothesis.

`PlateBatchBudget` proves cross-stage certificate counts for the
selected actual trace family (including comparisons across depths),
measurable transverse pair-gap unions and original-probability
batch loss, and connects the first/reverse batch estimates and the
late geometric tail to the actual positive coarse limit. The
quantitative original-fibre transverse geometry and retained mass
hypotheses remain explicit. Ren's gain, the full prepared-class and
stationary-phase estimates, A/B transitions and the main theorem
remain open.

### Charged transverse and tangent patches: preparation and classical kernel lane

`SmoothPatchLocalCollar` derives, on a common small actual inverse
exponential collar chosen before the supports, the Borel normalized
log, its joint off-diagonal smoothness, exact joining-line derivative
kernel and uniform antipodal cap estimate. `SmoothPatchTransverseLocal`
shrinks a genuine transverse parametrization at a separated pair to
a product with disjoint supports and an ambient inverse-Lipschitz
direction map. `SmoothPatchRetained` uses the original supported
cap moment to pay the finite dyadic union loss, constructs the actual
measurable retained relation, and recenters arbitrary caps at
retained points. `SmoothPatchPrepared` obtains both orientations of
the cap bound and the power-small deleted mass from the original
Frostman laws and the actual local cap/inverse estimates.
`SmoothPatchAllRadius` closes the gaps between the tested dyadic
radii with an explicit factor 4^S, including the trivial large-radius
regime. The transverse branch now has these local geometric and
measure-theoretic preparation components; a countable product cover
and the full analytic implication for the same prepared laws remain
to be assembled.

`SmoothPatchUnequalTangent` proves the local C¹ scalar submersion graph
by applying the inverse function theorem to the detecting normal
functional together with the remaining coordinates. It constructs the
finite-coordinate splitting, detects unequal same-dimensional
tangents, takes a countable sufficiently small cover, proves original
Frostman nullity of the actual regular zero locus, and establishes its
Borelness from joint continuous defining map and derivative.
The identification of the actual embedded exp plate tangent as the
pulled-back kernel and joint chart geometry still must be supplied at
the manuscript's incidence locus.

`SmoothPatchMixedActual` derives the reverse radius symmetry from
the same reverse log and terminal metric-unit law, obtains the initial
covector and differentiates the actual mixed row (including the
frequency variable). Local inverse differentiation identifies the
tangent pullback and the radial/mixed rows have trivial common kernel
on the map of the source tangent. `SmoothPatchMixedCollar` applies
this to the open shared reverse/Gauss collar rather than assuming an
initial-endpoint first-variation formula. Its actual chart mixed
rank, continuity from the jointly smooth phase and local persistence
of the injective lower singular bound are checked. Tangent equality
and the chart tangent identifications remain explicit.

`SmoothPatchFrozenMinor` chooses one output coordinate and sign from
the maximum of the frozen mixed derivative applied to the input
difference; this choice is fixed on the output box. A line segment
estimate gives the true signed derivative lower bound and smooth
joint directional jets give every needed higher difference bound.
`SmoothPatchKernelIBP` proves scalar repeated nonstationary
integration by parts and the Fubini transverse estimate, with zero
gap/frequency and both signs; a compact interval has a global smooth
extension preserving the local derivative germs. `SmoothPatchFrozenKernel`
combines the actual frozen derivatives and finite output-jet constants
with that scalar estimate. Product-coordinate integral representations,
amplitude boundary vanishing, smoothness and integrability remain
explicit. `SmoothPatchFrequencyTail` proves the analogous signed
largest-frequency-coordinate derivative floor, derives actual joint
slice jets, uses scalar IBP, obtains the weighted inverse-power Haar
tail at m=dimension+L with uniform inverse L power, and bounds the
original finite-measure Fourier amplitude by its mass. The actual
Fourier smoothing/inversion cutoff application and joint coordinate
product-measure identifications remain separate obligations.

`SmoothPatchSchur` proves the nonnegative kernel pairing estimate
from row and column integrals by Tonelli and 2ab≤a²+b².
`SmoothPatchSchurRadial` derives the row bound R^{-k} for actual
Haar measure from a polynomially decaying kernel with power >k,
using the clipped ball law. `SmoothPatchAdjoint` proves the genuine
finite-measure adjoint identity by Fubini and norm control, and
`SmoothPatchAdjointRadial` obtains the squared operator bound for
compact-support Haar restrictions with actual zero extension and
polynomial kernel decay. These are not a proof of all required
oscillatory kernel premises. `SmoothPatchShellBudget` proves the
power cancellation, exact radial rescaling, and error budget given the
smoothing error and approximate shell energy. `SmoothPatchL2Endpoint`
proves actual absolute continuity of the positive distance measure
and RN density identification from the positive annular squared
Fourier estimate with k+1-2s<0, via reflection, summable dyadic
energies, actual Schwartz Parseval/inversion, Cauchy–Schwarz, and
smooth cutoffs of compact null sets. No general Plancherel theorem or
abstract density axiom is assumed. The stronger Besov/pointwise
Fourier decay endpoint is not proved by this argument.

The charged-patch analytic lane now has substantial verified links,
but the required original-law smoothing and operator assembly must
still be completed for the actual rank locus. The diffuse Ren gain,
curved plate geometry, full stationary phase estimates, A/B transitions
and final Falconer theorem remain open.

### Charged-patch coordinate, smoothing, and approximation assembly

The finite-coordinate split in `SmoothPatchProductSlices` is genuinely
measure preserving for the chosen coordinate (including the Fin 0
complement); rectangular support, restriction, integrability, iterated
integrals, endpoint cutoffs, and uniform compact amplitude derivatives
are proved. `SmoothPatchOscillatoryAdjoint` identifies the actual
oscillatory amplitude's adjoint integrand with the phase difference
times the product cutoff. `SmoothPatchSlicePhase` constructs global
smooth scalar extensions agreeing with the local phase germs, derives
uniform amplitude derivative bounds, and applies the frozen-coordinate
IBP to the true rectangular volume integral. It includes the diagonal
case and a polynomial decay bound for the actual restricted-volume
adjoint kernel, under local smoothness, mixed rank, and compact cutoff
support.

`SmoothPatchFrequencyWindows` derives actual bundled mixed rank at
each positive shell frequency from a single spatial anchor and the
scaled spatial/frequency rows. A finite compact slab cover by smooth
bumps, a common smaller spatial neighborhood, frozen lower bounds and
the squared window-energy assembly are verified. The finite-coordinate
evaluation map in `SmoothPatchFrequencyCoordinates` connects that
bundled injectivity to the maximum-coordinate frozen estimate.

`SmoothPatchSignedSmoothing` derives signed Schwartz convolution
bounds directly from the original Frostman law: uniform L-infinity
and L-one, and hence true squared L-two integrability and size of order
R^(k-s), without a generalized Plancherel premise. It also proves the
support-centered Frostman extension. `SmoothPatchCutoffComparison`
proves exact Fourier inversion for measure tests, convolution
multipliers, the high-frequency tail identity and bound, and a single
fixed Schwartz kernel with compact Fourier multiplier and plateau,
including its exact R-scaled Fourier transform.

`SmoothPatchOperatorPair` proves the actual spatial Cauchy--Schwarz
and Fubini pairing estimate, applying the restricted Haar adjoint
bound; `SmoothPatchSmoothedPair` then inserts both independently
smoothed original laws and derives the normalized shell squared
energy of order R^(k-2s) conditional on the actual adjoint polynomial
bound. No separate smoothing energy premise remains in that theorem.

`SmoothPatchUnequalTangentActual` identifies the differential of the
actual inverse logarithm and of the exponential restricted to the
plate, proves its rank equality and transfers fixed-pin regular-zero
nullity to the original product via joint Borel measurability and
Fubini. Local collar, chart inverse and normal-projection continuity
are explicit. `SmoothPatchCountableCover` proves countable local
rectangular selection, positive original mass, exact chart pushforward
and inverse on supports, compact separation, local frozen mixed-rank
bounds, and absolute-continuity gluing on the good locus.

The main theorem is still open. The genuine rank-locus proof needs the
actual chart/law and finite window assembly with the two-factor
cutoff comparison and nonstationary Fourier tail. The diffuse Ren
incidence increase, curved plate geometry, full uniform
multidimensional stationary phase, graph rejection and the remaining
six state transitions/payment bounds still require proof. The verified
auxiliary estimates do not establish the final Falconer assertion.

`SmoothPatchProductConvolution` additionally constructs the actual
joint Euclidean product splitting with the exact Haar product law,
factors the joint Fourier transform, and identifies the true
two-factor signed convolution test with the Fourier multiplier
difference supported in the high-frequency tail. For bounded
plateau multipliers its norm error is controlled by the integral of
the test transform's tail times twice the original product mass.
This is not an assumed smoothing identity; the uniform Fourier-tail
bound for the particular geometric test and the coordinate transport
to the rank-locus kernel remain to be wired together.

`SmoothPatchChargedEndpoint` identifies the Fourier transform of the
actual pushed-forward finite distance law, proves continuity of its
Fourier transform by dominated convergence, and connects normalized
approximation energy (in either real or extended integral form) plus
a uniform inverse-power smoothing error to the annular estimate and
absolute continuity/Radon--Nikodym identity. The two approximation
premises are explicit; this is not yet the actual rank-locus endpoint.

### Fixed-law Besov and Fourier-decay endpoint

`SmoothPatchBandNorm` proves the exact squared norm of the Schwartz
convolution of an arbitrary finite positive measure (including atomic
ones) by genuine Fubini and Schwartz Fourier inversion/Parseval, not
by assuming a general measure Plancherel theorem. It also proves the
actual L² integrability and bounds the band norm by the multiplier
supremum times the original annular Fourier energy. The atomic
specialization is checked.

`SmoothPatchBandVariation` uses the actual signed-measure total
variation of the difference of the target and approximant. A bounded
enlargement of the fixed target compact interval uses TV times the
kernel's L¹ norm and Cauchy--Schwarz on the approximant band. Outside
the enlargement, the original compact target law alone gives a
Schwartz-moment tail. The approximating laws are not assumed compactly
supported. This yields the proper L¹ band bound with no R^{1/2}
loss on the TV term.

`SmoothPatchBandTelescoping` constructs an actual fixed even smooth
frequency plateau, dilated low-pass kernels and difference bands
(including the low block). It proves compact band support, exact
normalization/telescoping, weak convergence to the original positive
measure against bounded continuous tests, and equality of the
summable actual L¹ series with the original measure. The real part
gives a measurable integrable density. `SmoothPatchFixedBandDecay`
instantiates the fixed band from the dilation difference, positive
annulus reflected to negative frequencies, actual squared band norm,
TV and tail estimates and low block: fixed compact target with
power-small TV approximation and annular square Fourier energy has
geometrically decaying actual L¹ bands.

`SmoothPatchBandBernstein` proves reproduction of the actual band by
a slightly larger smooth plateau kernel, with Fubini and Fourier
inversion and a uniform Bernstein translation constant derived by
the interval fundamental theorem of calculus and integration. This
cost is proportional to the frequency scale times the L¹ norm of the
actual band, not to the mass of the original measure.
`SmoothPatchBesovTranslation` constructs the measure-preserving L¹
translation operator, sums the dyadic translation bounds with a
strictly smaller positive exponent, and derives power Fourier decay
from the exact half-period translation identity.
`SmoothPatchActualBesov` applies these to the genuine band series
and original positive law: for compact target and finite positive
approximants having the required TV and positive annulus bounds,
there exists 0<θ<1, a genuine measurable nonnegative integrable
density, the L¹ first-difference bound by C |h|^θ (the Besov
B^θ_{1,∞} condition), and the Fourier transform of that same law has
the corresponding power decay. The strict loss in θ suffices for
the manuscript's existence assertion. This endpoint does not prove
the required geometric TV or annular estimates for the diffuse
Falconer construction.

### Actual coordinate and geometric-test assembly

`SmoothPatchEuclidCoords` proves exact coordinate equivalence
between EuclideanSpace and max-norm finite real coordinates, normalized
Haar transport, norm equivalence, inner-product/Fourier convention
and complementary-block splitting. `SmoothPatchCutoffTest` extends
the genuine local phase by compact bumps with exact inner germs,
constructs true compactly supported Schwartz oscillatory tests,
and proves uniform parameter joint derivative/coordinate
integration-by-parts bounds on the full coordinate integral.
`SmoothPatchGeometricTestTail` transports these bounds to the
genuine Euclidean Fourier transform with exact 2π normalization and
integrates the resulting high-frequency tail at any prescribed
positive integer power uniformly on the slab. `SmoothPatchJointTestComparison`
combines the true local cutoff test, exact Euclidean product reindexing,
fixed plateau kernels and the two original signed smoothing densities
to derive the pointwise O(R^{-j}) approximation error uniformly on
the slab. No smoothing comparison identity or Fourier tail for that
specific test is separately assumed.

`SmoothPatchOutputTransport` proves exact restricted spatial-output
and scalar-frequency Haar product transport, cutoff support transport,
and mixed rank preservation for the genuine bundled derivative.
`SmoothPatchSlicePhase` now exposes the frozen radius uniformly
before choice of amplitude. `SmoothPatchRankWindowCutoff` selects
a finite smooth frequency cover of the slab and common small spatial
cutoffs, deriving the actual all-pairs polynomial adjoint bound over
each whole window's own interval, not the hard slab truncation.
`SmoothPatchWindowEnergy` allows an arbitrary finite frequency
measure, proves the actual weighted smoothed-pair identity, and
assembles the window energies into the full normalized slab energy.
Each window's own output integration is performed before any
restriction to the slab. `SmoothPatchRankLocusLaw` proves original
good-locus countable compact rectangle localization, domination and
gluing, separation, normalization of a positive original distance
law and preservation of its annular estimate, including the
unequal-tangent null exceptional law.

The main theorem remains open. The remaining diffuse analytic and
geometric obligations are substantial; conditional local shell
bounds alone are not a full global Falconer proof.

`SmoothPatchWeightedBesov` proves stability of the actual fixed-law
L¹ translation modulus and Fourier decay under a bounded Lipschitz
nonnegative multiplier. On the separated distance interval it can
recover the unweighted law from a weighted law with an actual
reciprocal on the original support; a bounded Lipschitz extension can
be clipped to its positive part outside the interval.

`SmoothPatchLocalPhaseRank` proves that a compact smooth extension
equal as a germ to the actual local phase has exactly the same bundled
mixed differential at the spatial anchor for every radial frequency.
`SmoothPatchActualRankEnergy` then derives, from the genuine bundled
rank at all frequencies of the slab and global smooth phase, the
finite-window cutoff choice and actual independent Schwartz-smoothed
pair energy O(R^(k-2s)); no adjoint kernel estimate is separately
postulated. The cutoff radius can be chosen below an arbitrary
positive prescribed upper bound.
`SmoothPatchChartFrostman` derives genuine transported original
restriction Frostman bounds from compact smooth Lipschitz chart
parametrizations and measurable chart inverse, retains original
mass and support, and identifies the exact product pushforward
without any Jacobian or renormalization.

`SmoothPatchRankLocalLaw` supplies the actual local analytic
implication of manuscript §3. Starting with the genuine locally C∞
phase F and its bundled mixed rank at the spatial anchor for every
frequency of [1/2,2], it chooses a sufficiently small neighborhood.
For arbitrary original finite s-Frostman laws supported in the
smaller chart balls, the unweighted original product pushforward
has actual uniform positive annular squared Fourier mass bounded
by D R^(k+1-2s), including the actual independent smoothing error,
cutoffs, and finite-window operator estimate. Its support is compact.
For k≥2 and 2s>2k−1 the resulting actual law is absolutely continuous,
has its Radon–Nikodym identity, and has a nonnegative integrable
density with a positive Besov translation exponent and corresponding
Fourier decay. These statements do not assume either shell energy or
smoothing comparison. The original local phase need only be smooth
on an open product; extension preserves the genuine mixed derivative
and the original pushforward explicitly. The scalar-row and bundled
rank bridges in `SmoothPatchLocalPhaseRank` also derive bundled
injectivity for every nonzero frequency from the genuine common
radial/spatial kernel condition. This closes the charged rank
analytic subcase under its actual geometric rank and chart
Frostman hypotheses, not the diffuse/transverse incidence subcases.

`SmoothPatchChartMixedRank` derives the exact chart-composed radial
and pin-spatial mixed rows by chain rule, rather than assuming them.
The actual ambient row comparison on the exponential tangent image
and the onto pin tangent derivative yield the genuine bundled rank
at every nonzero shell frequency. `SmoothPatchRankOriginalLaw` then
uses original ambient Frostman restrictions and their exact chart
pushforward to obtain the positive Besov and Fourier-decaying
density of the original distance law on sufficiently small
rank patches, with no coordinate Jacobian weighting. It can be
applied from the common scalar-row kernel test or from bundled rank.

`SmoothPatchBandLp` derives a uniform L-infinity bound of the
actual band via reproduction by a wider plateau, combines it with
geometric L¹ band decay for some finite p>1, and proves that the
Lᵖ series and the L¹ series of the exact same bands have the same
almost-everywhere limit by uniqueness of the limit in measure.
`SmoothPatchActualLp` takes the nonnegative real representative
of that very sum and proves the fixed original positive law has an
L^{1+ε} density under the same compact target, TV and annular-energy
inputs. This addresses the stronger exponent part of the fixed-law
endpoint without identifying Fourier decay with a claim about an
arbitrarily restricted submeasure.

### Finite Ren sampling interface and actual charged collar

The straight-tube sampling interface in `geo_radial/radial.md` is now
implemented at a finite scale with fixed moment, explicit exponents, and
original measures. This is **not a proof of Ren's all-dimensional theorem
1.8**. The final finite tube adapter still explicitly requires its
incidence lower bound.

* `RenSamplingMoment`, `RenSampleSupport`: actual finite product probability
  and coordinate marginals, distinct-label factorial moment with exact
  cylinder expectations, Markov tail and finite union bound; duplicate
  label values do not delete distinct sampled indices. Full support and
  normalized restriction are proved for the same original laws.
* `RenFixedScale`, `RenSamplingScale`: choose the integer moment once;
  at inverse scale R, sample size ceil(R^a), threshold
  ceil(R^(4u) n r^b), uniformly r ≥ 1/R and b ≤ a. The actual finite
  experiment fails on a polynomial test net with probability less than
  R^(-u)/4 for all sufficiently large R under the stated mass and
  cardinality bounds.
* `RenPlaneNets`, `RenDyadicNets`: true finite polynomial ball/cap and
  orthogonal-projection tests; bounded representatives, operator residual
  enlargement, codimension-one sphere covering and q−k noninteger mass
  bound. Arbitrary radii are rounded upward with constant enlargement.
* `RenBadDirections`, `RenBadSelection`: continuum anchor lists round
  into the finite grid with no cardinality increase and at most twice
  the anchor-error radius enlargement. The one Borel bad set depends
  on the original point measure only. Its explicit first successful
  list is jointly measurable and retains the original captured mass.
* `RenDirectionDraw`, `RenTwoDraw`, `RenGridDraw`: actual two
  independent finite experiments with selected finite tube lists;
  first draw in the normalized bad-direction restriction and then a
  second draw in a rich region of the original point law. The original
  rich mass is ≥ R^(-u)/4. Both occupancy estimates follow from the
  fixed moment and the explicit original test-mass bounds. No assumption
  that an occupancy-good sample happens to exist remains in the grid draw.
* `RenDistinctCubes`, `RenDistinctTubes`, `RenTubeGeometry`: actual
  half-open dyadic addresses, original sample representative in each
  occupied cube, multiplicity losses R^(8u) and R^(9u), geometric graph
  form of a tube using a dominant coordinate, slope/intercept rounding,
  both direction signs, local and global tube-family counting, and
  numerical strict-slack contradiction under the deep Ren input.
  A repeated-label midpoint boundary test checks the half-open choice.
* `RankMetricGlue`: actual shared reverse/Gauss collar produces the true
  mixed differential rank from equality of the tangent chart images.
  The actual measurable distance equals the smooth logarithmic radius
  on that collar, including the true global path-infimum law on a
  smaller intrinsic collar. Under the stated genuine chart/Frostman
  assumptions, the previous analytic implication now gives the local
  original ambient product-law Besov modulus and Fourier decay.

Remaining diffuse-branch work includes assembling geometric test
conversion and global incidence with the actual Ren theorem (whose
proof is still absent), and discharging the three contact estimates,
the closed bootstrap including plate avoidance and genuine curved
plate stage geometry, and uniform A/B stationary-phase and
six-transition analytic payments. The main manifold theorem is not
proved by the above declarations.

The `RenNetOccupancy` tagged test family also preserves distinct
ball/cap/plane exponents when the underlying test sets coincide. The
tagged family has at most three times the original cardinality, and
finite-test occupancy extends to every admissible real radius with
exact factor 2^b for the corresponding test exponent.

Finally, `RenNetSample` removes the abstract net premise from the
fixed-moment bound. The actual tagged geometric finite tests are
constructed, and for selected tags with nonnegative exponents ≤ sample
exponent a, the full arbitrary-radius failure event has probability
bounded by the explicit polynomial cardinal factor times the moment
tail. Width enlargement incurs only the fixed factor 2^a in the mass
constant; the original geometric mass hypotheses are imposed through
radius 2.

### Actual odd-dimensional curved-plate geometry and coarse cap law

The finite table stages now have an actual geometric choice of
representative bands, with the original measure used in both
orientations. The following do not assert the entire positive limiting
mass without the remaining transverse payment assembly.

* `PlateActualKernel`, `PlateReverseRay`: true paired Exp/Log
  inverse derivative, projected kernel equal to the Exp image of H,
  right-inverse correction and orthogonal minimality yield the
  quantitative normal bound without assuming singular values. Actual
  reverse-ray derivative and metric-unit to coordinate-unit conversion,
  with compact uniform inverse norm and normalized reverse-direction
  Lipschitz bound, give the moved pin residual.
* `PlateProjectorContinuity`, `PlateActualTangentFamily`: true
  orthogonal kernel projections satisfy the two off-diagonal block
  perturbation estimate with factor 2M. The paired smooth inverse
  gives exact kernel dimension, joint continuity on the compact
  collar and total Borel label extension; strict pair-gap events are
  measurable without a chosen frame.
* `PlateActualParameters`, `PlateDiffuseInitialActual`,
  `PlateActualDiffusePair`: a compact family of genuine rank-k
  symmetric idempotents. The actual Log zero set on an open collar is
  the image of the restricted smooth injective Exp patch with
  injective derivative and inverse Log. Under the genuine diffuse
  local-patch premise its original mass is zero. Compact pin and
  projection parameters then give uniform original direction-band
  mass tending to zero, and both initial diffuse suprema fit the
  strict half-mass budget when supplied the transverse/late losses.
* `PlateActualTransverse`, `PlateActualTransverseCount`: uniform
  compact C² log bounds, fixed output rows selected with actual
  invertible logarithm derivative, projector-gap lower bound for the
  augmented map, and a true all-pairs nonlinear inverse diameter
  bound on sufficiently small balls constrained by both actual log
  bands and their free-coordinate image. No smooth selection of
  frames is assumed.
* `PlateActualFreeCover`: the canonical free projection has range
  the orthogonal complement of the chosen tangent direction inside
  its true k-dimensional tangent space, of dimension k−1. A genuine
  finite Haar packing net in that range bounds the local measure by
  the number of free-coordinate cells times the Frostman diameter
  budget. The selected free block in the previous inverse lemma
  still needs identification with this canonical block, followed by
  a finite source covering and the global pair-gap measure estimate.
* `PlateActualGridBand`: compact convex C¹ Log gives uniform
  log size and its scalar projected norm's joint Lipschitz bound
  on the two coordinate boxes. The actual half-open cell origin
  representative requires only local box control; it widens the
  true normalized-coordinate log cap by the pin-cell width. Removed
  whole cells widen by the target-cell width. The actual two
  orientation greedy table uses only planes of rank k and bounds
  the actual pin fibre, not just representative fibres.
* `PlateActualCoarseCaps`: the delayed finite table sequence with
  actual rank-k bands gives true original-measure direction caps
  in both orientations at every radius 2^-N ≤ u ≤ 1 in the same
  coarse table at floor(ωN). The discarded initial depth affects
  only a fixed constant; exponent is ωb.
* `PlateActualDirectionPayment`: for original greedy trace and
  stage-tagged batch, actual normalized directions and orthogonal
  kernel labels with their geometric residual bound imply the
  aligned-cluster estimate from the earlier cap or original
  diffuse cap. Actual pair averaging pays M plus a square root of
  the transverse budget, without an assumed reference-plane
  selection or duplicated aligned mass. The actual transverse
  measure bound is still an explicit input to this payment.
* `RadialCoveredDepths`: optional infinite all-radius radial
  corollary, not needed for the finite-resolution transfer.
  Countable deletion from the original relation has summable
  mass and a positive retained subset. The all-radius loss now
  explicitly requires each sufficiently large depth M to have
  an admissible N ≥ M with N ≤ KM, and eK ≤ ε; the original
  per-pin cap law then holds on the fixed relation with exponent
  τ−ε. Arbitrarily large admissible depths alone are not used
  to assert this interpolated bound.

The main Riemannian Falconer distance-set theorem still has independent
open obligations concerning deep Ren, radial contact/closed bootstrap,
complete transverse pair-gap bound and actual geometric payments,
and uniform A/B analytic transition estimates.

### Edge-preserving discretized BSG and the full curved transverse count

* `RenBSGSelect`, `RenBSGWalks`, `RenBSGSumset`, and
  `RenBSGFinite` give the finite Balog–Szemerédi–Gowers lemma
  (Ren Appendix A.1) over any additive commutative group. The
  deterministic ordered-pair double count prunes high-degree
  rows and selects one actual column; the second selection
  retains at least mn/(16K²) original edges. Each selected
  endpoint pair has at least mn/(4096K⁵) three-edge walks, with
  repeated vertices permitted. Actual walks inject into triples
  of restricted sums, and different endpoint sums have disjoint
  fibers, giving 4096 K⁸ sqrt(mn) for the full selected sumset.
  The proof covers empty sets, and the single-edge smoke test
  does not exclude its diagonal walk.
* `RenBSGDiscretized`, `RenBSGDiscreteTheorem`: actual bounded
  sets occupy finite half-open δ-cubes (floor addresses);
  original cell graph edges are existential original witnesses,
  not presumed representative-point edges. Coordinatewise
  addition carries are 0/1 even for negative coordinates.
  The finite BSG lemma applies to the occupied edge graph
  with explicit dimension factor 2^d; lifting selects every
  original point in each retained cube and exactly preserves
  the retained occupied edge graph. The full lifted real
  sum-address set is finite and explicitly bounded.
* `RenBSGCoverComparability`: actual finite max-norm and
  Euclidean closed-ball covers compare with occupied cubes
  by fixed dimension constants. Every radius-δ ball meets at
  most 3^d occupied addresses; subdivision into (d+1)^d
  boxes supplies the converse Euclidean ball cover.
  `RenDiscretizedRuzsa` also proves actual 0/−1 subtraction
  carries, restricted difference comparison, and a finite
  discretized Ruzsa triangle bound with dimension factor 2^(3d).
* `RenExhaustion`, `RenExhaustionProjection`: by strict
  finite-cardinal induction, actual disjoint weak-gain
  subpieces exhaust all but a prescribed residual fraction.
  The actual finite projection image bad events are measurable
  via finite representative sets and countable equality tests.
  The weighted Markov estimate upgrades the weak gain on
  residuals to the strong bad projection event bound with
  explicit slack. The weak geometric gain is still an explicit
  premise; this is not a proof of Ren's Theorem 1.8.
* `PlateCanonicalTransverse`, `PlateActualSourceCover`,
  `PlateActualGlobalTransverse`: the local free block is now
  explicitly the canonical orthogonal projection onto the
  k−1-dimensional complement inside the true tangent kernel
  of the chosen unit direction. No existential free map is
  assumed. The actual finite Haar net in that range pays
  the local mass, and a finite bounded source net re-centered
  at incident points gives the full genuine transverse
  Frostman exponent s−k+1−2dα, with the actual inverse
  differential and gap at the anchor. Thus no abstract
  local-cover, free-block rank, or source-cover premise remains.
* `PlateActualEventGap`, `PlateActualEventLabels`,
  `PlateActualLatePayment`: actual whole-cell greedy trace
  geometry places a pair-gap event in the two true Log bands
  and actual projector gap. The original Hilbert measure
  pushed through the coordinate equivalence gives its mass
  using the full global transverse power bound. Exact
  rank-k labels come from true paired smooth Exp/Log inverses
  with uniform inverse norm, total Borel operator label
  and coordinate representative residual via the actual
  reversed-ray estimate. The single-orientation stage
  theorem combines gap mass and the original earlier rank
  cap into its square-root payment, with explicit actual
  radial residual and inverse-label inputs; these inputs
  are individually verified in the true collar interfaces.
  The stage-depth and complete double-orientation and initial
  batch budget wiring still remains.

Ren's deep higher-dimensional gain (including the iterated discretized
sum-product and multilinear Kakeya inputs), radial closed bootstrap,
final curve-stage mass aggregation and uniform A/B analytic steps
remain separate unproved obligations. The main manifold theorem is
not proved by these declarations.

The full `RenBSGBallTheorem` additionally defines attained
minimal finite Euclidean closed-ball covers, with the product maximum
of the two Euclidean distances for the original relation's edge
cover. Applying the cell BSG lemma and the two directions of cover
comparison proves the corresponding Euclidean covering-number
statement with explicit dimension-dependent constants and the same
whole-cell lifts. This is the finite/discretized BSG input, not
the sum-product or Kakeya inputs to Ren's deeper theorem.

### Actual scalar closure, curved plate preparation and radial endpoint closure

* `RenThickCover`: maximal strictly pointwise greater-than-2δ separated
  translates are selected by finite cardinal maximization. The disjoint
  fixed minimal-cover center charges prove the exact real K budget; all
  Y points have true X−X+closedBall(0,2δ) witnesses. Neither compactness
  nor an attained pair-distance infimum is required.
* `RenCoreEntropy`, `RenScalarGeometry`, `RenScalarBudget`,
  `RenScalarClosure`, `RenScalarPerturb`, `RenScalarReal`: pinned finite
  Plünnecke–Ruzsa controls the Minkowski core 3Q−2Q on actual occupied
  integer cells (not scalar dilation). True thick translates, negative
  carries, arbitrary signed scalar perturbations and fixed-radius ball
  refinement prove actual approximate scalar closure of the same real X
  (Ren Lemma 2.25) under addition, subtraction, multiplication, and
  perturbation. Finite-depth signed generation is bounded by an explicit
  iterated polynomial budget, including zero and singleton smoke tests.
* `RenSliceRuzsa`, `RenSliceOverlap`, `RenSliceTransfer`,
  `RenSliceDoubling`, `RenSliceRatios`, `RenSliceGrowthHook`: actual
  Euclidean closed-ball Ruzsa triangle and fixed-radius dilate covers;
  genuine thick overlap and scalar ratio witnesses; the fixed reference
  slice transfer of Ren §3.4 Claim 2; mixed-sum to doubling bound;
  §3.3 ratio coefficients and arithmetic on actual real scalars.
  The interval estimate is obtained conditional on the explicit
  signed-generated-set near-cover from He's growth theorem. The He
  growth theorem itself and higher-dimensional multilinear Kakeya
  remain unproved.
* `RenActualAdapter`, `RenActualSeparated`, `RenActualTubeWitness`,
  `RenActualCounts`, `RenActualCanonical`, `RenActualCanonicalFamily`,
  `RenActualSignedCounts`, `RenActualGeometry`,
  `RenActualGeometryBridge`: genuine original-law tagged two-draw
  sampling, with support restrictions included before conditioning.
  Select actual separated sample points and canonical unoriented
  sign-separated axes and perpendicular-anchor separated nets from the
  selected finite lists. The original rich incidences persist under
  bounded widening. Actual global tube cardinality, relative local
  cap/plate counts, and relative point-ball counts follow from the
  tagged all-radius good events, with no extra occupation premise.
  These are finite geometric input estimates; the deep straight-tube
  lower bound (Ren Theorem 1.8) is still a separate obligation.
* `PlateActualReverseSeparated`, `PlateActualLateScale`,
  `PlateActualLateComplete`, `PlateActualLateFirstStage`,
  `PlateActualLateReverseStage`, `PlateActualLateTwoStage`,
  `PlateActualLateConstants`, `PlateActualLateExplicit`,
  `PlateActualLateUniformJoin`: the two orientations of the actual
  delayed greedy stage trace use natural floor counts and actual earlier
  coarse rank caps. Exact compact inverse labels, row residuals from
  the actual reverse tangent derivative, uniform log sizes and
  Lipschitz bounds give the genuine late stage payment. The scale
  threshold is independent of the initial starting depth, and the
  combined loss is bounded by one geometric series. Forward and
  reverse compact convex collars are kept separate (their convex
  hull would cross the diagonal).
* `PlateActualInitialComplete`, `PlateActualInitialCollar`,
  `PlateActualInitialLimit`, `PlateActualInitialTrace`,
  `PlateActualInitialDelayed`, `PlateActualDiffuseCoarse`,
  `PlateActualDiffuseParameters`, `PlateActualDiffuseLimitCaps`:
  cross-stage tags count the true initial batch event pairs; true
  original-law diffuse logarithmic band masses tend to zero.
  The initial and late payments assemble to one genuine delayed coarse
  limit retaining at least half the original product probability,
  with two-direction plate power bounds at all radii. Strict slack
  parameters exist for s_i>k−1. The hypotheses are genuine common
  smooth inverse collars, the actual reverse radial derivative, the
  separated Frostman measures, and nullity of every rank-k Exp-patch
  of the opposite original marginal. The latter is a real diffuse
  case hypothesis, not a consequence of s_i>k−1.
* `RadialBootstrapClosure`, `RadialFixedBootstrap`,
  `RadialActualBootstrap`: the exact available-exponent argument is
  now checked. All losses at depths ceil(aN) through N occur on the
  same original relation, with geometric sum; large radii and dyadic
  enlargement consume only the prescribed slack. The left-closed
  available set contains its supremum, and any genuine one-scale
  improvement forces that supremum to reach the target. On a common
  relation from cofinal finite tests, input plate bounds hold at all
  depths, so the finite bootstrap can be rerun at all depths. Sparse
  output depths alone are not treated as comparable. Arbitrarily small
  original-mass loss, with a countable summable intersection, yields
  one positive fixed relation furnishing every exponent below target
  at every pin in both orientations.
* `RadialLogStartingCap`, `RadialLogCollarStart`,
  `RadialEuclideanTwoCap`, `RadialOuterActualCaps`: the normalized
  Log cap is quantitatively contained near an actual Exp ray chosen
  from a hit point. The common smooth inverse collar gives the
  genuine starting s−1 cap law by Frostman ball covering. Explicit
  metric-unit/Euclidean-unit sphere normalization estimates transport
  the true two-point antipodal cap theorem to exactly the Euclidean
  coordinates of the radial bootstrap. Actual original restricted
  reverse marginal estimates on an annulus follow without
  renormalizing the pin law, including when the widened radius exceeds
  one.
* `RadialMiddleActualDerivative`, `RadialMiddleActualTaylor`,
  `RadialMiddleSharedCollar`: the Euclidean radius radial derivative
  follows by differentiating the squared norm; the actual differentiated
  Exp inverse gives the exact kernel spanned by the true reverse Log
  direction. Uniform compact transverse singular-value bound uses
  the positive orthogonality penalty on the full unit sphere, not a
  moving frame. Smooth partial derivatives give the actual quadratic
  Taylor remainder, and the shared reverse/radial identities supply
  the genuine straight-tube comparison at the middle contact after
  rescaling.
* `RadialActualOneScale`, `RadialActualOneScalePayment`,
  `RadialActualOneScaleTwoSided`, `RadialActualFrostmanTree`:
  actual disjoint original label classes and contact trees, with true
  half-open Frostman cells, yield the three-factor final cap and the
  two-sided original product deletion. Parent laws use the entire
  unpruned original class in the parent, paying the original parent
  weight; bad direction deletion and high-score projection tube
  covering are measurable, no measurable choices of witnesses.
  Explicit preliminary witness loss and all three local score
  payments give the one-scale gain exponent 2ch/5 and geometric
  rate 2^(−ch/40), even when classes have different contact scales.
* `RadialLogBorel`, `RadialPreparedEndpoint`: the genuine normalized
  Log is extended by zero outside its smooth open collar for the
  measurable scores; all original-fibre masses on the retained
  relation agree exactly. The original-law prepared one-scale class
  data directly imply the fixed positive all-exponent endpoint.
  The remaining deep incidence and construction of those prepared
  class data at every intermediate exponent are explicit premises.

These results substantially close the arithmetic, curve-plate budget,
actual local radial geometry and exponent-closure subproblems. They do
not prove the remaining higher-dimensional Ren incidence theorem
(He growth and multilinear Kakeya), the full unconditional one-scale
prepared data in all cases, the uniform multidimensional stationary-phase
(A) estimate, all retained graph (B) reductions and six analytic
transition/payment inequalities, or the main manifold Falconer theorem.

The near-full strengthening
(`PlateDiffuseNearFullBudget`, `PlateActualInitialNearFull`,
`PlateActualDiffuseNearFull`, `PlateActualDiffuseNearFullConsequences`)
works at every sufficiently large starting depth for any retained mass
threshold strictly below one. It includes the actual power-small excess
mass of coarse relations over their common limit and grouped measurable
source rectangles, with count at most 2^(d ω N), as required by the
analytic approximation. Thus the diffuse preparation can meet any fixed
positive original relation. `RadialActualAncestryTrim` and
`RadialActualClassDensity` prove the original light-child and thin
class-parent witness deletions with their true original probability
weights and label-count costs; the class/tree masses are not reset after
these deletions.

`RadialPlateStartingCap` obtains the strictly positive starting exponent
from a genuine rank-one plane band estimate (the critical planar case).
`RadialFamilyBootstrap` and `RadialPreparedFamily` close the finite
available-exponent argument for *antitone actual coarse relation
families*: at resolution N the same original retained pairs may be
tested at lower depths j because Γ_N is contained in Γ_j. The output
at each N is a measurable subrelation of Γ_N with power-small loss
and cap estimates at every radius from 2^(-N) to one. It does not
substitute a fixed limiting relation for the finite-rectangle family
needed by the analytic transfer. Local prepared class data remain
explicit in this theorem.

`PlateAmbientPrepared` and `PlateAmbientFamily` transport the exact
coarse family and limiting relation back through the original Hilbert
coordinate equivalence. They give the original probability law, true
normalized Log plane-fibre caps at every pin (empty outside the
carrier), mass approximation, grouped rectangle count and antitone
measurable finite families, with positive intersection of any
prescribed positive original relation. `PlateExpActualDecomposition`
and `PlateExpActualPatch` give a genuine decomposition of finite
measures into restrictions to compact rank-k exponential patches
and a residual satisfying the exact full open Exp-image nullity.
The full open slice of a plane has a countable compact exhaustion;
its images are measurable. On the genuine inverse collar each patch
has a smooth injective rank-k parameterization with Log inverse,
derived by differentiating the inverse identity. No global
countability of planes or pins is asserted.

`RadialActualClassFrostman` transfers the representative's actual
unpruned profile to every retained class member at all dyadic depths
from original sampled labels, monotonicity, and child growth. The
true thin-class parent denominator and full original class masses
give the conditional Frostman parent bound (4a), including its
fixed dimension 7^d ball-cover factor and explicit profile error.
The mesh and remaining local score-data construction are not
silently assumed proved.

`RenSliceOverlapSelection`, `RenSliceMeasureOverlap` and
`RenSliceActualOverlap` check the reference-slice selection via
weighted pair overlap averages, simultaneous large overlaps on both
sides with a measurable positive partner family, actual original
occupied-cell anchor points, and the actual fixed-pair Claim 2
cover estimate. The finite-fibre BSG selection and remaining deep
growth/incidence steps are separate.

`ActualRetainedCellCount`, `ActualRetainedParallel` and
`ActualRetainedUniformParallel` obtain the true coordinate grid
occupancy and parallel-test annuli count from original normalized
cell masses, integer translated half-open address nesting and the
compact actual physical phase two-cap condition. The geometric
constant/zoom threshold is fixed first; only occupied finite lattice
points need lie in the smaller compact chart. The test is measurable
on the unit sphere. This closes the indicated parallel-test
incidence interface, not every graph (B) inequality.

`ActualNearShellCells`, `ActualNearShellTransform`,
`ActualNearShellPairing` and `ActualNearShellTransition` split
the actual original independent-angle shell transform into a
finite measured half-open physical lattice partition, with exact
child normalization and a genuine near/far product square
decomposition. The finite lattice degree and integrated Schur
bound give the near transition normalization with no parallel
test cost. Child energies, original regular-profile occupancy and
jointly measurable symbol bounds remain explicit.

`ActualZoomInverseIntegral` instantiates the real positive-frame
inverse remainder estimate in a genuine normalized zoom Morse
frame, constructing the compact fixed-angular coefficient family,
actual plateau and exact original integral. The uniform per-frame
error is checked including inactive-frame zero; the finite global
multi-frame assembly and full (A) estimate still need proof.

`PlateAmbientActual` ties the genuine geometric near-full theorem
directly to the full original ambient family, with its prescribed
positive-relation intersection, all-scale plane bounds, rectangular
complexity, power tail and actual carrier boxes. `RenSliceSelect`
proves deterministic first-good selection and measurable finite
label fibres; the actual Claim 1 edge-density/multiplicity and
candidate-goodness inputs remain to be discharged.

The finite selection theorem also gives an actual measurable selected
large low-image subset from the finite projection bad event.
Half-open addresses of the true scaled and affine point maps, and
both lower and upper finite projection image cardinality events,
are measurable without assuming measurable arbitrary witness choice.

### Concrete fixed-mesh radial contact preparation and independent losses

* `RenSliceSelect` additionally lifts finite BSG on occupied image
  cells to original vertex and edge subsets for arbitrary original
  indices and possibly noninjective address maps. The lifted image
  side/edge counts and full sumset cardinal are exact.
* `RadialActualFixedMesh`, `RadialActualContactSlope`,
  `RadialActualProfileUpper`, `RadialActualContactBounds`: choose one
  fixed label mesh K independent of N; sample floor(kN/K), bracket
  every physical depth with normalized gap at most 1/K+1/N. A fixed
  mass-bin ceiling bounds the actual class count by (B+1)^(K+1).
  The original Frostman ball estimate yields the actual representative
  upper profile, including the constant cube-side cost absorbed
  for large N. The selected actual rounded contacts' three slopes
  transfer to the exact same dyadic envelope and to the original
  conditional parent ball law, with explicit errors 10λ+err,
  11λ+t/N, 11λ+q/N. No independent profile, chosen normalized
  class law, or per-depth loss accumulation is assumed.
* `RadialActualTrimBudget`: actual original child/label density
  witness deletions are measurable and their finite polynomial
  cardinal loss is absorbed by R^(-λ/2), with fixed label count.
  `RadialActualTreeDirections` gives a Borel direction extension
  zero outside the original pin support, exact on the separated
  compact collar. Its actual Lipschitz constant controls all full
  physical child angular diameters; C₂=2+L*C.side pays the cap
  diameter and the two final radii at every selected depth.
* `RadialActualIndependentLoss` corrects a substantive numeric
  condition: preliminary witness pruning may have much smaller
  positive exponent β than c h/40 from the local score. The two
  directions' loss now decays at the minimum of these, while the
  cap gain remains 2ch/5. No choice of loss parameters forces
  λ to be larger than the local gain.
* `RadialActualMeshAssembly`, `RadialActualMeshPrepared`: actual
  original retained finite label classes, representative choices,
  selected physical contact times, full half-open cells, measurable
  class disjointness/cover, parent original mass and source trim,
  true Lipschitz diameter and all selected radius bounds construct
  the one-sided independent prepared record. Only direction-bad
  witness loss and the three local score payment estimates remain
  explicit. The outer and middle conditional laws are still on
  the entire original unpruned class.
* `RadialActualOuterWitness`, `RadialActualOuterGrid`,
  `RadialActualOuterDecay`: the outer integration now only needs
  ball/annulus estimates at retained witnesses (not almost every
  point of the unpruned class). Restrict the integration marginal
  to the actual witness set and charge at most the original
  full-class parent mass, leaving its comparison law untouched.
  Actual finite half-open annular differences of closed dyadic
  balls cover the physical parent; their number is at most N+1.
  The original reverse marginal two-cap bound with true radius
  clipping and a fixed constant absorbed in exponent slack gives
  the required annular power. Remaining local estimates require
  the actual two-cap chart comparison and straight-tube incidence
  connected at the contact scales; the deep Ren result and
  unconditional one-scale proof are not assumed established.

`RadialActualOuterContactPrepared` connects the actual retained
representative envelope slope, fixed-mesh conditional original-class
ball law and original reverse directional cap law to the genuine
witness-only outer score payment. `RadialActualOuterChart` supplies
the corresponding antipodal two-cap containment using the true
Euclidean normalized shared Log collar and physical max-coordinate
annulus. The explicit widening is max(1, 2 K L ||coord||/side); the
fixed coordinate conversion affects only the reserved exponent
loss. The local numerical constant budgets and the actual middle
Ren incidence gain still need to be instantiated jointly for all
selected classes.

`RadialActualOuterSlack` chooses the actual common outer loss
e=l=θ/8, θ/16 fixed-constant absorption, λ≤θ/400 and sufficiently
large N. It pays the N+1 annulus count and both contact profiles
with the same margin. `RadialActualOuterComplete` then proves the
actual original outer-contact score estimate on each genuine
separated Log collar, with constants fixed before N, all retained
reference classes/parents, original reverse cap law, and the
real envelope slope. No independent two-cap containment or
annular mass/pay estimate remains in that result. The two concrete
contact slopes derived from the actual representative supply these
profile inputs. The deep straight-tube middle gain and its
remaining preparation integration remain separately open.

The actual ambient near-full plate family has now been connected to
the independent-loss radial endpoint with measurable Borel direction
extension and no alteration of the original fibre masses. The
rank-one actual ambient band gives the finite-resolution starting cap
estimate on the actual positive relation. The one-scale middle gain
and direction-bad deletion required for the subsequent improvement
remain explicit.

The finite straight-tube incidence proof now uses a single actual
chosen edge relation. `RenActualBushGeometry` proves the far-pair
multiplicity and near-neighbour count of the canonical integer-mesh
graph-form straight tubes, and hence the bush degree estimate
(the present ambient count exponent is 2d). `RenBushSelection`
performs the successive row/column degree selections and far-neighbour
union count without changing the initial edge relation.
`RenAffinePlateGeometry` and `RenAffinePlateCount` establish
actual affine-band tube contraction, finite mesh address counts and
the original per-tube band-neighbour estimate.
`RenFurstExponent` and `RenFurstSecondary` calculate the
epsilon/slack budgets, including the kappa=1 logarithmic loss,
and freeze a genuine finite tuple with the counting gain.
`RenKakeyaCube` and `RenKakeyaIntegral` use actual disjoint
Euclidean half-open cubes and finite wedge-weighted tube sums to
derive the integral lower bound and cancel the physical volume.
The independent Carbery–Valdimarsson upper bound is an explicit
premise, not a proved result. The remaining nonconcentration and
plate incidence aggregation, greedy transverse frame selection and
the full Ren geometric theorem are not yet discharged.

The actual fixed-mesh outer contact payment is now instantiated on
both chosen contacts, using the true representative profiles, and the
one-sided prepared record needs only the middle local payment (and
separate direction deletion). The two outer local payment hypotheses
have been removed from that record constructor.

The Ren graph tube scale and original Hilbert/occupied-address bridge
are proved. The affine plate incidence sum now retains the exact
logarithmic bin count at kappa=1; the original bush selection includes
a quantitative P-prime nonconcentration transfer from that incidence
bound. The actual Gram determinant is the product of squared residual
norms, with a signed-unit perturbation bound; exact greedy tuples of
physical points avoid every previous span, with the full finite tuple
cardinal lower bound and a stable axis wedge for actual near-axis
witnesses. The Kakeya integral scales with the true Haar Jacobian, so
only the independent unit-cylinder Carbery--Valdimarsson bound remains
as the analytic premise. The exact weight agrees with the Gram wedge,
and the same epsilon now reserves the stronger squared-volume
perturbation margin (2m+1). The full geometric theorem is not yet
assembled and the independent CV bound is not proved.

The actual middle good-direction payment no longer assumes a
projection-union bound or a Taylor comparison. At any pin with a
retained source witness, choose that witness as Taylor center. The
true reverse Log direction outside the measurable bad set yields
the projection count on the actual scaled original parent law.
Empty projection balls are dropped and every remaining anchor is an
actual support point; their count does not increase. The actual
Log Taylor comparison is then used on the entire convex parent.
The remaining middle issue is the original-law bad-direction
measure bound (Ren/He incidence) and the common uniform parameter
and class-parent assembly.

The true canonical graph-form strip has a physical Hilbert axis
and anchor; its actual occupied integer half-open cell is contained
in the widened physical unit-axis tube. Actual affine incidence
power at dyadic resolution and absolute selected P-prime band
counts have the required exponent, with logarithmic loss paid.
The frozen common secondary tuple is obtained from the exact
original incidence graph, with no rounding loss in its base count.
The graph Gram bridge supplies the actual wedge from those original
edges, and the arbitrary translated half-open cell integral gives
the actual frozen base count conditional on the CV bound. The
stronger squared-Gram epsilon is also used for the final scalar
contradiction. Crucially, `RenKakeyaPairCV` proves the actual
two-family unit-cylinder bound (m=2) without any CV premise,
including parallel zero and nonparallel inverse-wedge volume
cancellation. Higher multilinearity remains an explicit independent
analytic premise. The full geometric Ren and main Falconer results
are not yet proved.

The absolute selected P-prime affine-band count is now compared to
the actual retained far-neighbour bush lower bound; the same
fixed width exponent 9+4d beats that count without normalizing
through a weaker degree bound. Common dyadic normalization of
the canonical graph tube family preserves the original labelled
incidences, exact cell addresses and tube counts. The arbitrary
translated graph freeze is now assembled directly with actual
physical lifts and the original edge witnesses: exact lower tuple
count and upper wedge-weighted count come from the same frozen
finite family. No independent wedge or tuple premise remains in
that finite result; general CV is still an explicit premise.

The actual half-open middle parent is convex in Hilbert coordinates
and has the computed diameter. The shifted scaled middle parent
law has its original conditional mass and actual fixed-label
Frostman estimates at every dyadic intermediate depth. Fixed
coordinate operator norms and exact dyadic scalings transfer
these bounds to every radius in the normalized contact interval,
with the explicit 2^t enlargement constant. The original angular
law's bad-direction estimate and final uniform loss budgets
remain to be connected.

The normalized original bad angular restriction is now an actual
probability law on the sphere and the bad subset, assuming its
original mass is positive. The measured original cap and ambient
rank-k band tests transfer exactly; at mass at least R^{-beta},
cap loss is precisely R^(epsilon+beta). A finite uniform bounded
anchor grid covers every shifted normalized original middle
parent, with the genuine polynomial cardinal bound. The middle
parent payment is now instantiated on the true half-open cube
using the actual compact collar, original parent law, actual
dyadic scaling and measurable bad angular set. The remaining
input is avoidance of that finite bad set after deleting its
original-law mass, not independent geometry or a projection test.

The actual canonical graph Furstenberg scale data now derive all
scalar contradiction rows from the same original relation:
tube richness, exact original degree and near/far counts,
true P-prime plane avoidance, actual finite tuple freeze, actual
physical Gram/wedge and the Kakeya count. Fixed numerical stage
smallness and (for m>=3) the independent CV bound remain explicit.
No main Falconer theorem or full high-dimensional Ren theorem
is claimed proved.

A uniform middle-contact numerical budget chooses positive common
lambda, epsilon and beta before the resolution, using the lower
relative contact gap h and the fixed operator norm/widening
constants. All real point-law and angular restriction losses fit
in the reserved delta power for sufficiently large N, including
wide caps that exceed radius 1 (charged by probability mass).

Bad angular sets are now deleted only along the one selected contact
tree per occupied original label (not a union over every possible
reference or contact pair). The actual prepared record constructor
accepts precisely those selected class contacts, and exact original
product payment sums over disjoint classes and parents with no
class-count factor.

The actual canonical graph single-scale Furstenberg contradiction
is now proved by choosing epsilon and a common eventual dyadic
resolution cutoff, deriving every condition for the scalar
contradiction from the original geometric/richness/plate incidence
data. No auxiliary wedge, degree, tuple, near or far count, or
P-prime avoidance is assumed. For m=2 (s<1), the independently
proved two-family CV inequality discharges the entire analytic
premise, giving an unconditional discrete contradiction under the
original explicitly stated tube/plate hypotheses. For higher m the
CV inequality remains explicit. This does not prove the full
high-dimensional Ren projection theorem or the main Falconer result.

The selected mesh now constructs the actual finite bounded grids,
the normalized parent bad sets for exactly the selected tree
parents, and the pruned original relation. The actual outer and
middle payments combine to produce the original independent-loss
prepared record, conditional on the true bad-set angular fibre
mass bound. Neither a middle local payment nor a direction-bad
pruned relation is independently supplied. The coordinate pin
labels preserve original rank-k angular band bounds, and the
actual normalized radius point-law bound consumes the common
numerical loss budget.

For analytic (A), the genuine actual normalized zoom phase now
has its global finite positive inverse partition, with actual
open positive-height collars of every active frame. The same
partition is specialized to the genuine intrinsic path-infimum
distance and actual physical phase equality; lambda=rD and
the physical chord frequency are exact. No new stationary-frame
or phase-equality premise is introduced. Analytic separation and
state transitions remain unfinished.

For retained (B), the actual full nonconvex sphere direction
collar yields compact-uniform mixed covector drift by a near-pair
open thickening and a far-pair Lipschitz bound, without assuming
smoothness on a convex hull containing zero. The actual original
occupied-cell parallel masks and signed buffered tests are
constructed directly.

For the original Ren draw, literal canonical graph labels
from the chosen bad-direction anchor lists retain the original
incidences; the actual graph tag fibres have bounded multiplicity
and the resulting relative cap/plane counts. Actual occupied
point cells have an original sample representative, lower
cardinality and relative physical ball count. A common fixed
sampling moment and eventual threshold yield the actual
original-law two-draw success. The proof of Ren 1.8 remains open.
The full probability-product Finner/Loomis--Whitney inequality
for functions missing one coordinate and its exact finite
measure normalization are proved outright; the variable-direction
general CV bound remains a separate analytic obligation.

The fixed contact choice is now actual and uniform in resolution:
the original Frostman law yields the representative profile, the
mesh size is fixed, all chosen contacts and class trimming are
provided with explicit scale thresholds. The original normalized
point parent probability has precisely its true compact support.
The actual normalized bad angular law inherits both the angular
cap and original rank-k plane profile at the relative contact
radius. The resulting per-fibre bad-mass argument is reduced to
one exact nonexistence statement about these two true normalized
laws. The coordinate one-sided results, in both orientations,
transport back by measurable equivalences to the original
ambient product without a second law or extra mass factor; the
actual box-extended Borel Log direction cap tests agree on the
original retained pairs, giving the actual ambient coordinate
bootstrap endpoint.

The original normalized bad-law contradiction now reaches an
explicit dual-incidence lower statement Ren 1.8 for the actual
graph family: actual finite draws, exact occupied cell counts,
unchanged canonical graph labels, local richness and actual
cap/plate tests, exact degree-class thinning and logarithmic
loss are all proved. The true dual theorem, unlike the primal
single-scale 3.5 instance, remains a separate deep premise.
Linear isometry transports the actual original bad set, anchors,
normalized measures, ball and plane tests exactly.

The genuine common phase has an actual intrinsic two-sign
distance-frequency expansion (for the far transition as well
as the positive inverse). Actual separated pair domains,
physical Fourier coefficients, finite angular word/split
envelopes and joint measurable endpoint derivatives have been
constructed. The original weighted residual is integrated and
controlled at arbitrary power under its strict contraction
budget. The finite actual word energy invokes the independent
angular energy quantity itself, not an assumed separation.
The final shell (A) summation is still pending.

For retained (B), the true angular signed mask, both physical
grid injections, absolute parent profile count and two-sided
minimum graph degree are now assembled into the normalized
retained energy power estimate. Rejected whole-cell terms
still require their own oscillatory-integral estimates.

The charged smooth tangential branch of the original local
Riemannian distance law is now proved absolutely continuous
from a genuine manifold metric and local intrinsic collar:
codimension-positive chart inverse identity is restricted to
actual relative chart support, varying actual tangent
conditions are measurable, unequal exponential tangent pairs
are original-product null, and equal tangent rank is derived
from the real shared collar. This does not presume rank,
normal selection, or a local kernel bound as an extra premise.

General Finner on omitted-coordinate functions and actual
signed orthogonal fixed-frame Kakeya in every codimension are
proved. For an arbitrary invertible common (not necessarily
orthogonal) unit basis in full dimension the Gram determinant
and actual Haar determinant cancellation also prove the fixed
basis inequality uniformly, including near degeneracy.
Variable tube directions in general CV remain unproved.

The actual one-sided prepared-pair theorem now follows from the
explicit dual graph lower hook on the original Hilbert laws,
not from an assumed good-direction measure estimate. A uniform
original Frostman mesh, selected contacts, true normalized
point/angle bad laws, fixed anchor grid, exact relative delta and
tube-count threshold are assembled; the original fibre bad
measure is bounded and the selected tree pays all factors.
The actual other orientation uses the same swapped ambient
coarse grid and original product mass, with the grouped
rectangle count re-established. The full-product ambient
family with trivial plate bound is also available, with a
single rectangle and no discard.

The high point-dimension special range t>q+1+3epsilon of the
actual dual graph hook is proved from true graph incidence
counts, not assumed. The hard range remains open. The coarse
dyadic multiscale geometry now preserves actual fine edges
under rounded graph labels and occupied cells, gives integer
parent capacity, and transfers relative plate tests for all
ranks through one original weighted dyadic parent selection.
The general multiscale multiplicative count and He input
remain.

For the physical (A) estimate, the actual finite frame identity
and compact coefficient kernels now realize the separation
on actual pair parameters with exact split multiplicities.
The actual radial rejected (B) kernel also follows directly
from a failed fixed centre scalar test and the true physical
cell/cap perturbation, with radial IBP on the original held
measure. The failed angular derivative route and whole
energy assembly still need work.

The actual shared metric Exp/Log and spray collar supply all genuine
local outer two-cap and middle transverse Taylor data simultaneously
on a single small ball. For each compact convex separated original
product the genuine uniform direction Lipschitz bound transports
to its physical coordinate cube. Both original orientations of the
same ambient family, including the exact swapped grid, combine
to give the original two-sided coordinate bootstrap gain.
The actual transverse charged branch has the real local compact
separated rectangle, transverse inverse-Lipschitz direction law
and two-sided relative finite-radius caps with power-small
exceptional mass, with no independent two-point geometric premise.
The remaining analytic estimates still determine its distance law.

For a noninteger q>k the actual sphere covering now proves
rank-(k+1) plane nonconcentration with exponent q-k from the
original q-cap bound, including the widened large-radius bound.
Its fixed factor is absorbed into a second positive relative-scale
loss. This supplies the correct nontrivial plane profile in the
even branch, not a fictitious rank-zero Ren theorem.

Actual (A) now includes the uniform finite physical shell target
energy bound on the whole compact parent family, true stationary
parameter measurability, exact intrinsic frame geometry, finite
separated word integral, normalization and actual residual.
Remaining inputs include the actual mask angular derivative
budgets on the fixed chart and comparison to the sphere
independent-angle H. For rejected (B), actual ambient failed
angular tests choose a single fixed signed chart axis, with
uniform physical slope and jets, and the full actual sphere cap
integral decays; the remaining outer Fubini and edge sum are
not silently assumed. Multiscale coarse-nice geometry keeps true
original witnesses and both plate tests in one coarse configuration,
with global incidence-weighted parent buckets and controlled
fine capacities; multiplicative coherence and the general Ren 1.8
hook are still open.

### Actual coefficient, charged-law and multiscale progress

The full two-sign stationary expansion now provides uniform
order-by-order exact coefficient bounds with angular derivative
growth S^(2k), not the larger remainder exponent. The genuine
signed physical radial pair integral absorbs the two coefficient
orders under S²≤VD and yields the original positive distance
difference collision kernel with the coarse stationary prefactor.

For the charged smooth patches, both tangent and transverse
branches are built from one actual Log collar. The tangent branch
is absolutely continuous; the transverse branch supplies the
original compact separated product, genuine Euclidean directions
with dyadic availability, and positive fixed weighted target and
retained approximants with exact deleted-source total variation.
The spectral shell estimate is still an outstanding premise.

The actual noninteger radial preparation uses the positive-rank
profile with q strictly between consecutive integers, with extra
slack in the cap exponent, still conditional on Ren's dual graph
lower bound. Actual multiscale original parent incidence
selection has same-graph multiplicative degree/cardinality
coherence; the true zoom tag can identify finer original tags
and its multiplicity payment is not silently assumed. The
near-axis finite grid count has a genuine Finner recurrence with
bounded projected child bins; transformation, scale loss and
its application to frozen incidence are in progress.

Actual four-child Fourier products now have exact held-variable
Fubini and a uniform radial rejected kernel bound. Global
gnomonic jet bounds and sphere measure comparison are available;
complete A/B estimates and the six transitions remain open.

The comparable far stationary polynomial has its original cross
distance collision estimate after finite frame/order/sign summation
and integration against the original two laws. In the noncomparable
case the true smaller phase remains unexpanded and the actual signed
large stationary term has arbitrary radial decay. Both retain exact
physical frequency and each order's own coefficient loss. The state
transition still needs its actual dyadic regular-cell counting and
all nested support-mask requirements.

The near-axis finite grid includes actual point-to-leaf assignment
and independently small exponent choice, with original center packing
on transformed base boxes, genuine unit-frame inverse and label
grouping. The final frozen configuration bound is not yet asserted.
Actual multiscale coherence is strengthened to preserve coarse and
each fine-cell point profiles, plus a paid many-to-one zoom tube
ratio and true affine plate and point tests. The original and zoomed
graphs are not conflated.

The actual B angular four-transform now has exact factorization and
held-variable integration, and physical shell cap decay. The actual A
chart endpoint angular energy is compared with sphere energy for the
smooth lifted actual mask and original phase.

### Nonendpoint actual multilinear Kakeya and primal strict gain

The actual variable-direction weak multilinear Kakeya counting
theorem is proved: for separated original centers in the unit ball
and actual tube width Wδ, the squared-Gram floor γ gives
K γ^{-d(m+1)} δ^{-η} ∏_i |T_i|^{1/(m−1)}, with arbitrary independent
η>0. The proof uses finite direction nets, genuine frame inverse,
bounded projected child bins, finite Finner and arbitrary-depth
grid subdivision, plus actual base point packing. No endpoint CV
or polynomial visibility theorem is assumed.

The exact original per-tube-rich graph single-scale primal strict
gain is now unconditional under its stated finite sample and plate
profile premises, for every 2≤m≤d and s<m−1. The plate tests only need
δ≤w≤1; submesh widths are not imposed. This discharges the previous
weak counting hook. It does not prove Ren's distinct dual
point-wise-rich 1.8 or the multiscale regular configuration gain.

The genuine intrinsic far stationary coefficients now also carry the
actual angular symbol's topological support at the corresponding
signed stationary root, via the centered inverse on each actual
collar. Both endpoint nested descriptor lists pass their next-level
buffered tests on this support, including either sign. The actual
coarse half-open quadruple count follows from original point
witnesses and true grid geometry. The finite comparable stationary
polynomial energy sums over these exact original four restricted
cell measures, with only the original internal distance-bin
self-collision cost as the nested-state input. This is not yet the
whole far transition, since the remainder/support and profile
assembly still require the actual branch decomposition.

The uniform actual physical A estimate now uses full-sphere
independent-angle energy of the actual smooth lifted masks, pays
all chart Jacobian factors, and derives ambient chart jet budget.
Its normalized inverse remainder is derived from the actual
intrinsic partition expansion and physical scale contraction.
The SAME physical phase retains full signed extrema and measurable
collar extension. Remaining full proof still requires shell
energy transfer, complete B and all descent states, and the dual gain.

### Actual local A and graph geometry

The actual intrinsic local sphere-shell A theorem now starts from
the genuine metric and chart pullback. It constructs uniform compact
separated parent data and the SAME physical phase with signed
extrema, exact positive inverse remainder, measurable extension
and uniform ambient angular lift. It gives the explicit full-sphere
independent angle H bound and exact normalization. The remaining H
bound is a named actual original-class weighted shell input, not a
different chart or phase. Exact named H and graph parameter equalities
rescale the physical radial cutoff onto the original bounded graph
radial shell; the factor of R cancels once. The original positive
weighted distance law Fourier identity and low energy identity are
also available.

The true radial, angular-first and angular-second rejection edges
have full original four-transform estimates, with uniform constants
over all genuine compact varying orthonormal frames. The positive
graph shell parameter measure and actual measurable child endpoint
energies are tied by exact equality to the four-transform terms.
Actual raw cell mass disjoint sum and parent normalization are
proved. The final retained-plus-rejected B inequality still needs
its fully composed actual scale budget.

The comparable and unbalanced far angular terms now have exact
physical radial integration including the finite polynomial and
controlled remainder. The original four-transform Fubini places
the two original internal pairs outside radial and sphere averages,
with exact measure-preserving pairing, not a replacement of the
original measures. The canonical measurable physical Morse
parameter gives the exact original intrinsic path infimum and
its actual segment phase is identical to the graph angular pair.
The coarse-cell profile normalization includes all four model
mass ratios, physical stationary prefactor, scalar bin width and
the two free coarse counts. The complete iterative descent still
requires assembly of actual named states at each step.

For the dual multiscale argument, the actual two-scale zoom
configuration is verified with original coarse/fine witnesses,
same-family point/plate profiles, and product ratio including
the many-to-one zoom label payment. The actual common graph pair
has both sharp d−1 physical graph-count and rank-one chord-plate
bounds, including diagonal and small scale cases. Exact original
incidence energy and dyadic critical ball-profile energy are
proved; the full improved weak dual exponent and deep regular
slicing gain are not yet asserted.

### Full actual B and quantitative dual weak incidence gain

The full actual normalized B shell energy inequality is proved,
including the original positive graph parameter measure, all three
uniform genuine rejected edge decays and actual null incidence,
retained degree/child energy, disjoint original child masses and
exact parent normalizers, and the actual dyadic contraction. The
input grid, cap/symbol/scale conditions and child induction bound
remain explicit, as required for the named state recursion.

The exact improved dual weak ratio (Ren Corollary 2.10) is now
proved for the original finite nice graph, by the two genuine
common-pair graph estimates, interpolation, original incidence
double counting and the clipped Frostman ball-profile energy.
The actual complete two-scale transfer, original parent capacity
and lower mass of every selected coarse edge imply quantitative
half-scale degree and tube saturation and special original
coarse-parent averaging. The original tube label law induces the
genuine unit-sphere axis-plane profile. The deep dual regular
slicing/expansion gain still has to be proved.

The charged smooth patches now have exact common-angle transfer
to the same oriented angle at both endpoints, with the sign at
the terminal pin handled by the true Log covector. The actual
A positive touching angle condition on the same intrinsic phase
and canonical physical pair maps directly to the original
weighted spectral preparation on any smaller genuine common
collar. The separate fixed positive-weight restriction and the
ultimate smoothed mask law must not be conflated.

For the far branch there is now a reusable supplied-phase
intrinsic stationary polynomial theorem: the normalized phase
is a genuine argument with the very same physical critical path
calibration, rather than an independently chosen existential
phase. The radial outer comparison uses true internal pair
pushforwards and includes the absolute remainder. This permits
the final named A/B/far combination to use a single physical
phase. The complete six-state induction and the main theorem
remain unresolved.

### Shared-phase and actual suffix geometry

The actual intrinsic A theorem now exposes its SAME normalized
phase Ψ, flat/radial/odd identities, both critical roots and the
positive selected root; its SAME measurable physical phase has
exact scaling, critical path-distance identity, signed extrema and
positive touching at that root. The smooth lifted angular masks
carry their actual frame, axial map, hemisphere support and
plateau. This permits the supplied-phase far theorem and the
charged same-angle preparation to use literally the same phase
and angle, not another existential. Normalized endpoint derivative
words retain the exact further derivative scale and original
topological angular mask support.

The actual full fixed rectangle positive weighted distance law
agrees with the original shell law and its conventional Fourier
transform at the exact radian frequency; indicator cap-retained
relations and smooth fractional masks are distinct. The true
smooth charged cap preparation does not by itself prove a uniform
annular energy bound.

A finite cover of actual smooth positive stationary branches
gives a single Lipschitz constant on the compact normalized
parameter family, even when the actual chosen selector was
introduced measurably. The same phase's supplied positive root
must agree there with each local positive root; no other selector
is substituted. Canonical physical Morse parameters have an
explicit inverse-chord drift bound (the physical witness chord
length is enough). The same physical phase's positive touching
identities and compact spatial-covector Lipschitz estimate then
give the suffix Taylor error 2^(a−2p) on the original depth-p
cell, without assuming a distance Hessian or differentiating
the chosen angular selector. Under the strict suffix condition
this pays the fine collision width and the original conditional
projection self-collision estimate after Tonelli. Coarse histogram
grouping and the complete named-state transition remain to be
assembled.

For dual slicing, true finite axis-label rank-one and higher-rank
projection geometry, robust projection trimming and original
point wedge energy are verified with clipped singular kernels.
The scalar side has exact finite weighted Frostman localization,
diameter normalization, original homogeneous difference
generation, quantitative precision transfer and mixed-sum
covering conditional on the explicitly stated real interval
generation premise. A separate exact residual refinement reduces
the required precision to the basic finite interval generation
oracle; its unconditional Bourgain--Gamburd core remains open.

### Measured original suffix and same-shell transfer

The actual suffix histogram module proves a measured cell/group collision
estimate for arbitrary finite original cell laws. The measured original
state specializes this to disjoint original source product rectangles,
with an exact pushforward measure sandwich and exact grouping of original
masses. The witness-buffer lemma derives nested descriptor scale bounds,
anchor-prefix agreement and a direction-drift buffer for witnessed
depth-p products. Local cell laws agree exactly with the measure on the
two source subtypes, including the measure-preserving four-endpoint
reordering, so the local projection collision transfers without atomic
approximation. The required full geometric inclusions and local projection
gain still need to be established for the selected states.

The A-to-B shell energy identity uses the same normalized phase, angular
measure, independent conjugate carrier and actual affine original class
laws. Exact finite child splitting preserves restricted original masses,
and the reached-mask sphere-word Leibniz split includes all differentiated
mask terms with uniform coefficient bounds. The two-energy projection
selection retains half the original labels and yields trimmed projected
point-ball and affine-plane bounds for each large original subset; the
coarse tube energy sum is bounded using original common geometric pair
witnesses. The deep regular dual gain and complete named induction
remain open.

### Canonical witnessed suffix states and exact shell-symbol input

The suffix reduction now uses the actual finite original depth-p prefix
pairs that meet the original test relation, with chosen actual original
witnesses. Their full products form a pairwise disjoint cover of the fine
tested relation. The previously proved physical direction drift and the
descriptor buffer imply both endpoint tests in the coarser list. The
coarse bin index is the attained integer floor of the witness distance
divided by the coarse width; the group support follows from actual distance
variation. The local same-phase Taylor cost reduces to the original
full second-cell projected collision, with exact measure equivalences on
cell subtypes and embedded parent cells. The selected right-hand descriptor
does belong to the actual list and its original full projection test
width contains the unit fine collision interval. The measured depth state
combines all these count and measure identities with explicit geometric
drift, local projection and centre-distance bounds. These remaining inputs
must still be discharged in the final geometric application.

The same-shell transfer now includes exact ambient jet support at a unit
direction, full original anchored product masks and their smooth
derivative bounds, carrier angular-jet preservation, positive child
reached-factor removal using a.e. cell constancy, and exact conversion
between actual parent mass and model-mass normalization. In the dual
regular preparation, original graph good-axis selection, variable-degree
Cauchy–Schwarz, original bad-tube count and special low-energy
neighbourhood selection, longitudinal trimming, and original parent degree
and rich-point extraction are verified. The scalar interval-growth
theorem and complete deep dual regular gain are still open.

### Literal named suffix step; named shell and original grid adapters

The named suffix theorem now holds for the literal original parent
half-open cube subtypes with the original class measure and the same
canonical true stationary direction. Original leaf selection is
unique and every anchor lookup is exactly the preimage of the physical
half-open cube. Each witnessed depth-p product has the true descendant
midpoint, side, witness and parent separation; its actual same-phase
direction and distance variation follow from the compact smooth phase
and maximum/touch property. The full original projection tests use
that exact midpoint covector and full class pair law; restriction to
the containing parent leaves the tested cell mass unchanged. Invalid
descriptor/anchor-length pairs have empty domains. The selected suffix
step transfers the literal named positive distance state at (a,t,i) to
(a,p,i+1) with its full original model mass M(a), the exact profile
projection factor and one fixed constant. The projection family oddness
and width gap are derived from phase oddness and compact smooth
covector drift. Fixed large-scale margins, preparation of the original
projection/parallel good sets, and integration into full induction
remain to be supplied.

The named near angular split is now exact on the original physical
half-open cells under the same graph transports, with parent/child
mass powers, reached-mask drop and an explicit unresolved original far
term. Named high/direct graph energy transfer uses exact same-phase
A, B, stationary distance pushforward, original model normalization and
canonical ancestor-grid lookup. Ren dual preparation now includes
true original local full zoom, shear-normal norm/plate comparison,
complete-fibre weighted projected dedup, and original longitudinal
neighbourhood selection. The deep regular dual gain and final theorem
remain unproved.

### Actual original tests, named low bands, and genuine quasi-product geometry

The original projection-test event is now exactly the physical
conditional probability event divided by the original cell mass
squared, with tolerance divided by the actual spatial side. Its
Markov estimate is the same finite-resolution Fourier estimate
on this original normalized law, preserving the angular measure.
The support radius follows directly from the true physical cube
diameter. Original projection and finite parallel good sets are
Borel from the actual continuous covectors and candidate differences;
the full finite anchored two-endpoint relation is Borel given the
actual Borel stationary root. The named D law is exactly the ambient
original class pair measure restricted to that tested relation and
pushed by D; the normalization is M(a)^4 times the exact inverse
dyadic factor. The named low shell estimate and parent lower
majorization use this same full original mask-weighted distance
law and an exact fixed tolerance, and the low stopping band uses
only the original parent mass ratios.

The B canonical grid now uses actual original occupied prefixes,
true parent grouping and physical centres with exact child
radius/disjointness/coverage, actual full angular cap pairs, and
auxiliary next-level plateau masks that are literally one on
nonzero original lifted derivative profiles. No replacement of
the earlier original full angular tests is involved.
The far branch keeps the true original raw four-transform
integral and exact named normalization; true both-sign angular
support forces the exact named D tests on internal pairs.
The Ren preparation now obtains the actual anisotropic
quasi-product rounded transverse/longitudinal sets using original
rich-point witnesses and injective original tube labels, robust
subtype transport of original good projected sets, and actual
longitudinal profiles. The finite Fejer algebra proves genuine
support-density under an explicit polynomial Fourier decay
premise; the deep multiplicative Fourier decay and full scalar
real interval-generation theorem are not asserted. Main theorem
remains open.

### Actual physical regular law, covector directions, and complete local graph preparation

The actual normalized physical anchor law is exactly the original
regular mesh coordinate law transported by the midpoint isometry;
the finite-scale Frostman profile transfers without extra loss.
The actual scaled common intrinsic covector vector is smooth and
equals the radial unit direction at scale zero. A relative chord
bound from the compact scale derivative (not mere uniform closeness)
gives uniform positive covector magnitude and inverse-Lipschitz
normalized direction at sufficiently small actual scale. The spatial
derivative of the physical phase agrees exactly with the normalized
phase derivative by cancellation of the scale and inverse scale.
Consequently the actual covector admits its measurable direction
and magnitude, the original cap law transfers at cost 2^S, and
the genuine original full projection-test bad set has the exact
finite-scale Fourier Markov bound. The original regular class
profile, prepared angular law, and fixed scale arithmetic remain
the inputs; there is no new conditional distribution.

All of the original special-product geometry in Ren sections 4.2–4.4
is now assembled from actual fine/coarse original graph hypotheses:
simultaneous good axes on full original local fibers, actual
special parent/longitudinal slot selection, original rich local
projection transfer, occupied transverse cells, unchanged original
tube labels and true widened incidence. Original regular point
preparation and normalized numerical saturation payments are
verified. The independent deep slicing/flattening contradiction
remains open.

The original low named D transition now splits exactly one
weighted original distance law into stopping and same-model lower
shells plus the exact high remainder. That high remainder equals
the original intrinsic A target under actual affine transport and
can be paid by supplied actual A shell bounds. B has explicit
canonical lift profile jet and numerical degree/radius budgets.
The far branch's exact original physical raw internal-pair
transport, retained coefficient support, named D collision,
coarse exact coverage/count, normalized model cancellation, and
pointwise stationary remainder are verified. Final state
recombination still required. The scalar lane verifies the actual
finite Li mixed-moment Jensen iteration, true weighted atomic
collision and Fejer support density assuming precisely the
multiplicative Fourier-decay input. None of these conditional
results asserts the main Riemannian Falconer theorem.

### Original test removal and actual finite paid descent schedule

The projection bad-set estimate now has a concrete numeric R^σ
threshold payment, with broadened test width, angular concentration,
dyadic level count and actual conditional profile losses explicit.
The named original full test relation on both endpoints has a
finite Fubini bad-mass removal estimate on the same prepared
original pair set, with the exact descriptor count. The genuine
intrinsic normalized phase and physical covector derivative supply
the uniform inverse-Lipschitz and magnitude hypotheses for the
original projection family.

Actual fixed original block representatives number at most N/q+1.
Charges within strictly increasing start-depth intervals cannot
repeat; a genuine decrease in the longest remaining descriptor
reaches a fixed representative. If the nonterminal near child has
unchanged longest descriptor its next near split is its start,
so the next step is direct. The angular episodes count and
near-step matching give the complete finite expensive schedule
bound 4 floor(N/q)+5 and separate low count floor(N/s) under the
local actual transition rules. A finite maximal paid-child path
is constructed, terminates by natural rank, pays finite branch counts
by their explicit exponent, and satisfies the global compensated
terminal/error bound. These are numerical/structural consequences
of the actual analytic transitions, not an unconditional assertion
that the transitions are all available.

The named far branch now has the literal normalized far term
converted to an absolute original fourfold physical integral,
actual dyadic far band coverage, actual retained stationary grouped
bound paid by original named D and explicit angular remainders,
and exact profile recombination. This uses the true stationary
coefficient hypotheses and keeps the unbalanced/error contributions
separate. The actual one-sided B canonical grid assembly is
verified with the exact cap centre. The original low/high full-list
physical mask jet bound is uniform before the number of spatial
leaves. The Ren preparation includes bounded actual special
product geometry, actual normalized two-scale saturation and
normalized product bridge; the deep fixed-width product slicing
lower bound remains an explicit independent hook. The finite
Li mixed-energy step is proved with its precise independent
averaged collision-flattening premise, and exact Frostman/peak
transfer, initial small-multiplier discard and popular-sum
BSG step are verified. Main Riemannian Falconer theorem remains open.

### Original class shell transfer, named A/B and strong slicing reductions

The charged original class/rectangle law and changing mask are now assembled with exact original class weights; the quantitative transfer proves an unweighted original distance-law L^p density from the stated uniform class-shell estimates and measurable good-set approximation. The literal six named descent frames, compensation, outer profile gain, canonical named high A/B and reached-block child bound are checked separately, retaining the actual original law and phase. The regular product reduction and scalar collision decompositions, dyadic selection, real BSG and Li-growth hook make their independent strong slicing / averaged flattening premises explicit. These do not prove those premises or the main Falconer theorem.

### Terminal estimates, exact outer mixed energy and real strong-slicing preparation

For actual original positive/angle states, the unit-symbol and model-cell mass upper bounds imply the literal trivial terminal energy estimates and their exact dyadic-width powers. The named paid recursion gives the unweighted raw exponent, with explicit rounded block counts, fixed remainder, and compatible sequential small-parameter choices. Radial Cauchy-Schwarz on the same original named endpoint energies yields the prescribed outer class Fourier shell gain from the stated local A/B bound and two independently paid descent energies. The reached original anchors split exactly into a finite remaining symbol family with a fixed coefficient budget. On the Ren side the actual five costs and true active tube logarithmic factors admit uniform subpower absorption and a full regular dual reduction under the independent finite strong-slicing premise; the scalar weighted BSG, original multiplier index law, class size bounds and exact uniform common mixed-sum construction are checked. The deep scalar averaged flattening / strong-slicing step and original geometric preparation are not thereby proved.

### Actual outer masks, original class removal, and genuine diffuse starting collar

The actual [0,c] plus tail mask is defined on original half-open endpoint leaves, and its value, plateau, child decomposition, smoothness, exact descriptor length and scheduled derivative radius bounds are proved. The good relation is built by deleting original bad-test fibres on both endpoints and discarding class complements, weighting each pin class by its original mass and paying only opposite-class cardinalities. The power-small loss and original quantitative TV/absolute-continuity endpoint retain the same paired source. Metric localization now needs only a single positive prepared relation: the local bi-Lipschitz chart provides Frostman existence from the proved Euclidean theorem and a positive original separated compact pair. The genuine smooth metric spray/inverse collar assembles near-full diffuse plate filters, their fixed positive limit, rectangle complexity, and initial two-sided cap exponent from actual reverse derivatives and separation. Ren regular dual now follows from the weaker intermediate slicing premise by exact finite exhaustion; actual two bad slices, original tube deduplication, restricted mixed interpolation and BSG are verified, but the full intermediate slicing and scalar flattening deep inputs remain open.

### Original physical transfer, genuine radial preparation, and same-phase A+B

The exact normalized original product class restrictions and the actual separate endpoint outer masks now instantiate the quantitative original prepared transfer; measurable Borel anchor good sets, two-sided original class-weighted fibre removal, and exact outer plateau are derived rather than assumed. The physical shell target and the original clipped distance-power weighted class rectangle Fourier law are identical on the separated source. The positive-frequency 2π rescaling is checked exactly. The actual plate approximants have disjoint grouped rectangles, a positive fixed limit, and a power-small genuine radial cap-controlled approximation when given the deep actual gain. From genuine smooth metric collar and original Frostman laws, both integer and noninteger one-scale preparations and two-sided radial bootstrap are fully derived from the explicit actual Ren hard lower premise, without a separate prepared-data input. Intrinsic named A and actual canonical B now share one returned phase and compact collar; the exact high A+B applies child H without a parent angular bound, and direct B with original reached mask deletion and fixed joint angular scale is checked separately. For the real Ren step, original finite laws compress to the same-width occupied law, preserve true Frostman coverage, and a verified actual Li configuration/contradiction and arbitrary original wrapper reduce the strict averaged flattening to the explicitly stated independent real Li theorem and numerical budgets. The unconditional interval-to-primal step, original geometric overlap, and initial pieces of Li's real affine growth proof are checked. The deep Li theorem itself and complete same-state analytic recursion remain open.

### Fixed-family angular preparation, eventual shells, and literal descent

Actual finite initial scales extend the original uniform shell and approximation exponents without requiring asymptotic analytic estimates at small N. The actual fixed plate family retains its original disjoint rectangular approximants when the same genuine eikonal parameter is used at both pins. Its original true sphere/ambient directional fibre measures are equal to the original radial cap tests, with no reconditioning. The original projection Markov estimate, actual physical root bandwidth, exact parallel annulus count and real numerical exceptional-mass payment are checked. Actual full-radius canonical mixed masks retain the manuscript's larger radius while implying the smaller retained B count; the dyadic A/B joint geometry, model scales and degree profile bounds are explicit. Literal original state context and true positive/angular carrier give actual far/near/suffix/low child selections, same phase and original class, exact reached mask removal and actual canonical grid address equality. The persistent normalized derivative-word H carrier still needs extension for the full high transition. Uniform dyadic strict original finite collision flattening, including all polynomial numerical budgets, now follows from the independent real Li growth theorem only; actual mixed moment low/high ingredients are checked. The independent Li real interval projection growth and fat interval-to-scalar estimates are proved; He ratio gap/density and multiscale interval stitching are checked, but deep one-scale fat-interval generation remains open. The actual Ren coherent same-tube mixed sum and ratio initialization have been established; final intermediate scalar-growth assembly still requires its remaining numerical adapter. No proof of the full Falconer theorem is claimed.

### Original canonical direction tests, persistent lifted carrier, and actual scalar iteration

Original class occupancy and annulus counts are now derived on the exact actual translated integer lattice from original half-open root cells and regular model mass bounds. The physical phase provides actual two-cap covector estimates and genuine even angular derivatives (derivative of the odd phase); measured canonical direction test Markov and exact threshold payment preserve the literal larger parallel radius. The two original sphere bad laws convert directly to original prepared fibre bad events, without conditioning on a selected opposite class. The full lifted H carrier retains persistent normalized derivative denominators, angular chart and actual modulation; reached Leibniz subwords remain genuine original child symbols and actual lifted near/far select those children or literal D with the same context. Concrete B accommodates independent inherited Wnorm and current Wjet. The global payment theorem on the full carrier derives its energy from literal state data, but still requires all local transition inputs and their bounds. All finite product moment iterations and physical weighted Fourier peak transfer from uniform Li collision flattening are verified including original tree reindexing and pair-to-ball cap. Independent real Li growth now follows by a checked proof from the explicit real He fat interval statement, and He multiscale construction follows from the explicit single-scale Bourgain–Gamburd small-segment statement; that deep remaining independent statement has not been proved. Actual Ren coherent failure master now checks. The main manifold Falconer theorem remains open.

### Corrected scalar interface and genuine intrinsic endpoint

The independent homogeneous unit growth interface now explicitly requires
both 0 and 1 in the input set, correcting its earlier overly broad
support formulation. The original weighted interval adapter derives
these endpoints by actual affine normalization. In particular the
old unrestricted assertion is not used. The separate actual He
fat-interval route applies to the original weighted finite product
law and proves the full intermediate Ren conditional statement
without assuming homogeneous growth. The sharp scalar product Fourier
conclusion follows from the independent real Li premise. A checked
normalized density extraction relates the single-scale BG hypothesis
to the anchored weighted growth premise, not an unconditional proof
of either independent theorem. The far-ratio collision estimate is
proved without assuming gap existence.

The intrinsic metric built from the actual collar cover has positive
distance length under the explicit local genuine scaled-distance
prepared-relation premise. Compact local chart Frostman measures and
positive separated coordinate pairs are derived; fixed chart scales
are removed exactly by Lebesgue scaling. Parameter-normalization and
countable transverse-rectangle absolute continuity gluing use original
measures. The actual named full carrier has the literal low/A root
mask, true child selection and terminal power, exact persistent
coefficient budget and jets, generalized direct frame with independent
inherited and current bandwidth, and global local-witness constructors.
The high analytic frame and the global deep geometric and scalar
premises still require proof. The main manifold theorem remains open.

### Original normalized intrinsic endpoint, actual high B, and uniform branching

The global strict compact manifold endpoint now works with arbitrary
shifted chart collars on the original intrinsic metric. It chooses
the actual unscaled chart metric from the positive tangent pullback
and extracts compact separated coordinate Frostman probability laws
by restriction and exact normalization. Any measurable local phase
agreeing with the genuine distance on the positive relation suffices,
so no measurability of arbitrary partial-chart values is assumed.
The actual distance has a globally measurable extension on the
compact coordinate collar. Normalization preserves positive mass
and absolute continuity of the original restricted pair law.

The high literal A carrier now has exact physical affine transport
and normalized modulation identity. The genuine high B descriptor
margins, common generalized B frame, finite actual angular energy,
persistent symbol budget and original true maximum child word
produce the typed high B output for the exact lifted original
carrier. The selected uniform high child pays all A tags; no
unconditional analytic A/high global step is asserted here. The
prepared transverse fractional-mask positive original spectral
transfer is verified. On the Ren side, the exact anchored homogeneous
scalar interval interface follows from the independent real Li
theorem via the real product Fourier bound, residual refinement and
uniform homogeneous padding. He/BG give the regular dual gain
conditional on the independent single-scale BG premise. True
uniform branching of original dyadic integer addresses is derived
with only polynomial-in-block-size cardinal loss, and actual
descendant profiles follow by exact partition and induction. The
deep scalar input, multiscale strong Ren incidence, and all original
analytic shell transitions must still be proved. Main theorem open.

### Genuine shifted local logarithm and actual high-band closure

The radial path calibration with its singular pin now works at
arbitrary coordinate origins. The actual shared smooth exp/log/ray
chart, exact reversal, Gauss covector and signed scaling yield the
genuine global intrinsic path infimum on a smaller shifted collar.
At each point of the original atlas the positive smooth pullback
produces this same actual log; a sufficiently small quantitative
metric collar is selected before any Frostman mass extraction.
The remaining local absolute-continuity criterion now concerns the
literal logarithmic distance under original normalized separated
probability measures, not a separate assumed metric phase.

Direct B now produces an actual finite selected child with its
persistent sphere envelope. Mask count/length decreases and exact
child metadata preserve the original fixed normalization. The
initial physical high raw amplitude has the exact unit jet budget,
and the actual normalized A high rule chooses one same-state
persistent lifted child via concrete B outputs. The original positive
high Fourier remainder is assembled across finite bands with a true
maximum and the exact count loss. Branch-dependent loss selection and
all local analytic hypotheses still need discharge for the complete
main recurrence. For Ren, actual regular relative gain follows from
the conditional strong affine He/BG input; suffix-minimum contacts of
the genuine branch profile begin superlinear gaps, and long blocks
admit actual separated contacts with quantitative loss. The numerical
multiscale high-depth and product savings are checked, but full
structured decomposition and same-edge chaining remain to be proved.
Main manifold theorem remains open.

### Actual positive coordinate root pairs and selected local analytic payments

Original compact positive-mass marginals now localize to arbitrarily
small actual half-open root cubes using their own finite-cover mass.
The compact convex closed coordinate boxes contain those root cubes,
retain exact original restriction probabilities and Frostman exponent,
and can be chosen disjoint within a larger fixed logarithmic chart
ball. The complete strict compact intrinsic reduction selects the
smaller actual chart, then its genuine separated convex roots. A
positive original root relation with measurable phase agreeing with
the genuine log distance is sufficient; all normalization and source
mass transfer are derived, not assumed.

On the actual analytic side the A word/Fourier family is paid by the
same concrete original B outputs with finite common constants. The
exact joint A contraction, physical affine mass and leading charge
give the high AB coefficient and error including the chosen child
factor two. Positive low stop is a genuine empty-descriptor terminal
child; the true maximum including that stop and ordinary low shells
pays only a polynomial low loss. Weighted comparison of the low and
high true child bounds retains the correct branch-specific loss, and
the ordinary positive local witness is constructed. The near model
ratio and profile charge are explicit. The complete original
high/near/far shell data and global all-state witness remain pending.

The actual rank-k exponential compact patch decomposition has the
literal smooth Euclidean rank chart on its own image, and every
positive original pair relation selects an actual original positive
diffuse/diffuse, diffuse/charged, charged/diffuse or charged/charged
restriction pair. The genuine mixed tangency locus is null by the
actual Exp plane image and Fubini; the mixed and fully charged
original AC reductions use the same underlying phase and literal
fractional retained mask shell premise. The single-rectangle actual
class-shell transfer is checked.

Original branch profile energy yields near-linear true interval
blocks at an actual selected fixed grid level, using exact squared
slope variance; high envelope-rise blocks contain two actual contact
endpoints with quantitative separation and secant, and total high
depth is bounded below. Exact graph-profile transfer and same-edge
multiscale chaining remain. A genuine weighted high-collision
configuration also reduces to a robust projection input without BSG:
actual normalized slope law and relative Frostman class caps, and
original dense pair subgraph for each slope with small projected
cover. The independent robust projection or real Li input remains
deep and unproved here. No unconditional main Falconer proof.

### Literal far support correction, full branch geometry and weighted Besov endpoint

The earlier conditional far coarse evidence required a shared
stationary coefficient array to vanish globally outside each
independent selected coarse cell. This was too strong for the actual
construction; the original proof only needs vanishing almost
everywhere under the corresponding original coarse pair law.
The verified AE variants now derive the raw polynomial, retained
band and literal coarse selection bounds from those local support
conditions. They preserve shared stationary arrays and the actual
canonical physical grid spacing C.side/2^b rather than assuming
unit root size. True occupied addresses determine the four original
descendant paths and original half-open restricted pair measures;
local coefficient support, frequency lower bounds and AE zeros are
derived from the actual stationarity test. Far depth max(a+1,j)
handles the outermost band without a non-descending frame. Actual
retained plus discarded/unbalanced far shells, normalized coarse
lead, finite true-band selection and the same original graph residual
now yield the actual lifted near/far local witness under the stated
remaining analytic coefficient/error bounds. The previous globally
zero conditional interface is not being used as an actual premise.
Direct B preserves the fixed global shared lifted-pair invariant
with finite chart constants; the square-shell high residual's
outer factor two is also paid explicitly. The literal global raw
exponent is applied to the actual admissible family.

All four positive original odd component combinations now have a
common exact positive prepared-relation theorem, selecting actual
rank-k compact exponential charts for the charged components and
using the same A angular parameter on the diffuse and transverse
component laws. The even full-product genuine radial endpoint uses
the exact noninteger Ren input and full original pair relation.
The common parity reduction takes the strict common Frostman
interval d/2<s<d/2+1/2; exponent reduction, dimension upper bound
and zero-radius cap bound are justified by the original finite law.
Positive AC subrelations of every original positive measurable
relation suffice for full original distance-map AC.

The actual class shell transfer also produces the stronger weighted
original Besov probability endpoint: dyadic total-variation
approximations and class-weighted annular powers give both a positive
L1 translation modulus and pointwise Fourier decay on the original
weighted distance law. Dividing by its actual positive total mass
preserves the support and exponent. A genuine chosen shifted
intrinsic compact collar produces the original compact coordinate
Frostman pair with chart images in the original compact source;
one local supported Besov probability then gives a probability on
the literal global compact distance set. This is conditional on the
remaining local shell theorem, not an unconditional main result.

The deterministic original structured branch schedule is now checked
with exact bounded interval count, high contact length and secant,
local chord deviation, total high depth and complementary
superlinear gaps. Original graph coarse points exactly equal true
dyadic integer quotient (including negative addresses), and a
physical test cube meets boundedly many true coarse cells. Local
descendant profiles and real radius rounding are exact. The easy
rank-m tube range q<min(t,kappa) is proved directly from the original
dyadic pair-counting estimate without scalar flattening. The
weighted robust projection configuration has an exact Euclidean
planar normalized product, original direction probability and
Schubert caps; the independent He rank-one robust projection input
is uniformized over compact alpha by a checked finite cover.
The full Ren multiscale chaining, hard low-plate-rank scalar input,
and complete analytic local geometry still require proof. Neither
the full Riemannian theorem nor the wider Finsler claim is proved.

### Actual affine normalization, complete local high rule, and original tree transfer

A symmetric positive tangent metric at any chart point has an exact
invertible affine linear normalization from its positive orthonormal
eigenbasis. The actual pulled-back metric tensor equals identity at
the normalized origin, is smooth, positive and symmetric, and retains
the original affine bilinear law. This is not a new manifold atlas:
the original chart inverse takes the actual affine position. Original
piecewise path prefixes and smooth lifted paths are now calibrated
on arbitrary chart subsets, with exact derivative and integrated cost
under affine inverse coordinates. Global first-exit path comparison
and signed-ray calibration in the normalized affine chart give the
actual original intrinsic path infimum. The actual critical zoom and
positive stationary inverse partition are consequently proved for
arbitrary original chart point and positive tensor, with the literal
affine path endpoints. The stronger compact Besov theorem now reduces
to actual root-pair positive weighted local shell laws, preserving
the law exactly when restricting to original supported source points.

The local high A+B rule with exact same phase, all actual derivative
word/Fourier B outputs, paid normalized coefficient and outer factor
two, and selected original child satisfying the persistent lifted
pair invariant is verified. High/direct B, persistent mask and raw
jet constants, finite chart families and full high shell are now
chosen before arbitrary dyadic depth and original class context,
removing the earlier overly weak quantifier order. Zero parent mass
forces zero actual named energy. Far and near geometric occupancy
counts use the actual measure-supported occupied union, not every
point in the full geometric cube. The verified AE variants preserve
the original full parent restriction, exact canonical child maps,
stationary signed support, current actual angular jet radius distinct
from inherited normalization, and the common original far residual.
Unbalanced pair stationary expansion has constants fixed before the
held angular law. Proof of all uniform local shell inputs and global
same-state recurrence still needs completion.

The exact original Ren branch tree now has the forward global
Frostman prefix bound, physical local fine and regular midpoint
profiles from the same structured secants, normalized true coarse
image and actual original deeper subtree identity. Original retained
parent selection preserves a quantified fraction of every selected
parent fiber, and the independent original prefix error is kept
separate from the nonlinear threshold; arbitrary depth is trimmed
only by bounded remainder. The alternate independent robust He
planar projection theorem gives actual original weighted collision
flattening, then scalar Fourier and anchored interval growth, and
the exact Ren intermediate original graph statement without circular
Li/BG use. Its general low-exponent deep premise is unproved. The
OSW finite projection overlap and near-kernel reduction steps are
being verified independently. General multiscale same-edge chaining
and all genuinely analytic/geometry premises remain open. No main
Riemannian or Finsler proof is claimed.

### Affine prepared local geometry, exact original regular profiles, and OSW reduction

The same genuine normalized affine phase, stationary signed extrema,
actual original intrinsic distance, stationary expansions, and named
A/B rules are carried through the original atlas, with fixed chart
position o+Lx rather than changing the atlas. The exact shared
normalized exponential, logarithm, spray and same-phase direction
certificate can be propagated through the charged and mixed
odd-dimensional reductions. Affine coordinate pushforwards preserve
the actual original compact supports, product restriction and physical
distance law; the original Frostman ball bound changes only by the
inverse Lipschitz constant. The stronger compact Besov endpoint is now
proved conditional on the local normalized affine original root
preparation at each actual metric center. The analytic prepared-shell
input is still an explicit premise.

For the literal regular class from actual original dyadic leaves,
the original physical probability is exactly the normalized class
restriction, with genuine positive mass, actual support, normalized
mesh interpolation bounds on every occupied prefix and an upper
bound on every prefix (including zero mass). The correct centered
profile has global monotone-mass and Lipschitz bounds, and the original
Frostman mass forces its lower growth through a genuine occupied
ancestor. The near original child selection carries that exact
support and its original class count; both raw independent-angle
and lifted same-chart direct and near paid rules are verified with
uniform constants before N. Far comparable and unbalanced phase
errors and the normalized whole actual band bound are checked only
on actual class-supported tuples. The former all-coarse maximum
could select an empty or zero diagonal child; the active option
selection instead uses only nonzero accepted product laws, with
a genuine witness satisfying a uniform separation bound when the
root diameter is small. The all-inactive case pays only its residual.
Further global invariant and outer assembly are still required.

The Ren structured original graph has a finite exact chain of actual
retained subtrees. True point and midpoint profiles descend from the
same original occupied parent, and the product of local relative
tube/degree ratios is bounded by the original ratio times the explicit
subpower factors. Regular relative gains are uniform over a compact
slope interval by a checked finite cover. The independent OSW
projection route is substantially reduced: deleting a redundant
coordinate preserves separated projected cardinality at fixed
generation stage; iterating yields a genuinely generated dense
scalar set, elementary alpha=1 product Fourier decay, and the
homogeneous generated rough interval with arbitrary residual
precision conditional only on a stated finite Marstrand projection
input. Elementary clipped product inverse energy and discrete
coefficient collision bounds for that remaining input are checked.
No unproved deep input has been silently promoted to a theorem.
The full Riemannian and Finsler claims remain open.

### Actual original class/test families and unconditional finite scalar projection

The exact finite Marstrand theorem (a genuinely generated
strictly separated projection of an original weighted finite law)
is now proved using a discrete coefficient grid, product inverse
energy, clipped dyadic collision bounds and weighted Cauchy. The
entire OSW original weighted interval-growth chain is consequently
unconditional, with arbitrary residual precision, including the
BG, He, Li, Fourier and actual intermediate/strong/regular graph
interfaces. No external deep scalar-projection premise survives.
The fixed-width versions choose the small exponent before arbitrary
fixed positive geometry widths: all five exact regular cost factors
are controlled by adding the geometry widths plus one to the
subpower loss coordinates. The true above-codimension-one original
branch tree is thinned by exact weighted original-leaf selection;
the structured high/weak graph ratio gain, exact finite interval
schedule, original remainder fibre, arbitrary-origin zoom and
initial/final quantitative budgets are verified. A complete general
Ren hard incidence corollary still requires final integration.

Actual fixed dyadic mesh, original class partition and deletion of
light leaves/classes have uniform power loss. Every retained
physical original normalized endpoint class has an exact class
support, actual prefix mass bounds, centered profile growth and
globally Lipschitz profile. Both original laws fit the same small
physical root, preserving the true normalized coordinate support.
Projection profile and exact Borel mixed full-anchor tests hold
uniformly before N, with true phase covectors and occupied-center
parallel counts.

The true nonunit parent scale of the outer A rule is explicitly
canceled against the B coefficient, including the remaining scaled
error. Actual initial lifted words, both original-class normalizers,
mixed H Cauchy-Schwarz, original endpoint symbol budgets and
reached-word split are verified. The active far rule avoids selecting
a zero original child, and when all eligible far energy vanishes,
only the genuine positive near child is used. The physical error
integrals across disjoint bands pay the actual parent product mass
once; all error orders and constants are chosen before N for the
same class-supported phase. General raw/lifted certified endpoint
symbols share the exact original far band proofs.

The common actual normalized affine local relation theorem is
checked for arbitrary positive original measured off-diagonal
relations: same original chart, same actual spray and A phase,
even full cap and odd genuine diffuse/charged/mixed geometry,
literal positive original normalized root restrictions retaining
the relation, odd actual disjoint rectangle approximation and
same-phase filtered cap law, and exact transfer to original
absolute continuity. It still explicitly requires the genuine
Ren hard lower and actual masked analytic shell estimate. The
full manuscript's Riemannian theorem and Finsler extension are
not claimed as proved.

The general arbitrary-depth original dual Ren graph nice lower bound
has been derived without any independent incidence/scalar premise,
including q=0 and q>0. The current verified theorem chooses its
positive exponent after the fixed cost widths; the radial endpoint
requires width-uniform selection, which is not implied by this
statement. New numerical lemmas choose their exponents before
these widths.

The actual same-phase original projection and parallel test
fibre rejection, literal PT/T constructor, actual finite-class
outer gain and nonunit physical A/B normalization, positive original
descendant mass and actual near/far witness selection are checked.
The global descent invariant carries history, original nonzero
parent masses and true separated full parent geometry. Terminal
energy and global bound follow from the actual model mass and
sphere bound, conditional on constructing all local witnesses.
The actual affine normalized parent-pair geometry, suffix witness
and low/high witness are explicit. Actual variable mask shells
are obtained from true original normalized class factors and their
physical shell estimates plus the actual two-sided mixed fibre
rejection. The global intrinsic Falconer positive-length theorem
still requires the exact Ren and masked analytic input. These
results do not assert the unconditional Riemannian or Finsler
theorem.

The full arbitrary-depth original relative Ren chain now has a
width-uniform exponent, selected before the arbitrary fixed widths;
the final absolute-width wrapper and parity application are still
being assembled. The exact fixed shifted Fourier frequency map
preserves each original dyadic physical shell without reindexing
the class depth.

The width-uniform actual Ren theorem now supplies the actual
arbitrary-width radial narrow estimate in both parities, with no
Ren or scalar incidence premise. The canonical intrinsic
positive-length theorem no longer assumes ActualRenNarrowInput;
its remaining hard hypothesis is the actual masked analytic input.
The exact physical Fourier shift D/(2π) preserves original
class depth and original masks, with the radial weight and
absolute continuity transferred back to D. The literal same
A+B phase family permits choosing the physical zoom after
all fixed thresholds; original class cutoff and interval
potential are obtained from the true regular original classes.

The global literal induction now has exact child preservation,
outer admissibility, direct descriptor existence and branch
dispatch, actual suffix and raw/lifted direct local witnesses
with no unrelated child admissibility premise, exact local
positive original geometry, and all numeric payment budgets
uniform in rounded slack. The actual raw path-infimum A distance
is replaced by its Borel physical representative by a.e.
integral congruence, on the true restricted physical Ptest.
The actual far physical arrays, exact child support, nonzero
class mass and actual global child geometry are supplied by
the same phase and original finite classes. A full six-rule
analytic closure and unconditional main theorem are not yet
claimed.

The same actual phase existential chosen after the fixed narrow
Frostman exponent yields a global intrinsic positive-length theorem
conditional only on ActualAffineChosenShiftedMaskedAnalyticInput.
Both parity preparations now use the physical Fourier convention
with exact dilation back to original D; no Ren premise remains.
The full actual high/low and near/far local rules use positive
original child masses and the same global good, as do direct and
suffix. The high envelope may be any larger common envelope,
chosen before N. Exact physical far stationary families are
constructed from the same actual named normalized phase with
actual reversed critical roots and Borel original distance.
The full literal two-original-class physical outer shell is
proved given the exact inner global recurrence and explicit
original profiles, tests and fixed numeric inequalities.
The actual class/filter/geometry packet constructs actual
test fibres and original loss rates (fixed-level version).
The remaining all-six global recurrence assembly, varying-level
packet and universal analytic provider are being checked;
the unconditional main theorem is not yet claimed.

The actual varying-level geometry packet uses J_N=2N+4 (or any
positive polynomially bounded level sequence) with the true fixed
loss and literal original tests. Both finite original class
populations, the true centered profile cutoff and original
two-sided fibre bad-mass bound are constructed before the physical
per-class estimates. The actual smaller locality radius is now
supported by the same chosen-phase even and odd geometry; original
compact separated endpoint laws admit finite disjoint tiny
partitions, exact original normalized cap transfer and finite
weighted shell gluing. Actual small-pair geometry and outer fixed
numeric budgets are explicit, including actual leaf widening.
The final class-specific recurrence and tiny variable shell provider
are still being integrated. No unconditional main theorem is claimed.

## Unconditional compact Riemannian positive-length endpoint

The final assembly is [ActualIntrinsicFalconerFinal](Falconer/ActualIntrinsicFalconerFinal.lean).
The canonical theorem `Falconer.intrinsic_falconer_actual_finrank` takes the
positive smooth symmetric chart metric and its true tangent quadratic
pullback, with dimension at least two. For every compact set of Hausdorff
dimension strictly above half the manifold dimension, it proves positive
Lebesgue measure of the original intrinsic distance image. The prior
analytic-provider hypothesis is discharged by
[ActualLiteralActualTinyVariableProvider](Falconer/ActualLiteralActualTinyVariableProvider.lean),
using the single actual fixed phase, the actual inner recurrence and the
[actual physical shell factory](Falconer/ActualLiteralFixedPhasePhysicalFactory.lean).
No prepared-pair, Ren, stationary-phase, shell-energy, absolute-continuity,
or positive-distance-image premise is added to the endpoint theorem.

This endpoint concerns the compact Riemannian positive-length assertion.
It is not a formal verification of every stronger statement in the
manuscript (in particular reversible Finsler metrics, arbitrary product
absolute continuity, uniform Besov or Fourier-decay conclusions, pinned
distances, and other variants). The previous checkpoints above describe
the development in chronological order; their then-unresolved endpoint
is discharged by the final assembly.
