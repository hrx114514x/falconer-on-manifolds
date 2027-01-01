import Falconer.ActualConditionalProjection

/-! Averaging the projection test over a possibly singular directional law.
The conditional endpoint law is kept fixed throughout. Normalizing the
covector changes the tolerance, not the directional law at each radius. -/

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace Falconer

theorem projection_normalized_event_subset {X : Type*}
    (u : X → ℝ) {c a w : ℝ} (ha : 0 < a) (hc : a ≤ |c|) :
    {p : X × X | |c * (u p.1 - u p.2)| ≤ w} ⊆
      {p : X × X | |u p.1 - u p.2| ≤ w/a} := by
  intro p hp
  change |c * (u p.1 - u p.2)| ≤ w at hp
  rw [abs_mul] at hp
  exact (le_div_iff₀ ha).2 (by
    calc
      |u p.1 - u p.2| * a ≤ |c| * |u p.1 - u p.2| := by
        rw [mul_comm (|u p.1 - u p.2|) a]
        exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ ≤ w := hp)

theorem projection_cell_rescaled_event_subset {X : Type*}
    (u : X → ℝ) {c a s w : ℝ} (ha : 0 < a) (hc : a ≤ |c|)
    (hs : 0 < s) :
    {p : X × X | |c * (s * u p.1 - s * u p.2)| ≤ w} ⊆
      {p : X × X | |u p.1 - u p.2| ≤ w/(a*s)} := by
  have hcs : a*s ≤ |c*s| := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right hc hs.le
  have h := projection_normalized_event_subset u (mul_pos ha hs) hcs (w := w)
  intro p hp
  apply h
  change |(c*s)*(u p.1-u p.2)| ≤ w
  change |c*(s*u p.1-s*u p.2)| ≤ w at hp
  convert hp using 2 <;> ring

noncomputable def projectionRealEnergy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (r : ℝ) : ℝ :=
    (∫ x, Real.cos (r*u x) ∂μ)^2 + (∫ x, Real.sin (r*u x) ∂μ)^2

theorem projectionRealEnergy_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (r : ℝ) :
    0 ≤ projectionRealEnergy μ u r := by unfold projectionRealEnergy; positivity

/-- The near-zero frequency estimate uses only the probability mass.
In particular no small-ball hypothesis is needed there. -/
theorem projectionRealEnergy_le_mass_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : X → ℝ) (hu : Measurable u) (r : ℝ) :
    projectionRealEnergy μ u r ≤ (μ.real univ)^2 := by
  unfold projectionRealEnergy
  rw [← projection_pair_cos_energy μ u hu r]
  have hi : Integrable (fun p : X × X => Real.cos (r*(u p.1-u p.2))) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono'
      (Real.continuous_cos.measurable.comp
        (measurable_const.mul ((hu.comp measurable_fst).sub (hu.comp measurable_snd)))).aestronglyMeasurable
    filter_upwards [] with p
    exact Real.abs_cos_le_one _
  calc
    _ ≤ ∫ _p : X × X, (1:ℝ) ∂μ.prod μ :=
      integral_mono hi (integrable_const _) (fun _ => Real.cos_le_one _)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_one, Measure.real, ← univ_prod_univ, Measure.prod_prod]; simp [Measure.real, pow_two]

theorem measurable_projectionRealEnergy {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (u : Ω × X → ℝ) (hu : Measurable u) :
    Measurable (fun p : Ω × ℝ => projectionRealEnergy μ (fun x => u (p.1,x)) p.2) := by
  have h : Measurable (fun p : (Ω × ℝ) × X => p.1.2 * u (p.1.1,p.2)) :=
    measurable_fst.snd.mul (hu.comp (measurable_fst.fst.prodMk measurable_snd))
  unfold projectionRealEnergy
  exact ((Real.continuous_cos.measurable.comp h).stronglyMeasurable.integral_prod_right'.measurable.pow_const 2).add
    ((Real.continuous_sin.measurable.comp h).stronglyMeasurable.integral_prod_right'.measurable.pow_const 2)

/-- The scaled event is dominated by the positive Fourier average for
every direction, and hence by the single product-measure radial energy.
All directions use the same conditional measure. -/
theorem projection_direction_mean_bound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) [SFinite ν] (μ : Measure X) [IsFiniteMeasure μ]
    (u : Ω × X → ℝ) (hu : Measurable u) {H : ℝ} (hH : 0 < H)
    (hi : ∀ ω, IntervalIntegrable (projectionRealEnergy μ (fun x => u (ω,x)))
      volume 0 (2*H)) :
    ENNReal.ofReal ((2/Real.pi)^2) *
      (∫⁻ ω, (μ.prod μ) {p : X × X | |H*(u (ω,p.1)-u (ω,p.2))| ≤ Real.pi/2} ∂ν) ≤
    ENNReal.ofReal H⁻¹ *
      ∫⁻ p : Ω × ℝ, ENNReal.ofReal (projectionRealEnergy μ (fun x => u (p.1,x)) p.2)
        ∂ν.prod (volume.restrict (Ioc 0 (2*H))) := by
  let f : Ω × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (projectionRealEnergy μ (fun x => u (p.1,x)) p.2)
  have hf : Measurable f := (measurable_projectionRealEnergy μ u hu).ennreal_ofReal
  let A : Ω → ℝ≥0∞ := fun ω => (μ.prod μ) {p : X × X | |H*(u (ω,p.1)-u (ω,p.2))| ≤ Real.pi/2}
  have hA : Measurable A := by
    let D : Set (Ω × (X × X)) := {p | |H*(u (p.1,p.2.1)-u (p.1,p.2.2))| ≤ Real.pi/2}
    have hd : MeasurableSet D := (continuous_abs.measurable.comp
      (measurable_const.mul ((hu.comp (measurable_fst.prodMk measurable_snd.fst)).sub
      (hu.comp (measurable_fst.prodMk measurable_snd.snd))))) measurableSet_Iic
    exact measurable_measure_prodMk_left hd
  change _ * (∫⁻ ω, A ω ∂ν) ≤ _ * ∫⁻ p, f p ∂ν.prod _
  rw [← lintegral_const_mul _ hA, lintegral_prod _ hf.aemeasurable,
    ← lintegral_const_mul _ (hf.lintegral_prod_right')]
  apply lintegral_mono
  intro ω
  have h := projection_pair_event_radial_energy μ (fun x => u (ω,x))
    (hu.comp (measurable_const.prodMk measurable_id)) hH (hi ω)
  refine h.trans_eq ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hH.le), intervalIntegral.integral_of_le (by linarith : 0 ≤ 2*H)]
  congr 1
  exact ofReal_integral_eq_lintegral_ofReal (by
    simpa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0:ℝ) ≤ 2*H)] using hi ω)
    (Filter.Eventually.of_forall fun r => projectionRealEnergy_nonneg μ _ r)

/-- Actual finite radial measure decomposition. The low-frequency piece
uses only a bound on its total mass; each other piece uses its own
smoothing and annular energy budget. No bound at frequencies below one
is required. -/
theorem projection_annular_frequency_budget {E : Type*} [MeasurableSpace E]
    (ν ν₀ : Measure E) (νs : ℕ → Measure E) (F : E → ℝ≥0∞)
    (N : ℕ) (hcover : ν ≤ ν₀ + ∑ j ∈ Finset.range N, νs j)
    (hF : ∀ x, F x ≤ 1) {M A : ℝ≥0∞}
    (hnear : ν₀ univ ≤ M)
    (hshell : ∀ j ∈ Finset.range N, (∫⁻ x, F x ∂νs j) ≤ A) :
    (∫⁻ x, F x ∂ν) ≤ M + N * A := by
  calc
    _ ≤ ∫⁻ x, F x ∂(ν₀ + ∑ j ∈ Finset.range N, νs j) :=
      lintegral_mono' hcover (le_refl _)
    _ = (∫⁻ x, F x ∂ν₀) + ∑ j ∈ Finset.range N, ∫⁻ x, F x ∂νs j := by
      rw [lintegral_add_measure, lintegral_finset_sum_measure]
    _ ≤ M + ∑ _j ∈ Finset.range N, A := by
      apply add_le_add
      · exact (lintegral_mono hF).trans (by simpa using hnear)
      · exact Finset.sum_le_sum hshell
    _ = _ := by simp

/-- Half-dimensional and higher dimensions give an annular budget
independent of shell radius once that radius is at least one. -/
theorem projection_half_dimension_annulus_le {K C b d S : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hb : 1 ≤ b) (hS : d ≤ 2*S) :
    ENNReal.ofReal (C*b^(-S)) * ENNReal.ofReal (K*b^(d-S)) ≤
      ENNReal.ofReal (K*C) := by
  rw [projection_annulus_power_product hK hC (lt_of_lt_of_le zero_lt_one hb)]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.rpow_le_one_of_one_le_of_nonpos hb (sub_nonpos.mpr hS)
  exact mul_le_of_le_one_right (mul_nonneg hK hC) h

/-- Applying the fixed-bandwidth estimate after widening the original
covector tolerance. The original event uses direction-dependent
normalization factors bounded away from zero. -/
theorem projection_direction_mean_normalized {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) [SFinite ν] (μ : Measure X) [IsFiniteMeasure μ]
    (u : Ω × X → ℝ) (hu : Measurable u)
    (c : Ω → ℝ) {a w H : ℝ} (ha : 0 < a) (hc : ∀ ω, a ≤ |c ω|)
    (hH : 0 < H) (hw : H * (w/a) ≤ Real.pi/2)
    (hi : ∀ ω, IntervalIntegrable (projectionRealEnergy μ (fun x => u (ω,x)))
      volume 0 (2*H)) :
    ENNReal.ofReal ((2/Real.pi)^2) *
      (∫⁻ ω, (μ.prod μ) {p : X × X | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w} ∂ν) ≤
    ENNReal.ofReal H⁻¹ *
      ∫⁻ p : Ω × ℝ, ENNReal.ofReal (projectionRealEnergy μ (fun x => u (p.1,x)) p.2)
        ∂ν.prod (volume.restrict (Ioc 0 (2*H))) := by
  refine le_trans (mul_le_mul_left' (lintegral_mono fun ω => measure_mono ?_) _)
    (projection_direction_mean_bound ν μ u hu hH hi)
  intro p hp
  have he := projection_normalized_event_subset (fun x => u (ω,x)) ha (hc ω) hp
  change |H*(u (ω,p.1)-u (ω,p.2))| ≤ Real.pi/2
  rw [abs_mul, abs_of_pos hH]
  exact (mul_le_mul_of_nonneg_left he hH.le).trans hw

/-- The fixed-bandwidth radial law is pushed forward once onto the
Euclidean frequency carrier. The near part and shells refer to this
same law, not different rescalings of the direction measure. -/
theorem projection_direction_mean_frequency_budget
    {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
    (ν : Measure Ω) [SFinite ν] (μ : Measure X) [IsFiniteMeasure μ]
    (u : Ω × X → ℝ) (hu : Measurable u) (g : Ω × ℝ → E) (hg : Measurable g)
    (F : E → ℝ≥0∞) (hF : Measurable F) (hF₁ : ∀ x, F x ≤ 1)
    (c : Ω → ℝ) {a w H : ℝ} (ha : 0 < a) (hc : ∀ ω, a ≤ |c ω|)
    (hH : 0 < H) (hw : H * (w/a) ≤ Real.pi/2)
    (hi : ∀ ω, IntervalIntegrable (projectionRealEnergy μ (fun x => u (ω,x)))
      volume 0 (2*H))
    (he : ∀ p, F (g p) = ENNReal.ofReal (projectionRealEnergy μ (fun x => u (p.1,x)) p.2))
    (ν₀ : Measure E) (νs : ℕ → Measure E) (N : ℕ)
    (hcover : (ν.prod (volume.restrict (Ioc 0 (2*H)))).map g ≤
      ν₀ + ∑ j ∈ Finset.range N, νs j)
    {M A : ℝ≥0∞} (hnear : ν₀ univ ≤ M)
    (hshell : ∀ j ∈ Finset.range N, (∫⁻ x, F x ∂νs j) ≤ A) :
    ENNReal.ofReal ((2/Real.pi)^2) *
      (∫⁻ ω, (μ.prod μ) {p : X × X | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w} ∂ν) ≤
    ENNReal.ofReal H⁻¹ * (M + N*A) := by
  apply (projection_direction_mean_normalized ν μ u hu c ha hc hH hw hi).trans
  apply mul_le_mul_left'
  simp_rw [← he]
  rw [← lintegral_map hF hg]
  exact projection_annular_frequency_budget _ ν₀ νs F N hcover hF₁ hnear hshell

/-- A probability conditional law has a trivial bound on its projection
test, including the large tolerance regime. -/
theorem projection_event_mass_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (D : Set (X × X)) :
    μ.prod μ D ≤ 1 := by
  exact (measure_mono (subset_univ D)).trans (by simp)

theorem measurable_projection_test_mass {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (u : Ω × X → ℝ) (hu : Measurable u)
    (c : Ω → ℝ) (hc : Measurable c) (w : ℝ) :
    Measurable (fun ω => (μ.prod μ)
      {p : X × X | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w}) := by
  let D : Set (Ω × (X × X)) := {p | |c p.1*(u (p.1,p.2.1)-u (p.1,p.2.2))| ≤ w}
  have hd : MeasurableSet D := (continuous_abs.measurable.comp
    ((hc.comp measurable_fst).mul ((hu.comp (measurable_fst.prodMk measurable_snd.fst)).sub
    (hu.comp (measurable_fst.prodMk measurable_snd.snd))))) measurableSet_Iic
  exact measurable_measure_prodMk_left hd

/-- Exceptional directions for the full pair law obey the Markov
payment at the original (including non-strict) test threshold. -/
theorem projection_bad_direction_payment {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) (μ : Measure X) [IsFiniteMeasure μ]
    (u : Ω × X → ℝ) (hu : Measurable u) (c : Ω → ℝ) (hc : Measurable c)
    (w : ℝ) (T : ℝ≥0∞) :
    T * ν {ω | T < (μ.prod μ) {p : X × X | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w}} ≤
      ∫⁻ ω, (μ.prod μ) {p : X × X | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w} ∂ν := by
  let A : Ω → ℝ≥0∞ := fun ω => (μ.prod μ)
    {p : X × X | |c ω*(u (ω,p.1)-u (ω,p.2))| ≤ w}
  have hm : Measurable A := measurable_projection_test_mass μ u hu c hc w
  have hs : {ω | T < A ω} ⊆ {ω | T ≤ A ω} := fun ω hω => le_of_lt (show T < A ω from hω)
  exact (mul_le_mul_left' (measure_mono hs) T).trans (mul_meas_ge_le_lintegral hm T)

section RadialCaps

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Two nonnegative unit radial samples within the same frequency ball
are within twice its radius radially and four times radius / scale
angularly. An arbitrary witness in the ball suffices. -/
theorem projection_radial_ball_drift (v v₀ y : E) {r r₀ b δ : ℝ}
    (hv : ‖v‖ = 1) (hv₀ : ‖v₀‖ = 1) (hb : 0 < b)
    (hr : b ≤ r) (hr₀ : b ≤ r₀)
    (h : dist (r • v) y ≤ δ) (h₀ : dist (r₀ • v₀) y ≤ δ) :
    |r-r₀| ≤ 2*δ ∧ dist v v₀ ≤ 4*δ/b := by
  have hδ : 0 ≤ δ := dist_nonneg.trans h
  have hh : ‖r • v-r₀ • v₀‖ ≤ 2*δ := by
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (r • v) y + dist y (r₀ • v₀) := dist_triangle _ _ _
      _ ≤ 2*δ := by rw [dist_comm y]; linarith
  have hrr := abs_norm_sub_norm_le (r • v) (r₀ • v₀)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv, hv₀,
    abs_of_nonneg (hb.le.trans hr), abs_of_nonneg (hb.le.trans hr₀),
    mul_one, mul_one] at hrr
  have hdiff := hrr.trans hh
  refine ⟨hdiff, (le_div_iff₀ hb).2 ?_⟩
  have hsum : r • (v-v₀) = (r • v-r₀ • v₀) - (r-r₀) • v₀ := by
    rw [smul_sub, sub_smul]
    abel
  have hs : r*‖v-v₀‖ ≤ 4*δ := by
    calc
      _ = ‖r • (v-v₀)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hb.le.trans hr)]
      _ ≤ ‖r • v-r₀ • v₀‖ + ‖(r-r₀) • v₀‖ := by rw [hsum]; exact norm_sub_le _ _
      _ ≤ 4*δ := by rw [norm_smul, Real.norm_eq_abs, hv₀, mul_one]; linarith
  rw [dist_eq_norm, mul_comm]
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans hs

/-- Unit frequency ball mass of the actual annular radial pushforward,
bounded by a single directional cap and its radial intersection length.
No inverse direction selector is required. -/
theorem projection_radial_pushforward_ball (ν : Measure Ω) [SFinite ν]
    (v : Ω → E) (hv : Measurable v) (hunit : ∀ ω, ‖v ω‖ = 1)
    {b B δ : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (y : E)
    (hg : Measurable (fun p : Ω × ℝ => p.2 • v p.1))
    (L : ℝ≥0∞) (hcap : ∀ ω, ν (v ⁻¹' Metric.closedBall (v ω) (4*δ/b)) ≤ L) :
    ((ν.prod (volume.restrict (Icc b B))).map (fun p : Ω × ℝ => p.2 • v p.1))
      (Metric.closedBall y δ) ≤ L * ENNReal.ofReal (4*δ) := by
  let D : Set (Ω × ℝ) := (fun p : Ω × ℝ => p.2 • v p.1) ⁻¹' Metric.closedBall y δ
  have hD : MeasurableSet D := hg Metric.isClosed_closedBall.measurableSet
  rw [Measure.map_apply hg Metric.isClosed_closedBall.measurableSet]
  change (ν.prod (volume.restrict (Icc b B))) D ≤ _
  rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict, Measure.restrict_apply hD]
  by_cases hex : (D ∩ (univ ×ˢ Icc b B)).Nonempty
  · obtain ⟨p₀,hp₀⟩ := hex
    let A := v ⁻¹' Metric.closedBall (v p₀.1) (4*δ/b)
    let J := Icc (p₀.2-2*δ) (p₀.2+2*δ)
    have hsub : D ∩ (univ ×ˢ Icc b B) ⊆ A ×ˢ J := by
      intro p hp
      have h := projection_radial_ball_drift (v p.1) (v p₀.1) y
        (hunit _) (hunit _) hb hp.2.2.1 hp₀.2.2.1 hp.1 hp₀.1
      exact ⟨h.2, ⟨by have hh := abs_le.mp h.1; change p₀.2-2*δ ≤ p.2; linarith,
        by have hh := abs_le.mp h.1; change p.2 ≤ p₀.2+2*δ; linarith⟩⟩
    calc
      _ ≤ (ν.prod volume) (A ×ˢ J) := measure_mono hsub
      _ = ν A * volume J := Measure.prod_prod _ _
      _ ≤ L * ENNReal.ofReal (4*δ) := by
        have hJ : volume J = ENNReal.ofReal (4*δ) := by
          dsimp [J]; rw [Real.volume_Icc]; congr 1; ring
        rw [hJ]
        exact mul_le_mul_right' (hcap _) _
  · rw [Set.not_nonempty_iff_eq_empty.mp hex, measure_empty]
    exact zero_le _

/-- The radial cap estimate uses the lower radius cutoff only where
the original spherical Frostman hypothesis actually holds. Large
caps instead use the subprobability bound. -/
theorem projection_radial_frostman_ball (ν : Measure Ω) [SFinite ν]
    (v : Ω → E) (hv : Measurable v) (hunit : ∀ ω, ‖v ω‖ = 1)
    {b B rmin C S : ℝ} (hb : 0 < b) (hC : 1 ≤ C) (hS : 0 ≤ S)
    (hmin : rmin ≤ 4/b)
    (hν : ν univ ≤ 1) (y : E)
    (hg : Measurable (fun p : Ω × ℝ => p.2 • v p.1))
    (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
      ν (v ⁻¹' Metric.closedBall (v ω) r) ≤ ENNReal.ofReal (C*r^S)) :
    ((ν.prod (volume.restrict (Icc b B))).map (fun p : Ω × ℝ => p.2 • v p.1))
      (Metric.closedBall y 1) ≤ ENNReal.ofReal (4*C*4^S*b^(-S)) := by
  have hcap' (ω : Ω) : ν (v ⁻¹' Metric.closedBall (v ω) (4/b)) ≤
      ENNReal.ofReal (C*(4/b)^S) := by
    by_cases h : 4/b ≤ 1
    · exact hcap ω _ hmin h
    · have hpow : 1 ≤ (4/b)^S := by
        rw [← Real.one_rpow S]
        exact Real.rpow_le_rpow (by norm_num) (le_of_lt (lt_of_not_ge h)) hS
      have hprod : 1 ≤ C*(4/b)^S := by nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hpow)]
      exact (measure_mono (subset_univ _)).trans (hν.trans (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hprod))
  have h := projection_radial_pushforward_ball ν v hv hunit (B := B) hb (by norm_num : (0:ℝ) ≤ 1)
    y hg (ENNReal.ofReal (C*(4/b)^S)) (by simpa using hcap')
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (le_trans zero_le_one hC) (by positivity))]
  congr 1
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 4) hb.le, Real.rpow_neg hb.le, div_eq_mul_inv]
  ring

/-- For the half-open (possibly truncated) radial shell, the actual
unit-ball mass bound and a unit-scale local smoothing inequality
combine to give the half-dimensional annular energy bound. The
spatial smoothing and spatial Fourier estimate are explicit inputs. -/
theorem projection_actual_annulus_energy [SecondCountableTopology E]
    (ν : Measure Ω) [IsFiniteMeasure ν] (v : Ω → E) (hv : Measurable v)
    (hunit : ∀ ω, ‖v ω‖ = 1)
    {b B rmin C K d S : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C) (hS : 0 ≤ S)
    (hK : 0 ≤ K) (hd : d ≤ 2*S) (hmin : rmin ≤ 4/b) (hν : ν univ ≤ 1)
    (hg : Measurable (fun p : Ω × ℝ => p.2 • v p.1))
    (hcap : ∀ ω r, rmin ≤ r → r ≤ 1 →
      ν (v ⁻¹' Metric.closedBall (v ω) r) ≤ ENNReal.ofReal (C*r^S))
    (τ : Measure E) [SFinite τ] (F G : E → ℝ≥0∞) (hG : Measurable G)
    (C₀ : ℝ≥0∞)
    (hlocal : ∀ x, F x ≤ C₀ * ∫⁻ z in Metric.closedBall x 1, G z ∂τ)
    (henergy : ∫⁻ z, G z ∂τ ≤ ENNReal.ofReal (K*b^(d-S))) :
    (∫⁻ x, F x ∂((ν.prod (volume.restrict (Ioc b B))).map
      (fun p : Ω × ℝ => p.2 • v p.1))) ≤
      C₀ * ENNReal.ofReal (K*(4*C*4^S)) := by
  let ρ := (ν.prod (volume.restrict (Ioc b B))).map (fun p : Ω × ℝ => p.2 • v p.1)
  have hdom : ρ ≤ (ν.prod (volume.restrict (Icc b B))).map
      (fun p : Ω × ℝ => p.2 • v p.1) := by
    apply Measure.map_mono _ hg
    rw [← Measure.restrict_univ (μ := ν), Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_mono_set _ (Set.prod_mono subset_rfl Ioc_subset_Icc_self)
  haveI : IsFiniteMeasure (volume.restrict (Ioc b B)) := ⟨by simp⟩
  haveI : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hm (y : E) : ρ (Metric.closedBall y 1) ≤
      ENNReal.ofReal ((4*C*4^S)*b^(-S)) := by
    exact (hdom _).trans (projection_radial_frostman_ball ν v hv hunit
      (lt_of_lt_of_le zero_lt_one hb) hC hS hmin hν y hg hcap)
  have h := projection_ball_kernel_energy ρ τ F G hG hlocal hm henergy
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_left' (projection_half_dimension_annulus_le hK (by positivity) hb hd) C₀

end RadialCaps

/-- Exact dyadic radial partition after pushforward. The first interval
has unit length; subsequent shells are disjoint half-open intervals
with lower radius at least one. -/
theorem projection_dyadic_radial_partition
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) [SFinite ν] (g : Ω × ℝ → E) (hg : Measurable g) (N : ℕ) :
    (ν.prod (volume.restrict (Ioc 0 ((2:ℝ)^N)))).map g =
      (ν.prod (volume.restrict (Ioc 0 1))).map g +
      ∑ j ∈ Finset.range N,
        (ν.prod (volume.restrict (Ioc ((2:ℝ)^j) (2^(j+1))))).map g := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpow : (2:ℝ)^N ≤ 2^(N+1) := by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]
    have hp : (0:ℝ) ≤ 2^N := by positivity
    have hd : Disjoint (Ioc (0:ℝ) (2^N)) (Ioc (2^N) (2^(N+1))) := by
      rw [Set.disjoint_left]
      intro x h₁ h₂
      exact (not_lt_of_ge h₁.2) h₂.1
    rw [← Ioc_union_Ioc_eq_Ioc hp hpow, Measure.restrict_union hd measurableSet_Ioc,
      Measure.prod_add, Measure.map_add _ _ hg, ih, Finset.sum_range_succ, add_assoc]

/-- The radial near-zero part is controlled by the total directional
mass, regardless of the image function. -/
theorem projection_radial_near_mass {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) [SFinite ν] (g : Ω × ℝ → E) (hg : Measurable g) :
    ((ν.prod (volume.restrict (Ioc (0:ℝ) 1))).map g) univ = ν univ := by
  rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
  simp

/-- Exact truncated dyadic partition. There is no overshoot of the
fixed bandwidth even if the last dyadic annulus is incomplete. -/
theorem projection_truncated_radial_partition
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) [SFinite ν] (g : Ω × ℝ → E) (hg : Measurable g)
    (N : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (ν.prod (volume.restrict (Ioc 0 (min ((2:ℝ)^N) L)))).map g =
      (ν.prod (volume.restrict (Ioc 0 (min 1 L)))).map g +
      ∑ j ∈ Finset.range N,
        (ν.prod (volume.restrict (Ioc (min ((2:ℝ)^j) L) (min (2^(j+1)) L)))).map g := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpow : (2:ℝ)^N ≤ 2^(N+1) := by rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) N]
    have hp : (0:ℝ) ≤ min (2^N) L := le_min (by positivity) hL
    have hp' : min ((2:ℝ)^N) L ≤ min (2^(N+1)) L := min_le_min_right _ hpow
    have hd : Disjoint (Ioc (0:ℝ) (min (2^N) L)) (Ioc (min (2^N) L) (min (2^(N+1)) L)) := by
      rw [Set.disjoint_left]
      intro x h₁ h₂
      exact (not_lt_of_ge h₁.2) h₂.1
    rw [← Ioc_union_Ioc_eq_Ioc hp hp', Measure.restrict_union hd measurableSet_Ioc,
      Measure.prod_add, Measure.map_add _ _ hg, ih, Finset.sum_range_succ, add_assoc]

theorem projection_truncated_radial_near_mass {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) [SFinite ν] (g : Ω × ℝ → E) (hg : Measurable g) (L : ℝ) :
    ((ν.prod (volume.restrict (Ioc (0:ℝ) (min 1 L)))).map g) univ ≤ ν univ := by
  rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
  calc
    _ ≤ ν univ * 1 := mul_le_mul_left' (by
      rw [sub_zero]
      exact (ENNReal.ofReal_le_ofReal (min_le_left 1 L)).trans_eq ENNReal.ofReal_one) _
    _ = _ := mul_one _

/-- When the Fourier carrier energy has a unit pointwise bound, and
each annulus satisfies the verified smoothing bound, summing at a
fixed bandwidth leaves only the constant near mass and the finite
annular cost. -/
theorem projection_truncated_energy_budget
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) [SFinite ν] (g : Ω × ℝ → E) (hg : Measurable g)
    (F : E → ℝ≥0∞) (hF : ∀ x, F x ≤ 1)
    (N : ℕ) {L : ℝ} (hL : 0 ≤ L) (hN : L ≤ (2:ℝ)^N)
    (A : ℝ≥0∞)
    (hs : ∀ j ∈ Finset.range N, (∫⁻ x, F x
      ∂((ν.prod (volume.restrict (Ioc (min ((2:ℝ)^j) L) (min (2^(j+1)) L)))).map g)) ≤ A) :
    (∫⁻ x, F x ∂((ν.prod (volume.restrict (Ioc 0 L))).map g)) ≤ ν univ + N*A := by
  apply projection_annular_frequency_budget _ _ _ F N _ hF
    (projection_truncated_radial_near_mass ν g hg L) hs
  have h := projection_truncated_radial_partition ν g hg N hL
  rw [min_eq_right hN] at h
  exact le_of_eq h

end Falconer
