import Falconer.NormalBallMinimum
import Falconer.RadialLength

/-! Abstract calibration with an exit margin. No manifold path space is selected. -/
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace Falconer

theorem abs_scalar_increment_le_length {a b : ℝ} (hab : a ≤ b)
    {F d speed : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (d t) t)
    (hi : IntervalIntegrable d volume a b)
    (hs : IntervalIntegrable speed volume a b)
    (hb : ∀ t ∈ Ioo a b, |d t| ≤ speed t) :
    |F b - F a| ≤ ∫ t in a..b, speed t := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hd hi
  have h₁ := intervalIntegral.integral_mono_on_of_le_Ioo hab hi hs
    (fun t ht ↦ (le_abs_self _).trans (hb t ht))
  have h₂ := intervalIntegral.integral_mono_on_of_le_Ioo hab hi.neg hs
    (fun t ht ↦ (neg_le_abs _).trans (hb t ht))
  rw [hf] at h₁
  change (∫ u in a..b, -(d u)) ≤ _ at h₂
  rw [intervalIntegral.integral_neg, hf] at h₂
  exact abs_le.mpr ⟨by linarith, h₁⟩

theorem phase_competitor_length_of_exit_margin
    {X : Type*} [TopologicalSpace X] {U D : Set X}
    (hU : IsOpen U) (hD : closure U ⊆ D)
    {γ : ℝ → X} {a b A B : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (ha : γ a ∈ U)
    (hm : A ≤ B) {speed : ℝ → ℝ}
    (hi : IntervalIntegrable speed volume a b)
    (hn : ∀ t ∈ Icc a b, 0 ≤ speed t)
    (hinside : MapsTo γ (Icc a b) D → A ≤ ∫ t in a..b, speed t)
    (hexit : ∀ c ∈ Icc a b, γ c ∈ closure U → γ c ∉ U →
      MapsTo γ (Icc a c) D → B ≤ ∫ t in a..c, speed t) :
    A ≤ ∫ t in a..b, speed t := by
  by_cases h : MapsTo γ (Icc a b) U
  · exact hinside (fun t ht ↦ hD (subset_closure (h ht)))
  · have hout : ∃ t ∈ Icc a b, γ t ∉ U := by
      unfold MapsTo at h
      push_neg at h
      exact h
    obtain ⟨c,hc,hpre,hcl,hco⟩ := exists_first_exit hU hγ ha hout
    have hmaps : MapsTo γ (Icc a c) D := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hh
      · exact hD hcl
      · exact hD (subset_closure (hpre t ⟨ht.1,hh⟩))
    exact hm.trans ((hexit c ⟨hc.1.le,hc.2⟩ hcl hco hmaps).trans
      (intervalLength_prefix_le hc.1.le hc.2 hi hn))

theorem phase_path_cost_infimum
    {P : Type*} (cost : P → ℝ) (phase : ℝ)
    (hcal : ∀ p, |phase| ≤ cost p)
    (ray : P) (hray : cost ray = |phase|) :
    sInf (cost '' (univ : Set P)) = |phase| :=
  radial_path_cost_infimum cost hcal ray hray

theorem projected_displacement_le_length
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b m : ℝ} (hab : a ≤ b) (hm : 0 ≤ m)
    {γ v : ℝ → E} {speed : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (hs : IntervalIntegrable speed volume a b)
    (hb : ∀ t ∈ Ioo a b, m * ‖v t‖ ≤ speed t) :
    m * ‖γ b - γ a‖ ≤ ∫ t in a..b, speed t := by
  let z := γ b - γ a
  by_cases hz : z = 0
  · change m * ‖z‖ ≤ _
    rw [hz, norm_zero, mul_zero]
    have hzero : IntervalIntegrable (fun _ : ℝ ↦ (0:ℝ)) volume a b :=
      intervalIntegrable_const
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo hab hzero hs (fun t ht ↦
      (mul_nonneg hm (norm_nonneg _)).trans (hb t ht))
  let u := ‖z‖⁻¹ • z
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hzn]
  let L : E →L[ℝ] ℝ := m • innerSL ℝ u
  have hproj : L z = m * ‖z‖ := by
    change m * ⟪u,z⟫_ℝ = m * ‖z‖
    rw [show u = ‖z‖⁻¹ • z from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
    congr 1
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hzn, one_mul]
  have hcal := abs_scalar_increment_le_length hab (L.continuous.comp_continuousOn hγ)
    (fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hd t ht))
    ((uIcc_of_le hab ▸ L.continuous.comp_continuousOn hv).intervalIntegrable)
    hs (fun t ht ↦ by
      change |m * ⟪u,v t⟫_ℝ| ≤ speed t
      rw [abs_mul, abs_of_nonneg hm]
      have hh := abs_real_inner_le_norm u (v t)
      rw [hu, one_mul] at hh
      exact (mul_le_mul_of_nonneg_left hh hm).trans (hb t ht))
  change |L (γ b) - L (γ a)| ≤ _ at hcal
  rw [← map_sub, show γ b - γ a = z from rfl, hproj,
    abs_of_nonneg (mul_nonneg hm (norm_nonneg _))] at hcal
  exact hcal

theorem projected_exit_margin_le_length
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b m r R : ℝ} (hab : a ≤ b) (hm : 0 ≤ m)
    {γ v : ℝ → E} {speed : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (v t) t)
    (hs : IntervalIntegrable speed volume a b)
    (hb : ∀ t ∈ Ioo a b, m * ‖v t‖ ≤ speed t)
    (ha : ‖γ a‖ ≤ r) (hR : R ≤ ‖γ b‖) :
    m * (R - r) ≤ ∫ t in a..b, speed t := by
  have htri := norm_sub_norm_le (γ b) (γ a)
  have hdis : R - r ≤ ‖γ b - γ a‖ := by linarith
  exact (mul_le_mul_of_nonneg_left hdis hm).trans
    (projected_displacement_le_length hab hm hγ hv hd hs hb)

theorem inverse_phase_increment_le_metric_length
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    {G : ℝ → E →L[ℝ] E} {T v : ℝ → E}
    (hF : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F ⟪G t (T t),v t⟫_ℝ t)
    (hi : IntervalIntegrable (fun t ↦ ⟪G t (T t),v t⟫_ℝ) volume a b)
    (hs : IntervalIntegrable (fun t ↦ √⟪G t (v t),v t⟫_ℝ) volume a b)
    (hp : ∀ t ∈ Ioo a b, ∀ w ≠ 0, 0 < ⟪G t w,w⟫_ℝ)
    (hsy : ∀ t ∈ Ioo a b, ∀ w z, ⟪G t w,z⟫_ℝ = ⟪G t z,w⟫_ℝ)
    (hu : ∀ t ∈ Ioo a b, ⟪G t (T t),T t⟫_ℝ = 1) :
    |F b - F a| ≤ ∫ t in a..b, √⟪G t (v t),v t⟫_ℝ := by
  apply abs_scalar_increment_le_length hab hF hd hi hs
  intro t ht
  simpa [hu t ht] using metric_inner_abs_le (G t) (hp t ht) (hsy t ht) (T t) (v t)

theorem abs_intervalLength_eq_abs_sub_of_unit_speed {a b : ℝ} {speed : ℝ → ℝ}
    (h : ∀ t ∈ uIcc a b, speed t = 1) :
    |∫ t in a..b, speed t| = |b-a| := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const]
  simp [smul_eq_mul]

end Falconer
