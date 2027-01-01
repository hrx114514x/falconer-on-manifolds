import Falconer.GnomonicMeasure
import Falconer.GnomonicAperture
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual spherical cap mass comparison, using the exact gnomonic
density. The cap ratio is independent of its radius and pole. -/
open Metric Set MeasureTheory
open scoped ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem gnomonic_chord_le_two_norm (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (z : E) :
    ‖gnomonicChart e T z - e‖ ≤ 2*‖z‖ := by
  let b := Real.sqrt (1+‖z‖^2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hsq : b^2 = 1+‖z‖^2 := Real.sq_sqrt (by positivity)
  have hb1 : 1 ≤ b := by nlinarith
  have hb2 : b ≤ 1+‖z‖ := by
    by_contra! hb'
    have hh := pow_lt_pow_left₀ hb' (by positivity : 0 ≤ 1+‖z‖) (by decide : 2 ≠ 0)
    nlinarith [norm_nonneg z]
  have hs : 0 < b⁻¹ := inv_pos.mpr hb
  have hs1 : b⁻¹ ≤ 1 := by exact inv_le_one_of_one_le₀ hb1
  have hstep : 1-b⁻¹ ≤ ‖z‖ := by
    have h := (div_le_div_of_nonneg_left (by linarith : 0 ≤ b-1) (by norm_num : (0:ℝ)<1) hb1)
    have heq : (b-1)/b = 1-b⁻¹ := by field_simp
    rw [heq,div_one] at h
    linarith
  have hform : gnomonicChart e T z - e = (b⁻¹-1) • e + b⁻¹ • T z := by
    simp only [gnomonicChart, ← show b = Real.sqrt (1+‖z‖^2) from rfl, smul_add, sub_smul, one_smul]
    abel
  rw [hform]
  calc
    _ ≤ ‖(b⁻¹-1) • e‖ + ‖b⁻¹ • T z‖ := norm_add_le _ _
    _ = (1-b⁻¹)+b⁻¹*‖z‖ := by
      rw [norm_smul, norm_smul, he, T.norm_map, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hs1), abs_of_pos hs, mul_one, neg_sub]
    _ ≤ 2*‖z‖ := by nlinarith [mul_le_mul_of_nonneg_right hs1 (norm_nonneg z)]

theorem gnomonicSphereChart_innerCap
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) {r : ℝ} :
    gnomonicSphereChart e T he ho '' closedBall (0:E) (r/4) ⊆
      closedBall (⟨e, mem_sphere.mpr (by simpa using he)⟩ : sphere (0:V) 1) (r/2) := by
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall] at hz ⊢
  change dist (gnomonicChart e T z) e ≤ r/2
  rw [dist_eq_norm]
  rw [dist_zero_right] at hz
  linarith [gnomonic_chord_le_two_norm e T he ho z]

theorem gnomonicSphereChart_outerCap
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    closedBall (⟨e, mem_sphere.mpr (by simpa using he)⟩ : sphere (0:V) 1) r ⊆
      gnomonicSphereChart e T he ho '' closedBall (0:E) (2*r) := by
  intro w hw
  have hd : ‖(w:V)-e‖ ≤ r := by
    rw [mem_closedBall] at hw
    change dist (w:V) e ≤ r at hw
    simpa [dist_eq_norm] using hw
  have hn : ‖(w:V)‖ = 1 := by simpa [dist_zero_right] using mem_sphere.mp w.property
  have hsq : ‖(w:V)-e‖^2 = 2 - 2*⟪e,(w:V)⟫_ℝ := by
    rw [norm_sub_sq_real, hn,he,real_inner_comm]
    ring
  have hp : 0 < ⟪e,(w:V)⟫_ℝ := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hd.trans hr') 2
    nlinarith
  have hmem : w ∈ range (gnomonicSphereChart e T he ho) := by
    rw [range_gnomonicSphereChart e T he ho L hL]
    exact hp
  obtain ⟨z,rfl⟩ := hmem
  refine ⟨z,?_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  have h := norm_le_of_gnomonic_chord e T he ho z hr' hd
  linarith

theorem gnomonicSphereChart_measure_ball_bounds
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let ν := (volume : Measure V).toSphere
    let γ := gnomonicSphereChart e T he ho
    ENNReal.ofReal ((1/2:ℝ)^Module.finrank ℝ V) * volume (closedBall (0:E) s) ≤
      ν (γ '' closedBall (0:E) s) ∧
      ν (γ '' closedBall (0:E) s) ≤ volume (closedBall (0:E) s) := by
  dsimp only
  let w (z : E) := ENNReal.ofReal ((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ V)
  have heq : (volume : Measure V).toSphere
      (gnomonicSphereChart e T he ho '' closedBall (0:E) s) =
      ∫⁻ z in closedBall (0:E) s, w z ∂volume := by
    rw [← (measurableEmbedding_gnomonicSphereChart e T he ho).comap_apply,
      comap_toSphere_gnomonicSphereChart e T he ho L hL,
      withDensity_apply _ isClosed_closedBall.measurableSet]
  rw [heq]
  constructor
  · rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) isClosed_closedBall.measurableSet] with z hz
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by norm_num)
    rw [mem_closedBall, dist_zero_right] at hz
    have hb : Real.sqrt (1+‖z‖^2) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · norm_num
      · nlinarith [pow_le_pow_left₀ (norm_nonneg z) (hz.trans hs') 2]
    exact (le_inv_comm₀ (by norm_num) (by positivity)).mpr (by simpa using hb)
  · calc
      _ ≤ ∫⁻ _z in closedBall (0:E) s, (1:ℝ≥0∞) := by
        apply lintegral_mono
        intro z
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_one₀ (by positivity)
        apply inv_le_one_of_one_le₀
        exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
      _ = _ := by simp


/-- Actual chordal surface cap doubling at the radii appearing in the
mask kernel. The ratio is independent of the pole and the radius. -/
theorem sphere_cap_ratio
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (L : (ℝ × E) ≃L[ℝ] V) (hL : ∀ t z, L (t,z) = t • e + T z)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    let ν := (volume : Measure V).toSphere
    let x : sphere (0:V) 1 := ⟨e, mem_sphere.mpr (by simpa using he)⟩
    ν (closedBall x r) ≤
      ENNReal.ofReal ((2:ℝ)^Module.finrank ℝ V * 8^Module.finrank ℝ E) *
      ν (closedBall x (r/2)) := by
  dsimp only
  let ν := (volume : Measure V).toSphere
  let γ := gnomonicSphereChart e T he ho
  let x : sphere (0:V) 1 := ⟨e, mem_sphere.mpr (by simpa using he)⟩
  let d := Module.finrank ℝ V
  let n := Module.finrank ℝ E
  have hlo := (gnomonicSphereChart_measure_ball_bounds e T he ho L hL
    (s := r/4) (by positivity) (by linarith)).1
  have hup := (gnomonicSphereChart_measure_ball_bounds e T he ho L hL
    (s := 2*r) (by positivity) (by linarith)).2
  have hl : ENNReal.ofReal ((1/2:ℝ)^d) * volume (closedBall (0:E) (r/4)) ≤
      ν (closedBall x (r/2)) :=
    hlo.trans (measure_mono (gnomonicSphereChart_innerCap e T he ho))
  have hu : ν (closedBall x r) ≤ volume (closedBall (0:E) (2*r)) :=
    (measure_mono (gnomonicSphereChart_outerCap e T he ho L hL hr hr')).trans hup
  have hscale : volume (closedBall (0:E) (2*r)) =
      ENNReal.ofReal ((8:ℝ)^n) * volume (closedBall (0:E) (r/4)) := by
    rw [show 2*r = 8*(r/4) by ring]
    exact Measure.addHaar_closedBall_mul_of_pos volume (0:E) (by norm_num) (r/4)
  have hfac : ENNReal.ofReal ((2:ℝ)^d * 8^n) * ENNReal.ofReal ((1/2:ℝ)^d) =
      ENNReal.ofReal ((8:ℝ)^n) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc
      _ = ((2:ℝ)*(1/2))^d * 8^n := by rw [mul_pow]; ring
      _ = _ := by norm_num
  calc
    ν (closedBall x r) ≤ volume (closedBall (0:E) (2*r)) := hu
    _ = ENNReal.ofReal ((8:ℝ)^n) * volume (closedBall (0:E) (r/4)) := hscale
    _ = ENNReal.ofReal ((2:ℝ)^d * 8^n) *
      (ENNReal.ofReal ((1/2:ℝ)^d) * volume (closedBall (0:E) (r/4))) := by
        rw [← mul_assoc,hfac]
    _ ≤ _ := mul_le_mul_left' hl _


end
end Falconer
