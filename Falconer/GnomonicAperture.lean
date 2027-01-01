import Falconer.GnomonicJets

open scoped InnerProductSpace Topology
open Filter
namespace Falconer

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

theorem norm_le_of_gnomonic_chord (e : V) (T : E →ₗᵢ[ℝ] V)
    (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (z : E) {η : ℝ} (hη : η ≤ 1/2)
    (hc : ‖gnomonicChart e T z - e‖ ≤ η) :
    ‖z‖ ≤ (8/7 : ℝ) * η := by
  let s := (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  have heq : gnomonicChart e T z = s • (e + T z) := rfl
  have hi : ⟪gnomonicChart e T z,e⟫_ℝ = s := by
    rw [real_inner_comm, heq, real_inner_smul_right, inner_add_right,
      real_inner_self_eq_norm_sq, he, ho]
    ring
  have hd : ‖gnomonicChart e T z - e‖^2 = 2 - 2*s := by
    rw [norm_sub_sq_real, norm_gnomonicChart e T he ho, he, hi]
    ring
  have hd' : ‖gnomonicChart e T z - e‖^2 ≤ (1/2:ℝ)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hc.trans hη) _
  have hs' : 7/8 ≤ s := by linarith
  have hh : gnomonicChart e T z - e = (s - 1) • e + s • T z := by
    rw [heq, smul_add, sub_smul, one_smul]
    abel
  have hp : ‖(s-1) • e + s • T z‖^2 = ‖(s-1) • e‖^2 + (s * ‖z‖)^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho, norm_smul s (T z),
      Real.norm_eq_abs, abs_of_pos hs, T.norm_map]
    ring
  have hb : s * ‖z‖ ≤ ‖gnomonicChart e T z - e‖ := by
    rw [hh]
    by_contra! hn
    have hh' := pow_lt_pow_left₀ hn (norm_nonneg _) (by decide : 2 ≠ 0)
    nlinarith [sq_nonneg ‖(s-1) • e‖]
  have := (mul_le_mul_of_nonneg_right hs' (norm_nonneg z)).trans (hb.trans hc)
  linarith

/-- Any continuous line whose norm exceeds the cap aperture at an endpoint
gives a neighborhood of vanishing for the chart-pulled amplitude. -/
theorem eventually_zero_gnomonic_chord {Y : Type*} [Zero Y]
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (b : V → Y)
    {η t : ℝ} (hη : η ≤ 1/2) (hb : ∀ x, η < ‖x-e‖ → b x = 0)
    (line : ℝ → E) (hl : Continuous line)
    (ht : (8/7 : ℝ)*η < ‖line t‖) :
    (fun r => b (gnomonicChart e T (line r))) =ᶠ[𝓝 t] 0 := by
  filter_upwards [(Filter.Tendsto.eventually_const_lt ht hl.norm.continuousAt)] with r hr
  apply hb
  by_contra! h
  exact (not_lt_of_ge (norm_le_of_gnomonic_chord e T he ho (line r) hη h)) hr

/-- The selected-axis interval of radius three apertures leaves a strict
vanishing margin at both ends, uniformly in the transverse coordinate. -/
theorem eventually_zero_gnomonic_axis_ends {Y : Type*} [Zero Y]
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (b : V → Y)
    {η : ℝ} (hη₀ : 0 < η) (hη : η ≤ 1/2) (hb : ∀ x, η < ‖x-e‖ → b x = 0)
    (line : ℝ → E) (hl : Continuous line) (hn : ∀ t, |t| ≤ ‖line t‖) :
    ((fun r => b (gnomonicChart e T (line r))) =ᶠ[𝓝 (-(3*η))] 0) ∧
    ((fun r => b (gnomonicChart e T (line r))) =ᶠ[𝓝 (3*η)] 0) := by
  have hpos : 0 ≤ 3*η := by positivity
  have hh : (8/7 : ℝ)*η < 3*η := by linarith
  constructor
  · apply eventually_zero_gnomonic_chord e T he ho b hη hb line hl
    exact hh.trans_le (by simpa only [abs_neg, abs_of_nonneg hpos] using hn (-(3*η)))
  · apply eventually_zero_gnomonic_chord e T he ho b hη hb line hl
    exact hh.trans_le (by simpa only [abs_of_nonneg hpos] using hn (3*η))

end Falconer
