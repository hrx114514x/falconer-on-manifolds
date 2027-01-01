import Falconer.SmoothPatchCapMass

/-! The integrated cap moment uses the original probability laws with
null complements of the separated supports. Geometry is only required
on the supports, not on arbitrary ambient pairs. -/
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer

variable {X Y H G : Type*}
  [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y]
  [PseudoMetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [PseudoMetricSpace G]

theorem smoothPatch_cap_mean_supported (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (hA : μ Aᶜ = 0)
    (π : Y × X → H) (hπ : Measurable π)
    (r s t K C : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hst : t < s)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hF : ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal (K*a^t))
    (hgeom : ∀ x ∈ A, ∀ z ∈ A, ν {y | dist (π (y,x)) (π (y,z)) ≤ r} ≤
      ENNReal.ofReal C * smoothPatchKernel r s x z)
    (x : X) (hx : x ∈ A) :
    ∫⁻ y, μ {z | dist (π (y,x)) (π (y,z)) ≤ r} ∂ν ≤
      ENNReal.ofReal (C*K*r^t*(2:ℝ)^t/(1-(2:ℝ)^(t-s))) := by
  let B : Set (Y × X) := {p | dist (π (p.1,x)) (π p) ≤ r}
  have hB : MeasurableSet B :=
    measurableSet_le ((hπ.comp (measurable_fst.prodMk measurable_const)).dist hπ)
      measurable_const
  have hk : Measurable (smoothPatchKernel r s x) :=
    (measurable_const : Measurable (fun _ : X => (1:ℝ≥0∞))).ite
      (measurableSet_le (continuous_const.dist continuous_id).measurable measurable_const)
      ((ENNReal.continuous_ofReal.measurable).comp
        ((measurable_const.div (continuous_const.dist continuous_id).measurable).pow_const _))
  have hae : ∀ᵐ z ∂μ, z ∈ A := ae_iff.mpr hA
  calc
    _ = (ν.prod μ) B := (Measure.prod_apply hB).symm
    _ = ∫⁻ z, ν {y | dist (π (y,x)) (π (y,z)) ≤ r} ∂μ := Measure.prod_apply_symm hB
    _ ≤ ∫⁻ z, ENNReal.ofReal C * smoothPatchKernel r s x z ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hae] with z hz
      exact hgeom x hx z hz
    _ = ENNReal.ofReal C * ∫⁻ z, smoothPatchKernel r s x z ∂μ :=
      lintegral_const_mul _ hk
    _ ≤ _ := by
      refine (mul_le_mul_left' (smoothPatchKernel_integral μ r s t K hr ht hst hK hF x) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC]
      congr 1; ring

variable [PseudoMetricSpace Y]

/-- The two-cap geometry is needed only for x,z in the original first
support and y in the original second support. -/
theorem smoothPatch_cap_mean_from_supported_geometry
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set X) (hA : μ Aᶜ = 0)
    (S : Set Y) (π : Y × X → H) (hπ : Measurable π) (ρ : X → Y → G)
    (r s t Kx Ky L M T : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hst : t < s)
    (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky) (hL : 0 < L) (hM : 0 < M) (hT : 1 ≤ T)
    (hFx : ∀ x : X, ∀ a : ℝ, 0 < a →
      μ (closedBall x a) ≤ ENNReal.ofReal (Kx*a^t))
    (hFy : ∀ y : Y, ∀ a : ℝ, 0 < a →
      ν (closedBall y a) ≤ ENNReal.ofReal (Ky*a^s))
    (hInv : ∀ x ∈ A, ∀ y ∈ S, ∀ w ∈ S, dist y w ≤ L * dist (ρ x y) (ρ x w))
    (hS : ν Sᶜ = 0)
    (hcap : ∀ x ∈ A, ∀ z ∈ A, T*r < dist x z → ∃ v w : G, ∀ y ∈ S,
      dist (π (y,x)) (π (y,z)) ≤ r →
      dist (ρ x y) v ≤ M*(r/dist x z) ∨ dist (ρ x y) w ≤ M*(r/dist x z))
    (x : X) (hx : x ∈ A) :
    ∫⁻ y, μ {z | dist (π (y,x)) (π (y,z)) ≤ r} ∂ν ≤
      ENNReal.ofReal ((max (T^s) (2*Ky*(2*L*M)^s))*Kx*r^t*(2:ℝ)^t/(1-(2:ℝ)^(t-s))) := by
  apply smoothPatch_cap_mean_supported μ ν A hA π hπ r s t Kx _ hr ht hst hKx
    (le_trans (Real.rpow_nonneg (by linarith : 0 ≤ T) _) (le_max_left _ _)) hFx _ x hx
  intro x' hx' z hz
  apply smoothPatch_two_point_large_separation ν S _ (ρ x') x' z r s Ky L M T hr.le
    (ht.trans_lt hst) hKy hL hM hT hFy (hInv x' hx') hS
  intro hd
  obtain ⟨v,w,hvw⟩ := hcap x' hx' z hz hd
  exact ⟨v,w,fun y hy hys => hvw y hys hy⟩

end Falconer
