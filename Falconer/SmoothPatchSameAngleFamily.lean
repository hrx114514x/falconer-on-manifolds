import Falconer.SmoothPatchFamilyTwoDirectionTransfer
import Falconer.SmoothPatchSameAngleBothPins
open Set Metric MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace Topology
namespace Falconer
section BothPins
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [CompleteSpace H] [MeasurableSpace H]

/-- The same oriented parameter (not independently chosen reverse
parameter) is used at BOTH endpoints, exactly as the two masks in (A).
At the second pin the actual eikonal velocity is the negative original
Log direction. Distances of two such velocities are unchanged by the
sign. -/
theorem smoothPatch_actual_same_angle_pointwise_family_available
    (G : H → H →L[ℝ] H) (Log : H × H → H) (D Φ : H × H → ℝ)
    (O U : Set H) (hO : IsOpen O) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ U))
    (hSphere : ∀ q : H, ‖q‖ = 1 → q ∈ O)
    (A B : Set H) (hA : IsCompact A) (hB : IsCompact B)
    (hAU : A ⊆ U) (hBU : B ⊆ U)
    (w : H → H → H)
    (hrow : ∀ x ∈ A, ∀ y ∈ B,
      HasFDerivAt (fun u => D (u,y))
        (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x ∧
      HasFDerivAt (fun v => D (x,v))
        (-(innerSL ℝ (G y (smoothPatchMetricDirection G Log (y,x))))) y)
    (hpos : ∀ x ∈ A, ∀ y ∈ B, 0 < coordinateMetricSpeed G x (Log (x,y)) ∧
      0 < coordinateMetricSpeed G y (Log (y,x)))
    (hW : ∀ x ∈ A, ∀ y ∈ B,
      ‖w x y‖ = 1 ∧ D (x,y) = Φ (w x y,y)-Φ (w x y,x) ∧
      (∀ᶠ u in 𝓝 x, Φ (w x y,y)-Φ (w x y,u) ≤ D (u,y)) ∧
      (∀ᶠ v in 𝓝 y, Φ (w x y,v)-Φ (w x y,x) ≤ D (x,v)))
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ΓN : ℕ→Set (H×H)) (hΓ : ∀ N,ΓN N⊆A×ˢB)
    (S : ℝ) (hS : 0 ≤ S)
    (havail : radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν
      (radialLogDirection Log) (radialLogDirection Log)) ΓN S) :
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν w (fun y x => w x y)) ΓN S := by
  let K := A ∪ B
  have hK : IsCompact K := hA.union hB
  have hKU : K ⊆ U := union_subset hAU hBU
  obtain ⟨m,hm,M,hM,hcmp⟩ := coordinateMetricSpeed_bounds_of_compact_positive hK
    (hG.continuousOn.mono hKU) (fun x hx => hp x (hKU hx))
  obtain ⟨L,hL,hLip⟩ := smoothPatch_eikonal_velocity_uniform G Φ O U K hO hU hK hKU hSphere hG hp hΦ
  let C := max 1 (2*M*L)
  have hvel (x y : H) (hx : x ∈ A) (hy : y ∈ B) :
      smoothPatchEikonalVelocity G Φ (w x y,x) = smoothPatchMetricDirection G Log (x,y) ∧
      smoothPatchEikonalVelocity G Φ (w x y,y) = -smoothPatchMetricDirection G Log (y,x) := by
    obtain ⟨hw,he,hdomx,hdomy⟩ := hW x hx y hy
    have hd (p : H) (hp' : p ∈ U) : DifferentiableAt ℝ (fun z => Φ (w x y,z)) p := by
      have hh := hΦ.contDiffAt ((hO.prod hU).mem_nhds
        (show (w x y,p) ∈ O ×ˢ U from ⟨hSphere _ hw,hp'⟩))
      exact (hh.comp p (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
    obtain ⟨hrowx,hrowy⟩ := hrow x hx y hy
    obtain ⟨hcovx,hcovy⟩ := smoothPatch_common_phase_log_covectors G Log D Φ (w x y) x y
      hrowx hrowy _ _ (hd x (hAU hx)).hasFDerivAt (hd y (hBU hy)).hasFDerivAt hdomx hdomy he
    refine ⟨smoothPatch_eikonal_velocity_of_covector G Φ _ x _ (hp x (hAU hx)) hcovx,?_⟩
    apply smoothPatch_eikonal_velocity_of_covector G Φ _ y _ (hp y (hBU hy))
    simpa only [map_neg] using hcovy
  apply smoothPatch_radialAvailableFamily_pointwise_two_direction_transfer μ ν ΓN
    (radialLogDirection Log) (radialLogDirection Log) w (fun y x => w x y) S C hS
    (le_max_left _ _) _ _ havail
  · intro N x y z hxy' hxz'
    have hxy := hΓ N hxy'
    have hxz := hΓ N hxz'
    have hh := smoothPatch_common_parameter_pin_lipschitz G Φ Log x y z (w x y) (w x z)
      L M hL.le hM (fun v => (hcmp x (Or.inl hxy.1) v).2)
      (hLip x (Or.inl hxy.1) _ _ (hW x hxy.1 y hxy.2).1 (hW x hxz.1 z hxz.2).1)
      (hvel x y hxy.1 hxy.2).1 (hvel x z hxz.1 hxz.2).1
      (hpos x hxy.1 y hxy.2).1 (hpos x hxz.1 z hxz.2).1
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro N y x z hxy' hzy'
    have hxy := hΓ N hxy'
    have hzy := hΓ N hzy'
    have hh := hLip y (Or.inr hxy.2) (w x y) (w z y)
      (hW x hxy.1 y hxy.2).1 (hW z hzy.1 y hzy.2).1
    rw [(hvel x y hxy.1 hxy.2).2,(hvel z y hzy.1 hzy.2).2,dist_neg_neg,dist_eq_norm] at hh
    have hxyP := (hpos x hxy.1 y hxy.2).2
    have hzyP := (hpos z hzy.1 y hzy.2).2
    have hnorm := radial_euclid_norm_metric_lipschitz G y hM (fun v => (hcmp y (Or.inr hxy.2) v).2)
      (smoothPatchMetricDirection G Log (y,x)) (smoothPatchMetricDirection G Log (y,z))
      (radialMetricNorm_unit G y _ hxyP) (radialMetricNorm_unit G y _ hzyP)
    have hEx : radialEuclidNorm (smoothPatchMetricDirection G Log (y,x)) = radialLogDirection Log y x :=
      radialEuclidNorm_metric G y _ hxyP
    have hEz : radialEuclidNorm (smoothPatchMetricDirection G Log (y,z)) = radialLogDirection Log y z :=
      radialEuclidNorm_metric G y _ hzyP
    rw [hEx,hEz] at hnorm
    change dist (radialLogDirection Log y x) (radialLogDirection Log y z) ≤ C*dist (w x y) (w z y)
    rw [dist_eq_norm]
    exact (hnorm.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
end BothPins
end Falconer
