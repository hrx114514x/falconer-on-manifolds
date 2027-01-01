import Falconer.SmoothPatchEikonalVelocity
import Falconer.SmoothPatchCommonLogCovectors
import Falconer.SmoothPatchMetricEuclideanTransfer
import Falconer.RadialEuclideanTwoCap
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]
/-- At a genuinely positive max, recover the actual directional Log
from the common parameter. There is no identification of terminal
coordinate velocities at distinct points. -/
theorem smoothPatch_common_phase_log_velocity
    (G : E → E →L[ℝ] E) (Log : E × E → E) (D : E × E → ℝ)
    (Φ : E × E → ℝ) (q x y : E)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hx : HasFDerivAt (fun u => D (u,y))
      (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x)
    (hΦx : DifferentiableAt ℝ (fun u => Φ (q,u)) x)
    (hdomx : ∀ᶠ u in 𝓝 x, Φ (q,y)-Φ (q,u) ≤ D (u,y))
    (he : D (x,y) = Φ (q,y)-Φ (q,x)) :
    smoothPatchEikonalVelocity G Φ (q,x) = smoothPatchMetricDirection G Log (x,y) := by
  have hdx : HasFDerivAt (fun u => Φ (q,y)-Φ (q,u))
      (-(fderiv ℝ (fun u => Φ (q,u)) x)) x := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (Φ (q,y)) x).sub hΦx.hasFDerivAt
  have hh := smoothPatch_touching_deriv_eq _ _ x _ _ hx hdx hdomx he
  exact smoothPatch_eikonal_velocity_of_covector G Φ q x _ hp (neg_injective hh.symm)

/-- If the two hits use potentially different actual common parameters,
the fixed-pin Log directions satisfy the uniform cap enlargement bound.
The lower norm of velocity is obtained from the real metric speed unit
law, so normalization never differentiates at zero. -/
theorem smoothPatch_common_parameter_pin_lipschitz
    (G : E → E →L[ℝ] E) (Φ : E × E → ℝ) (Log : E × E → E)
    (x y z q q' : E) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 < M)
    (hMup : ∀ v : E, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (hVel : dist (smoothPatchEikonalVelocity G Φ (q,x)) (smoothPatchEikonalVelocity G Φ (q',x)) ≤ L*dist q q')
    (hy : smoothPatchEikonalVelocity G Φ (q,x) = smoothPatchMetricDirection G Log (x,y))
    (hz : smoothPatchEikonalVelocity G Φ (q',x) = smoothPatchMetricDirection G Log (x,z))
    (hry : 0 < coordinateMetricSpeed G x (Log (x,y)))
    (hrz : 0 < coordinateMetricSpeed G x (Log (x,z))) :
    dist (radialLogDirection Log x y) (radialLogDirection Log x z) ≤ (2*M*L)*dist q q' := by
  have huy : coordinateMetricSpeed G x (smoothPatchMetricDirection G Log (x,y)) = 1 :=
    radialMetricNorm_unit G x _ hry
  have huz : coordinateMetricSpeed G x (smoothPatchMetricDirection G Log (x,z)) = 1 :=
    radialMetricNorm_unit G x _ hrz
  have hnorm := radial_euclid_norm_metric_lipschitz G x hM hMup
    (smoothPatchMetricDirection G Log (x,y)) (smoothPatchMetricDirection G Log (x,z)) huy huz
  have hEy : radialEuclidNorm (smoothPatchMetricDirection G Log (x,y)) = radialLogDirection Log x y :=
    radialEuclidNorm_metric G x _ hry
  have hEz : radialEuclidNorm (smoothPatchMetricDirection G Log (x,z)) = radialLogDirection Log x z :=
    radialEuclidNorm_metric G x _ hrz
  rw [hEy,hEz] at hnorm
  rw [hy,hz,dist_eq_norm] at hVel
  rw [dist_eq_norm]
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hVel (by positivity)).trans_eq (by ring))

/-- Actual common angle cap readiness for the original retained relation.
The only phase information is the genuine positive touching values and
their local upper bound. All geometric comparison constants are derived
from the smooth phase and compact metric collar. -/
theorem smoothPatch_actual_common_angle_available
    (G : E → E →L[ℝ] E) (Log : E × E → E) (D Φ : E × E → ℝ)
    (O U : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ U))
    (hSphere : ∀ q : E, ‖q‖ = 1 → q ∈ O)
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hAU : A ⊆ U) (hBU : B ⊆ U)
    (w : E → E → E)
    (hrow : ∀ x y, (x,y) ∈ A ×ˢ B ∪ B ×ˢ A →
      HasFDerivAt (fun u => D (u,y))
        (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x)
    (hpos : ∀ x y, (x,y) ∈ A ×ˢ B ∪ B ×ˢ A → 0 < coordinateMetricSpeed G x (Log (x,y)))
    (hW : ∀ x y, (x,y) ∈ A ×ˢ B ∪ B ×ˢ A →
      ‖w x y‖ = 1 ∧ D (x,y) = Φ (w x y,y)-Φ (w x y,x) ∧
      ∀ᶠ u in 𝓝 x, Φ (w x y,y)-Φ (w x y,u) ≤ D (u,y))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : ℝ) (hS : 0 ≤ S)
    (havail : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν
      (radialLogDirection Log) (radialLogDirection Log)) (A ×ˢ B) S) :
    radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν w w) (A ×ˢ B) S := by
  let K := A ∪ B
  have hK : IsCompact K := hA.union hB
  have hKU : K ⊆ U := union_subset hAU hBU
  obtain ⟨m,hm,M,hM,hcmp⟩ := coordinateMetricSpeed_bounds_of_compact_positive hK
    (hG.continuousOn.mono hKU) (fun x hx => hp x (hKU hx))
  obtain ⟨L,hL,hLip⟩ := smoothPatch_eikonal_velocity_uniform G Φ O U K hO hU hK hKU hSphere hG hp hΦ
  let C := max 1 (2*M*L)
  have hvel (x y : E) (hxy : (x,y) ∈ A ×ˢ B ∪ B ×ˢ A) :
      smoothPatchEikonalVelocity G Φ (w x y,x) = smoothPatchMetricDirection G Log (x,y) := by
    have hxK : x ∈ K := by rcases hxy with h|h; exact Or.inl h.1; exact Or.inr h.1
    obtain ⟨hw,he,hdom⟩ := hW x y hxy
    have hdiff : DifferentiableAt ℝ (fun z => Φ (w x y,z)) x := by
      have hh := hΦ.contDiffAt ((hO.prod hU).mem_nhds (show (w x y,x) ∈ O ×ˢ U from ⟨hSphere _ hw,hKU hxK⟩))
      exact (hh.comp x (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
    exact smoothPatch_common_phase_log_velocity G Log D Φ _ x y (hp x (hKU hxK))
      (hrow x y hxy) hdiff hdom he
  have hpair (x y z : E) (hxy : (x,y) ∈ A ×ˢ B ∪ B ×ˢ A)
      (hxz : (x,z) ∈ A ×ˢ B ∪ B ×ˢ A) :
      dist (radialLogDirection Log x y) (radialLogDirection Log x z) ≤ C*dist (w x y) (w x z) := by
    have hxK : x ∈ K := by rcases hxy with h|h; exact Or.inl h.1; exact Or.inr h.1
    have hh := smoothPatch_common_parameter_pin_lipschitz G Φ Log x y z (w x y) (w x z) L M hL.le hM
      (fun v => (hcmp x hxK v).2) (hLip x hxK _ _ (hW x y hxy).1 (hW x z hxz).1)
      (hvel x y hxy) (hvel x z hxz) (hpos x y hxy) (hpos x z hxz)
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  apply smoothPatch_radialAvailable_direction_transfer μ ν (A ×ˢ B) (radialLogDirection Log) w S C hS
    (le_max_left _ _) _ _ havail
  · intro x y z hxy hxz
    exact hpair x y z (Or.inl hxy) (Or.inl hxz)
  · intro y x z hxy hzy
    exact hpair y x z (Or.inr ⟨hxy.2,hxy.1⟩) (Or.inr ⟨hzy.2,hzy.1⟩)


end Falconer
