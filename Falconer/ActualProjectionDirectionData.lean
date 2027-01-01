import Falconer.ActualProjectionIntrinsicCovector
import Falconer.ActualProjectionOriginalMarkov

open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω]

/-- Decompose the actual spatial covector into its actual Euclidean
unit direction and magnitude, with the required measurable data. -/
theorem actualProjection_covector_data
    (B : Ω→E→L[ℝ]ℝ) (hB : Measurable B)
    (a : ℝ) (ha : 0<a) (hmag : ∀ w, a≤‖(InnerProductSpace.toDual ℝ E).symm (B w)‖) :
    ∃ (v : Ω→E) (c : Ω→ℝ), Measurable v ∧ Measurable c ∧
      (∀ w, ‖v w‖=1) ∧ (∀ w, a≤|c w|) ∧
      (∀ w x, B w x=c w*⟪v w,x⟫_ℝ) ∧
      (∀ w, v w=radialNormalize ((InnerProductSpace.toDual ℝ E).symm (B w))) := by
  let g := fun w => (InnerProductSpace.toDual ℝ E).symm (B w)
  let c := fun w => ‖g w‖
  let v := fun w => radialNormalize (g w)
  have hg : Measurable g := (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp hB
  have hne : ∀ w, g w≠0 := fun w => norm_pos_iff.mp (ha.trans_le (hmag w))
  have hv : Measurable v := by
    unfold v radialNormalize
    exact hg.norm.inv.smul hg
  refine ⟨v,c,hv,hg.norm,fun w => norm_radialNormalize_of_ne_zero _ (hne w),?_,?_,fun _ => rfl⟩
  · intro w; exact (hmag w).trans_eq (abs_of_nonneg (norm_nonneg _)).symm
  · intro w x
    have H : innerSL ℝ (g w)=B w := (InnerProductSpace.toDual ℝ E).apply_symm_apply _
    have he := congrArg (fun B : E→L[ℝ]ℝ => B x) H
    change ⟪g w,x⟫_ℝ=B w x at he
    rw [← he]
    change ⟪g w,x⟫_ℝ=‖g w‖*⟪‖g w‖⁻¹ • g w,x⟫_ℝ
    rw [real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne w)),one_mul]

/-- The inverse-Lipschitz actual covector parametrization transfers
the same original angular cap law, with only a fixed factor 2^S. -/
theorem actualProjection_direction_cap
    (ν : Measure (DirectionSphere E)) [IsFiniteMeasure ν] (hν : ν univ≤1)
    (v : DirectionSphere E→E)
    (hInv : ∀ w u : DirectionSphere E, dist w u≤2*dist (v w) (v u))
    {S L rmin : ℝ} (hS : 0≤S) (hL : 1≤L) (hrmin : 0≤rmin)
    (hcap : ∀ w r, rmin≤r → r≤1 → ν (closedBall w r)≤ENNReal.ofReal (L*r^S)) :
    ∀ w r, rmin≤r → r≤1 →
      ν (v ⁻¹' closedBall (v w) r)≤ENNReal.ofReal ((L*2^S)*r^S) := by
  intro w r hr hru
  have hr0 : 0≤r := hrmin.trans hr
  by_cases h2 : 2*r≤1
  · have H : v ⁻¹' closedBall (v w) r⊆closedBall w (2*r) := by
      intro u hu
      exact (hInv u w).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) (by norm_num))
    refine (measure_mono H).trans ((hcap w (2*r) (by linarith) h2).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr0]
    congr 1
    ring
  · have h' : 1≤2*r := le_of_not_ge h2
    have hpow : 1≤(2*r)^S := Real.one_le_rpow h' hS
    have hcost : 1≤(L*2^S)*r^S := by
      rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hpow)]
    exact (measure_mono (subset_univ _)).trans (hν.trans (by
      simpa using ENNReal.ofReal_le_ofReal hcost))

end
end Falconer
