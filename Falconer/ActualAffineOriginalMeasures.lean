import Falconer.ActualAffineCoordinatePieces
import Falconer.Frostman
import Mathlib.MeasureTheory.Measure.Prod
open Set MeasureTheory Metric
open scoped ENNReal NNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Push the actual original law through a bijective normalized affine
chart. The inverse Lipschitz constant is the only additional Frostman
constant; no new law is selected. -/
theorem FrostmanBound.map_homeomorph_of_inverse_lipschitz
    {μ:Measure E} {s:ℝ} (hF:FrostmanBound μ s) (e:E≃ₜ E)
    (L:ℝ≥0) (hL:0<L) (hLip:LipschitzWith L e.symm) :
    FrostmanBound (μ.map e) s := by
  obtain ⟨C,hC,hF⟩ := hF
  have hL' : 0<(L:ℝ) := by exact_mod_cast hL
  refine ⟨C*(L:ℝ)^s,by positivity,?_⟩
  intro x r hr
  rw [Measure.map_apply e.continuous.measurable isClosed_closedBall.measurableSet]
  have hsub : e⁻¹' closedBall x r⊆closedBall (e.symm x) ((L:ℝ)*r) := by
    intro y hy
    have h := hLip.dist_le_mul (e y) x
    rw [e.symm_apply_apply] at h
    exact mem_closedBall.mpr (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hL'.le))
  refine (measure_mono hsub).trans ((hF (e.symm x) ((L:ℝ)*r) (mul_pos hL' hr)).trans_eq ?_)
  rw [Real.mul_rpow hL'.le hr.le,mul_assoc]

theorem actualAffineHomeomorph_lipschitz (o:E) (L:E≃L[ℝ] E) :
    LipschitzWith (max 1 ‖L.toContinuousLinearMap‖₊) (actualMetricAffineHomeomorph o L) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (o+L x) (o+L y)≤_
  rw [dist_add_left,dist_eq_norm,←map_sub, dist_eq_norm]
  exact (L.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast le_max_right (1:ℝ≥0) ‖L.toContinuousLinearMap‖₊) (norm_nonneg _))

theorem actualAffineOriginalLaw_frostman
    (μ:Measure E) {s:ℝ} (hF:FrostmanBound μ s) (o:E) (L:E≃L[ℝ] E) :
    FrostmanBound (μ.map (actualMetricAffineHomeomorph o L).symm) s := by
  apply hF.map_homeomorph_of_inverse_lipschitz _ (max 1 ‖L.toContinuousLinearMap‖₊)
    (zero_lt_one.trans_le (le_max_left _ _))
  exact actualAffineHomeomorph_lipschitz o L

/-- The image of an actual compact marginal support under a
homeomorphism is its actual normalized support, not merely a ball
containing an independently selected measure. -/
theorem map_homeomorph_image_support (μ:Measure E) (S:Set E) (hS:MeasurableSet S)
    (hμ:μ Sᶜ=0) (e:E≃ₜ E) : (μ.map e) (e '' S)ᶜ=0 := by
  have he : e '' S=e.symm⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
  rw [he,Measure.map_apply e.continuous.measurable (e.symm.continuous.measurable hS).compl]
  have hp : e⁻¹' (e.symm⁻¹' S)ᶜ=Sᶜ := by ext x; simp
  rw [hp,hμ]

/-- Exact original product restriction under the same affine
coordinate change at both pins. The normalized original relation
has exactly the original measure mass and no new pair labels. -/
theorem actualAffineOriginal_product_restrict_map
    (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (R:Set (E×E))
    (hR:MeasurableSet R) (e:E≃ₜ E) :
    ((μ.map e).prod (ν.map e)).restrict (Prod.map e e '' R)=
      ((μ.prod ν).restrict R).map (Prod.map e e) := by
  have hf : Measurable (Prod.map e e) := e.continuous.measurable.prodMap e.continuous.measurable
  have hg : Measurable (Prod.map e.symm e.symm) :=
    e.symm.continuous.measurable.prodMap e.symm.continuous.measurable
  have he : Prod.map e e '' R=(Prod.map e.symm e.symm)⁻¹' R := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa [Prod.map_map, Function.comp_def] using hq
    · intro hp
      refine ⟨Prod.map e.symm e.symm p,hp,?_⟩
      ext <;> simp
  have hm : MeasurableSet (Prod.map e e '' R) := he.symm ▸ hg hR
  rw [Measure.map_prod_map μ ν e.continuous.measurable e.continuous.measurable,
    Measure.restrict_map hf hm]
  congr 1
  apply congrArg ((μ.prod ν).restrict)
  ext p
  rw [he]
  simp [Prod.map_map, Function.comp_def]

/-- Physical distance laws of original and transformed pairs are exactly
identical if the normalized distance agrees with the original affine
pullback. This also applies to the actual original restriction. -/
theorem actualAffineOriginal_distanceLaw_eq
    (μ ν:Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (R:Set (E×E))
    (hR:MeasurableSet R) (e:E≃ₜ E) (D D':E×E→ℝ) (hD:Measurable D) (hD':Measurable D')
    (heq : ∀ p∈R,D' (Prod.map e e p)=D p) :
    (((μ.map e).prod (ν.map e)).restrict (Prod.map e e '' R)).map D'=
      ((μ.prod ν).restrict R).map D := by
  rw [actualAffineOriginal_product_restrict_map μ ν R hR e,Measure.map_map hD'
    (e.continuous.measurable.prodMap e.continuous.measurable)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem hR] with p hp
  exact heq p hp
end
end Falconer
