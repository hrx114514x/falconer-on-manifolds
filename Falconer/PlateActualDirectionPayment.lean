import Falconer.PlateActualGridBand
import Falconer.PlateReverseCluster
import Falconer.PlateTransverseEvents
import Falconer.PlateBatchBudget

/-! The pair averaging cluster premise follows from actual normalized
reverse directions and actual kernel labels. It uses the earlier
original cap estimate; no measurable choice of the reference plane. -/
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
namespace FrostmanCube
noncomputable section

variable {d e : ℕ} {E P : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq P]
  [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem plateGridUnitLog_norm_le (Log : (Fin e → ℝ) × (Fin d → ℝ) → E)
    (y : Fin e → ℝ) (x : Fin d → ℝ) :
    ‖plateGridUnitLog Log y x‖ ≤ 1 := by
  unfold plateGridUnitLog
  by_cases hz : Log (y,x) = 0
  · simp [hz]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem plateGridUnitLog_residual_norm (V : Submodule ℝ E) (v : E) :
    ‖v - plateAmbientProj V v‖ = ‖Vᗮ.orthogonalProjection v‖ := by
  have h := V.orthogonalProjection_add_orthogonalProjection_orthogonal v
  rw [plateAmbientProj_apply]
  have he : v - (V.orthogonalProjection v : E) = (Vᗮ.orthogonalProjection v : E) := by
    calc
      _ = ((V.orthogonalProjection v : E) + (Vᗮ.orthogonalProjection v : E)) - (V.orthogonalProjection v : E) := congrArg (fun z : E => z - (V.orthogonalProjection v : E)) h.symm
      _ = _ := by abel
  rw [he]
  rfl

/-- Actual row-event cluster and payment: the genuine transverse pair
bound B remains a separate input, but the mass M in the aligned
portion is exactly an earlier cap of the rank-k tangent plane. -/
theorem plateTrace_actual_direction_payment
    (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T F : Finset (PlateAddr d × PlateAddr e)) {n : ℕ} (hT : plateDepth n T)
    (w : PlateAddr e → ℝ) (pattern : PlateAddr d → P → Finset (PlateAddr e)) (τ : ℝ)
    (ev : PlateAddr d → List (P × Finset (PlateAddr e)))
    (htrace : ∀ a, PlateRowTrace w (pattern a) τ (plateRow T a) (ev a) (plateRow F a))
    (Log : (Fin e → ℝ) × (Fin d → ℝ) → E) (k : ℕ)
    (V : PlateEventLabel d e P → (Fin e → ℝ) → {H : Submodule ℝ E // Module.finrank ℝ H = k})
    (hl : ∀ i, Measurable (fun y => plateAmbientProj (V i y).1))
    (δ R : ℝ) (hδ : 0 ≤ δ) (K : ℕ) (hk : ∀ a, (ev a).length ≤ K)
    (B M : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hB : ∀ x x' i, i ∈ plateEndpointLabels C T ev x →
        ∀ j, j ∈ plateEndpointLabels C T ev x' →
          ν {y | (y,(x,x')) ∈ platePairGap C D i j (fun i y => plateAmbientProj (V i y).1) δ} ≤ B)
    (Earlier : Set ((Fin d → ℝ) × (Fin e → ℝ)))
    (hsub : plateTableSet C D (T \ F) ⊆ Earlier) (hbox : Earlier ⊆ C.carrier ×ˢ D.carrier)
    (hcap : ∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
        μ ({x | (x,y) ∈ Earlier} ∩ plateGridDirectionBand Log y H.1 (R+δ)) ≤ M)
    (hres : ∀ i ∈ plateEventLabels T ev, ∀ y x, (y,x) ∈ plateEventRelation C D i →
        ‖plateGridUnitLog Log y x - plateAmbientProj (V i y).1 (plateGridUnitLog Log y x)‖ ≤ R) :
    (ν.prod μ) ((Prod.swap : (Fin e → ℝ) × (Fin d → ℝ) → _) ⁻¹'
      plateTableSet C D (T \ F)) ≤ M + ((K:ℝ≥0∞)*K*B)^(1/(2:ℝ)) := by
  let label := fun i y => plateAmbientProj (V i y).1
  let band := fun y (A : E →L[ℝ] E) =>
    {x | ‖plateGridUnitLog Log y x - A (plateGridUnitLog Log y x)‖ ≤ R+δ}
  apply plateTrace_oriented_payment C D μ ν T F hT w pattern τ ev htrace label hl δ K hk B M hMt hB
  apply plateTrace_cluster_from_earlier C D μ T F w pattern τ ev htrace label δ Earlier hsub band M
  · intro y i
    by_cases hy : y ∈ D.carrier
    · have he : band y (label i y) = plateGridDirectionBand Log y (V i y).1 (R+δ) := by
        ext x
        simp only [band,label,plateGridDirectionBand,mem_setOf_eq,plateGridUnitLog_residual_norm]
      rw [he]
      exact hcap y hy _
    · have he : {x | (x,y) ∈ Earlier} = (∅ : Set (Fin d → ℝ)) := by
        ext x
        simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        intro hx
        exact hy (hbox hx).2
      rw [he,empty_inter,measure_empty]
      exact zero_le _
  · intro y x x' i hi j hj hxi hxj hgap
    change ‖plateGridUnitLog Log y x' - label i y (plateGridUnitLog Log y x')‖ ≤ R+δ
    exact plateReverseCluster_projection_gap (label i y) (label j y) _
      (plateGridUnitLog_norm_le Log y x') hδ (hres j hj y x' hxj)
      (by simpa [dist_eq_norm] using hgap)

/-- The initial batch uses original direction mass, across distinct
stage-tagged events. Every representative's actual radial estimate
can be widened to one common R; no summation of overlapping aligned
pieces over stage labels is necessary. -/
theorem plateBatch_actual_direction_payment
    (C : FrostmanCube d) (D : FrostmanCube e)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin e → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : ℕ → Finset (PlateAddr d × PlateAddr e))
    (ev : ℕ → PlateAddr d → List (P × Finset (PlateAddr e)))
    (I : Finset ℕ) (depth K : ℕ → ℕ) (hT : ∀ n ∈ I, plateDepth (depth n) (T n))
    (hk : ∀ n ∈ I, ∀ a, (ev n a).length ≤ K n)
    (Log : (Fin e → ℝ) × (Fin d → ℝ) → E) (k : ℕ)
    (V : (ℕ × PlateEventLabel d e P) → (Fin e → ℝ) →
      {H : Submodule ℝ E // Module.finrank ℝ H = k})
    (hl : ∀ i, Measurable (fun y => plateAmbientProj (V i y).1))
    (δ R : ℝ) (hδ : 0 ≤ δ) (B M : ℝ≥0∞) (hMt : M ≠ ⊤)
    (hB : ∀ x x' i, i ∈ plateBatchEndpointLabels C T ev I x →
      ∀ j, j ∈ plateBatchEndpointLabels C T ev I x' →
        ν {y | (y,(x,x')) ∈ plateBatchPairGap C D i j (fun i y => plateAmbientProj (V i y).1) δ} ≤ B)
    (hcap : ∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
      μ (plateGridDirectionBand Log y H.1 (R+δ)) ≤ M)
    (hres : ∀ i ∈ plateBatchLabels T ev I, ∀ y x, (y,x) ∈ plateEventRelation C D i.2 →
        ‖plateGridUnitLog Log y x - plateAmbientProj (V i y).1 (plateGridUnitLog Log y x)‖ ≤ R) :
    (ν.prod μ) (plateBatchRelation C D T ev I) ≤
      M + (((∑ n ∈ I, K n : ℕ) : ℝ≥0∞)*(∑ n ∈ I, K n : ℕ)*B)^(1/(2:ℝ)) := by
  let label := fun i y => plateAmbientProj (V i y).1
  let band := fun y (A : E →L[ℝ] E) =>
    {x | ‖plateGridUnitLog Log y x - A (plateGridUnitLog Log y x)‖ ≤ R+δ}
  apply plateBatch_payment C D T ev μ ν I depth K hT hk label hl δ B M hMt hB band (D.carrier ×ˢ Set.univ)
  · intro p hp
    obtain ⟨i,hi,hp'⟩ := mem_iUnion₂.mp hp
    obtain ⟨b,hb,hby⟩ := mem_iUnion₂.mp hp'.1
    exact ⟨D.descend_subset b hby,mem_univ _⟩
  · intro y i
    by_cases hy : y ∈ D.carrier
    · have he : band y (label i y) = plateGridDirectionBand Log y (V i y).1 (R+δ) := by
        ext x
        simp only [band,label,plateGridDirectionBand,mem_setOf_eq,plateGridUnitLog_residual_norm]
      rw [he]
      exact (measure_mono inter_subset_right).trans (hcap y hy _)
    · have he : (Prod.mk y ⁻¹' (D.carrier ×ˢ (Set.univ : Set (Fin d → ℝ)))) = ∅ := by
        ext x
        simp [hy]
      rw [he,empty_inter,measure_empty]
      exact zero_le _
  · intro y x x' i hi j hj hxi hxj hgap
    change ‖plateGridUnitLog Log y x' - label i y (plateGridUnitLog Log y x')‖ ≤ R+δ
    exact plateReverseCluster_projection_gap (label i y) (label j y) _
      (plateGridUnitLog_norm_le Log y x') hδ (hres j hj y x' hxj)
      (by simpa [dist_eq_norm] using hgap)


end
end FrostmanCube
end Falconer
