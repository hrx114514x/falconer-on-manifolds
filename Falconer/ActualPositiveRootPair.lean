import Falconer.StrictReduction
import Falconer.ActualPositiveCoordinateRoot
import Falconer.ActualLocalProbabilityRelation
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {d : ℕ}
/-- A local prepared-relation theorem for actual separated convex
coordinate roots applies to an arbitrary original compact separated
pair, by positive literal restrictions and probability normalization.
The phase only needs to be represented on the final positive relation. -/
theorem positive_prepared_relation_of_actual_root_pairs
    (coord : E≃L[ℝ] (Fin d → ℝ)) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S T : Set E) (hS : IsCompact S) (hT : IsCompact T)
    (hμS : 0<μ S) (hνT : 0<ν T) (hsep : UniformlySeparated S T)
    (s : ℝ) (hFμ : FrostmanBound μ s) (hFν : FrostmanBound ν s)
    (o : E) (δ : ℝ) (hδ : 0<δ)
    (hSsub : S⊆closedBall o (δ/2)) (hTsub : T⊆closedBall o (δ/2))
    (phase : E×E → ℝ)
    (hlocal : ∀ (C C' : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z → Disjoint P Z →
      P⊆closedBall o δ → Z⊆closedBall o δ →
      (∀ y∈C.carrier,coord.symm y∈P) → (∀ y∈C'.carrier,coord.symm y∈Z) →
      ∀ (μ' ν' : Measure E), IsProbabilityMeasure μ' → IsProbabilityMeasure ν' →
      μ' Pᶜ=0 → ν' Zᶜ=0 → (μ'.map coord) C.carrier=1 → (ν'.map coord) C'.carrier=1 →
      FrostmanBound μ' s → FrostmanBound ν' s →
      ∃ (Γ : Set (E×E)) (D:E×E → ℝ),Γ⊆P×ˢZ ∧ 0<(μ'.prod ν') Γ ∧
        Measurable D ∧ (∀ p∈Γ,D p=phase p) ∧ ((μ'.prod ν').restrict Γ).map D≪volume) :
    ∃ (Γ : Set (E×E)) (D:E×E → ℝ),Γ⊆S×ˢT ∧ 0<(μ.prod ν) Γ ∧
      Measurable D ∧ (∀ p∈Γ,D p=phase p) ∧ ((μ.prod ν).restrict Γ).map D≪volume := by
  obtain ⟨e,he,hsep⟩ := hsep
  let ρ := min (δ/2) (e/4)
  have hρ : 0<ρ := lt_min (half_pos hδ) (div_pos he (by norm_num))
  have hρδ : ρ≤δ/2 := min_le_left _ _
  have hρe : ρ≤e/4 := min_le_right _ _
  obtain ⟨x,hx,C,P,A,hPc,hPv,hPsub,hRoot,hAS,hAP,hAm,hApos,hμ'p,hμ'A,hμ'P,hμ'root,hμ'F⟩ :=
    exists_positive_coordinate_root coord μ S hS hμS s hFμ ρ hρ
  obtain ⟨y,hy,C',Z,B,hZc,hZv,hZsub,hRoot',hBT,hBZ,hBm,hBpos,hν'p,hν'B,hν'Z,hν'root,hν'F⟩ :=
    exists_positive_coordinate_root coord ν T hT hνT s hFν ρ hρ
  have hPdis : Disjoint P Z := by
    rw [Set.disjoint_left]
    intro p hp hz
    have hxy := hsep x hx y hy
    have hρxy : ρ≤dist x y/4 := hρe.trans (div_le_div_of_nonneg_right hxy (by norm_num))
    have hh:=half_dist_le_dist_of_mem_closedBalls (closedBall_subset_closedBall hρxy (hPsub hp))
      (closedBall_subset_closedBall hρxy (hZsub hz))
    rw [dist_self] at hh
    linarith
  have hPδ : P⊆closedBall o δ := by
    intro p hp
    apply mem_closedBall.mpr
    have hh := dist_triangle p x o
    linarith [mem_closedBall.mp (hPsub hp),mem_closedBall.mp (hSsub hx)]
  have hZδ : Z⊆closedBall o δ := by
    intro p hp
    apply mem_closedBall.mpr
    have hh := dist_triangle p y o
    linarith [mem_closedBall.mp (hZsub hp),mem_closedBall.mp (hTsub hy)]
  let μ' := (μ A)⁻¹ • μ.restrict A
  let ν' := (ν B)⁻¹ • ν.restrict B
  letI : IsProbabilityMeasure μ' := hμ'p
  letI : IsProbabilityMeasure ν' := hν'p
  obtain ⟨Γ,D,hΓ,hpos,hD,hEq,hac⟩ := hlocal C C' P Z hPc hZc hPv hZv hPdis hPδ hZδ
    hRoot hRoot' μ' ν' hμ'p hν'p hμ'P hν'Z hμ'root hν'root hμ'F hν'F
  let Γ' := Γ∩(A×ˢB)
  have hΓ' : Γ'⊆A×ˢB := inter_subset_right
  have hfull : (μ'.prod ν') (A×ˢB)ᶜ=0 := Measure.measure_prod_compl_eq_zero hμ'A hν'B
  have hpos' : 0<(μ'.prod ν') Γ' := by change 0<(μ'.prod ν') (Γ∩(A×ˢB)); rwa [measure_inter_conull hfull]
  have hac' : ((μ'.prod ν').restrict Γ').map D≪volume :=
    (Measure.absolutelyContinuous_of_le (Measure.map_mono (Measure.restrict_mono_set _ inter_subset_left) hD)).trans hac
  obtain ⟨hpo,haco⟩ := preparedRelation_original_of_normalized μ ν A B hApos hBpos Γ' hΓ' D hD hpos' hac'
  exact ⟨Γ',D,hΓ'.trans (Set.prod_mono hAS hBT),hpo,hD,fun p hp=>hEq p hp.1,haco⟩
end
end Falconer
