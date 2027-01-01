import Falconer.RadialActualSelectedMesh

/-! Delete bad directions only for the single contact tree selected
for each occupied original label. There is no union over all possible
representatives/contact times, and no count of the number of classes
or parents in the original product loss. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {Y U : Type*} [MeasurableSpace Y] [MetricSpace U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

theorem radialFixedMesh_direction_prune
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) (ν : Measure Y)
    [IsProbabilityMeasure μ] [SFinite ν]
    (lam : ℝ) (N M : ℕ)
    (Γ : Set ((Fin d → ℝ)×Y)) (hΓ : MeasurableSet Γ)
    (rev : (Fin d → ℝ)×Y → U) (hrev : Measurable rev)
    (a b : List ℕ → ℕ) (hab : ∀ l, a l ≤ b l ∧ b l ≤ N)
    (Bad : List ℕ → RadialGridNode d → Set U)
    (hBad : ∀ l n, MeasurableSet (Bad l n))
    (e : ℝ≥0∞)
    (hbad : let R := (2:ℝ)^N
      let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
      let depths := radialFixedDepthMesh N M
      let S := P.image (C.radialOriginalLabel μ R lam depths)
      let Q := C.radialOriginalClass μ R lam depths P
      let tree := fun l => radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
      let G₀ := Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N M)
      ∀ l ∈ S, ∀ n ∈ (tree l).parents 1,
        ∀ᵐ z ∂μ.restrict (Q l∩(tree l).cell n),
          (ν.restrict (Prod.mk z ⁻¹' G₀)) {p | rev (z,p) ∈ Bad l n} ≤ e) :
    let R := (2:ℝ)^N
    let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
    let depths := radialFixedDepthMesh N M
    let S := P.image (C.radialOriginalLabel μ R lam depths)
    let Q := C.radialOriginalClass μ R lam depths P
    let tree := fun l => radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
    let G₀ := Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N M)
    ∃ G ⊆ G₀, MeasurableSet G ∧ (μ.prod ν) (G₀\G) ≤ e ∧
      ∀ l ∈ S, ∀ n ∈ (tree l).parents 1, ∀ p ∈ G,
        p.1 ∈ Q l∩(tree l).cell n → rev p ∉ Bad l n := by
  classical
  dsimp only at hbad ⊢
  let R := (2:ℝ)^N
  let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
  let depths := radialFixedDepthMesh N M
  let S := P.image (C.radialOriginalLabel μ R lam depths)
  let Q := C.radialOriginalClass μ R lam depths P
  let tree := fun l => radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
  let G₀ := Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N M)
  let G := radialActualDirectionGood G₀ rev S Q tree Bad
  have hG₀ : MeasurableSet G₀ := hΓ.diff
    ((C.radialFixedMeshBad_measurable μ lam N M).preimage measurable_fst)
  have hQ : ∀ l, MeasurableSet (Q l) :=
    fun l => C.radialOriginalClass_measurable μ R lam depths P l
  have hdisj : PairwiseDisjoint (↑S : Set (List ℕ)) Q :=
    radialOriginalClasses_pairwise C μ R lam depths P N
      (C.radialRetainedLeaves_length μ _ N)
  refine ⟨G,diff_subset,radialActualDirectionGood_measurable G₀ hG₀ rev hrev S Q hQ tree Bad hBad,
    radialActualDirectionGood_payment μ ν G₀ hG₀ rev hrev S Q hQ hdisj tree Bad hBad e hbad,?_⟩
  intro l hl n hn p hp hcell
  exact radialActualDirectionGood_avoid G₀ rev S Q tree Bad l hl n hn p hp hcell

end
end FrostmanCube
end Falconer
