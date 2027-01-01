import Falconer.RadialActualMeshPrepared

/-! Build one-sided data for externally selected fixed-mesh contacts from the original finite
label classes, chosen contacts and actual source cubes. Only the
three local payment inequalities and the direction-bad loss are
explicit remaining estimates. This removes all other class-data fields
from the hypothesis of the finite gain theorem. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ} {Y V : Type*}
  [MeasurableSpace Y] [MeasurableSpace V] [PseudoMetricSpace V]
  [BorelSpace V] [SecondCountableTopology V]

theorem radialFixedMesh_assemble_selected
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hroot : μ C.carrier = 1)
    (lam : ℝ) (hlam : 0 < lam) (N K : ℕ) (hN : 0 < N) (hK : 0 < K)
    (s t q err c h β : ℝ) (hq : 0 ≤ q) (hqt : q<t) (hts : t<s) (hsd : s≤d)
    (herr : err ≤ (s-t)/4)
    (hcontact : h ≤ radialContactH s t q d-1/(N:ℝ))
    (Γ G : Set ((Fin d → ℝ) × Y))
    (hΓ : Γ ⊆ Prod.fst ⁻¹' C.carrier)
    (hGm : MeasurableSet G)
    (hG : G ⊆ Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N K))
    (L : ℝ≥0∞)
    (htrim : μ (C.radialFixedMeshBad μ lam N K) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-β)))
    (hdir : (μ.prod ν) ((Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N K)) \ G) ≤
      L * ENNReal.ofReal (((2:ℝ)^N)^(-β)))
    (π : Y × (Fin d → ℝ) → V) (Ldir : ℝ) (hLdir : 0 ≤ Ldir)
    (hLip : ∀ p, ∀ z ∈ C.carrier, ∀ z' ∈ C.carrier,
      dist (π (p,z)) (π (p,z')) ≤ Ldir*dist z z')
    (ref : List ℕ → List (Fin d → Bool)) (a b : List ℕ → ℕ)
    (hcert : let R := (2:ℝ)^N
      let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
      let label := C.radialOriginalLabel μ R lam (radialFixedDepthMesh N K)
      ∀ l ∈ P.image label, ref l ∈ P ∧ label (ref l)=l ∧
        C.radialFixedContactValid μ lam N (ref l) s t q err (a l) (b l))
    (hab : ∀ l, a l ≤ b l ∧ b l ≤ N)
    (hpay : let R := (2:ℝ)^N
      let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
      let depths := radialFixedDepthMesh N K
      let label := C.radialOriginalLabel μ R lam depths
      let S := P.image label
      let Q := C.radialOriginalClass μ R lam depths P
      ∀ l ∈ S,
        let tree := radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
        let lv := radialFrostmanContactLevels (a l) (b l) N
        ∀ i < 3, ∀ n ∈ tree.parents i,
          (μ.prod ν) (radialActualBadParent μ (Q l) (tree.cell n) G π ((2+Ldir*C.side)/2^(lv i))
            (radialActualContactFactor R q ((a l:ℝ)/N) ((b l:ℝ)/N) c (c*h/20) i)) ≤
            ENNReal.ofReal (R^(-c*h/40)) * (μ.restrict (Q l)) (tree.cell n)) :
    Nonempty (RadialActualIndependentPrepared μ ν Γ π ((2:ℝ)^N) q c h
      (radialDepthRadius N) β (1+L) (List ℕ) (RadialGridNode d)) := by
  classical
  let R := (2:ℝ)^N
  let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
  let depths := radialFixedDepthMesh N K
  let label := C.radialOriginalLabel μ R lam depths
  let S := P.image label
  let Q := C.radialOriginalClass μ R lam depths P
  let tree := fun l => radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
  let lv := fun l => radialFrostmanContactLevels (a l) (b l) N
  let A := fun l => (a l:ℝ)/N
  let B := fun l => (b l:ℝ)/N
  let D := fun l i => Ldir*C.side/2^(lv l i)
  let r := fun l i => (2+Ldir*C.side)/2^(lv l i)
  have hGcost := C.radialFixedMesh_original_pair_loss μ ν lam N K Γ G _ _ htrim hdir
  refine ⟨⟨G,hGm,hG.trans diff_subset,?_,?_⟩⟩
  · exact hGcost.trans_eq (by rw [add_mul,one_mul])
  · refine ⟨S,Q,?_,?_,?_,tree,?_,A,B,?_,r,D,?_,?_,?_⟩
    · intro l
      exact C.radialOriginalClass_measurable μ R lam depths P l
    · exact radialOriginalClasses_pairwise C μ R lam depths P N
        (C.radialRetainedLeaves_length μ _ N)
    · exact C.radialFixedClasses_cover_after_trim μ lam N K Γ G hΓ hG
    · intro l hl
      dsimp [tree]
      rw [radialFrostmanContactTree_of_depths_root]
      exact radialOriginalClasses_root C μ R lam depths P l
    · intro l hl
      have hh : C.radialFixedContactValid μ lam N (ref l) s t q err (a l) (b l) :=
        (hcert l hl).2.2
      have hgap := hh.2.2.2.1
      exact hcontact.trans hgap.le
    · intro l hl i hi
      have hv : lv l i ≤ N := by
        interval_cases i <;> simp [lv,radialFrostmanContactLevels,(hab l).2,(hab l).1.trans (hab l).2]
      exact radialGridDirection_child_width C (lv l) hLdir i N hv
    · intro l hl p i n hn j hj z hz y hy
      exact radialGridDirection_child_diameter C (lv l)
        (radialFrostmanContactLevels_antitone (a l) (b l) N (hab l).1 (hab l).2)
        π hLdir hLip p hn hj hz hy
    · intro l hl i hi n hn
      simpa [tree,lv,A,B,r] using hpay l hl i hi n hn

end
end FrostmanCube
end Falconer
