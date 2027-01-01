import Falconer.RadialActualIndependentLoss

/-! Concrete original-label and contact-tree selection on the fixed
mesh. All class, tree, support, source loss, radius and angular diameter
fields are constructed from actual data. The remaining local score
payment inequalities (which use the deep Ren middle input) are kept
explicitly as the sole local estimate input. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}

def radialFixedContactValid (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (lam : ℝ) (N : ℕ) (p : List (Fin d → Bool)) (s t q err : ℝ) (j k : ℕ) : Prop :=
  let a := radialContactA s t d
  let h := radialContactH s t q d
  let m := fun j : ℕ => dyadicAncestryEnvelope N (d:ℝ)
    (fun j => ancestryLogMass ((2:ℝ)^N) (C.radialAncestorMass μ p j)) ((j:ℝ)/N)
  j < k ∧ k ≤ N ∧ a-1/(N:ℝ) < (j:ℝ)/N ∧
    h-1/(N:ℝ) < (k:ℝ)/N-(j:ℝ)/N ∧
    a/2-2/(N:ℝ) < 2*((j:ℝ)/N)-(k:ℝ)/N ∧ 3*a/2 ≤ 1-(k:ℝ)/N ∧
    (∀ z : ℕ, z ≤ j → m 0-m z ≤ -q*((z:ℝ)/N)+err+lam) ∧
    (∀ z : ℕ, j ≤ z → z ≤ N → m j-m z ≤ -t*((z:ℝ)/N-(j:ℝ)/N)+t/N+2*lam) ∧
    (∀ z : ℕ, k ≤ z → z ≤ N → m k-m z ≤ -q*((z:ℝ)/N-(k:ℝ)/N)+q/N+2*lam)

theorem radialFixedContactValid_exists (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (N : ℕ) (hN : 0<N)
    (p : List (Fin d → Bool))
    (hp : p ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (s t q err : ℝ) (hq : 0 ≤ q) (hqt : q<t) (hts : t<s) (hsd : s≤d)
    (herr : err ≤ (s-t)/4)
    (hF : ∀ i ≤ N, C.radialAncestorMass μ p i ≤ ((2:ℝ)^N)^(err-s*((i:ℝ)/N)))
    (hmesh : 1/(N:ℝ) ≤ radialContactH s t q d) :
    ∃ j k, C.radialFixedContactValid μ lam N p s t q err j k :=
  C.radialRetainedLeaves_envelope_contacts μ hroot lam hlam N hN p hp
    s t q err hq hqt hts hsd herr hF hmesh

/-- Actual labels and selected contact times, with defaults only
outside the actual occupied label set. -/
theorem radialFixedContact_select_all (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier = 1)
    (lam : ℝ) (hlam : 0 < lam) (N K : ℕ) (hN : 0<N)
    (s t q err : ℝ) (hq : 0 ≤ q) (hqt : q<t) (hts : t<s) (hsd : s≤d)
    (herr : err ≤ (s-t)/4)
    (hF : ∀ p, p ∈ C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N →
      ∀ i ≤ N, C.radialAncestorMass μ p i ≤ ((2:ℝ)^N)^(err-s*((i:ℝ)/N)))
    (hmesh : 1/(N:ℝ) ≤ radialContactH s t q d) :
    let R := (2:ℝ)^N
    let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
    let label := C.radialOriginalLabel μ R lam (radialFixedDepthMesh N K)
    let S := P.image label
    ∃ ref : List ℕ → List (Fin d → Bool), ∃ a b : List ℕ → ℕ,
      (∀ l ∈ S, ref l ∈ P ∧ label (ref l) = l ∧
        C.radialFixedContactValid μ lam N (ref l) s t q err (a l) (b l)) ∧
      (∀ l, a l ≤ b l ∧ b l ≤ N) := by
  classical
  dsimp only
  let R := (2:ℝ)^N
  let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
  let label := C.radialOriginalLabel μ R lam (radialFixedDepthMesh N K)
  let S := P.image label
  have hex : ∀ l : List ℕ, ∃ (p : List (Fin d → Bool)) (j k : ℕ),
      j ≤ k ∧ k ≤ N ∧
      (l ∈ S → p ∈ P ∧ label p = l ∧ C.radialFixedContactValid μ lam N p s t q err j k) := by
    intro l
    by_cases hl : l ∈ S
    · obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hl
      obtain ⟨j,k,hvalid⟩ := C.radialFixedContactValid_exists μ hroot lam hlam.le N hN p hp
        s t q err hq hqt hts hsd herr (hF p hp) hmesh
      exact ⟨p,j,k,hvalid.1.le,hvalid.2.1,fun _ => ⟨hp,he,hvalid⟩⟩
    · exact ⟨[],0,0,le_rfl,Nat.zero_le _,fun h => False.elim (hl h)⟩
  choose ref a b hle hN' hcert using hex
  exact ⟨ref,a,b,hcert,fun l => ⟨hle l,hN' l⟩⟩

/-- The exact original classes cover every pair retained after the
genuine light-child deletion. Original classes themselves are not
thinned and the original conditional denominator is retained. -/
theorem radialFixedClasses_cover_after_trim {Y : Type*}
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (lam : ℝ) (N K : ℕ) (Γ G : Set ((Fin d → ℝ) × Y))
    (hΓ : Γ ⊆ Prod.fst ⁻¹' C.carrier)
    (hG : G ⊆ Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N K)) :
    let R := (2:ℝ)^N
    let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
    let label := C.radialOriginalLabel μ R lam (radialFixedDepthMesh N K)
    let S := P.image label
    G ⊆ Prod.fst ⁻¹' (⋃ l ∈ S, C.radialOriginalClass μ R lam (radialFixedDepthMesh N K) P l) := by
  dsimp only
  intro z hz
  have hsub := hG hz
  change z.1 ∈ ⋃ l ∈ (C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N).image (C.radialOriginalLabel μ ((2:ℝ)^N) lam (radialFixedDepthMesh N K)),
    C.radialOriginalClass μ ((2:ℝ)^N) lam (radialFixedDepthMesh N K) (C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N) l
  rw [radialOriginalClasses_cover C μ _ _ _]
  apply C.radialRetainedLeaves_cover
  exact ⟨hΓ hsub.1,fun h => hsub.2 (Or.inl h)⟩

/-- Original pair loss from the source trim for a probability pin
marginal. A later genuine direction-bad deletion is allowed its own
cost and is never paid by renormalizing the surviving source. -/
theorem radialFixedMesh_original_pair_loss {Y : Type*} [MeasurableSpace Y]
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (lam : ℝ) (N K : ℕ) (Γ G : Set ((Fin d → ℝ) × Y)) (g₁ g₂ : ℝ≥0∞)
    (htrim : μ (C.radialFixedMeshBad μ lam N K) ≤ g₁)
    (hG : (μ.prod ν) ((Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N K)) \ G) ≤ g₂) :
    (μ.prod ν) (Γ \ G) ≤ g₁+g₂ := by
  let Bad := C.radialFixedMeshBad μ lam N K
  have hprod : (μ.prod ν) (Prod.fst ⁻¹' Bad) = μ Bad := by
    rw [show Prod.fst ⁻¹' Bad = Bad ×ˢ (Set.univ : Set Y) by ext z; simp]
    rw [Measure.prod_prod,measure_univ,mul_one]
  have hsub : Γ \ G ⊆ (Prod.fst ⁻¹' Bad) ∪ ((Γ \ Prod.fst ⁻¹' Bad) \ G) := by
    intro x hx
    by_cases hb : x.1 ∈ Bad
    · exact Or.inl hb
    · exact Or.inr ⟨⟨hx.1,hb⟩,hx.2⟩
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add (hprod.trans_le htrim) hG)

end
end FrostmanCube
end Falconer
