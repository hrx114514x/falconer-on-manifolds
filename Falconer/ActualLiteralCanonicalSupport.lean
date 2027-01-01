import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualBOriginalChildPhysical
import Falconer.ActualRetainedWitnessCount
import Falconer.ActualBCanonicalOccupied
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- The actual original occupied class in physical coordinates, with
the original measured half-open cube cells. -/
def literalCanonicalClassSupport (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) : Set E :=
  nearShellCoordinates b o ⁻¹' C.gridLeafUnion leaves

theorem literalCanonicalClassSupport_measurable (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (leaves : Finset (FrostmanCube.GridLeaf d N)) :
    MeasurableSet (literalCanonicalClassSupport b o C leaves) := by
  have H : literalCanonicalClassSupport b o C leaves=⋃ l∈leaves,suffixPhysicalCube b o (C.descend l.val) := by
    ext x
    simp [literalCanonicalClassSupport,FrostmanCube.gridLeafUnion,suffixPhysicalCube]
  rw [H]
  exact leaves.measurableSet_biUnion (fun l _=>suffixPhysicalCube_measurable b o _)

/-- The literal original named H is unchanged under removal of any
null complement of its original class, since its two restricted
endpoint laws are exactly unchanged. -/
theorem shellNamedH_restrict_measure_eq (μ ν : Measure E) (X Y X' Y' : Set E)
    (hX : μ.restrict X=μ.restrict X') (hY : ν.restrict Y=ν.restrict Y')
    (M₁ M₂ : ℝ) (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (d : ℕ) (P R : ℝ) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      shellNamedH μ ν X' Y' M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R := by
  unfold shellNamedH
  simp_rw [nearShellTransform,hX,hY]

theorem shellNamedH_original_class_inter (μ ν : Measure E) (X Y K₁ K₂ : Set E)
    (hK₁ : ∀ᵐ x ∂μ,x∈K₁) (hK₂ : ∀ᵐ y ∂ν,y∈K₂)
    (M₁ M₂ : ℝ) (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (d : ℕ) (P R : ℝ) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      shellNamedH μ ν (X∩K₁) (Y∩K₂) M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R := by
  apply shellNamedH_restrict_measure_eq
  · apply Measure.restrict_congr_set
    filter_upwards [hK₁] with x hx
    change (x∈X)=(x∈X∩K₁)
    simp [hx]
  · apply Measure.restrict_congr_set
    filter_upwards [hK₂] with x hx
    change (x∈Y)=(x∈Y∩K₂)
    simp [hx]

/-- Exact literal canonical parent-child support equality under
the physical zoom coordinate map. The original class support is
retained, while the current parent becomes the actual original child. -/
theorem literalCanonical_original_child_eq {S : Set E}
    (F : E≃ᵐ E) (e : ℝ) (hF : ∀ x,e • F x=x)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a p : ℕ)
    (parent : List (Fin d→Bool))
    (hXS : ∀ x∈SuffixParent b o C parent∩literalCanonicalClassSupport b o C leaves,F x∈S)
    (j : bCanonicalParentPrefixes leaves a p parent) :
    let K := literalCanonicalClassSupport b o C leaves
    let X := SuffixParent b o C parent∩K
    let P := shellGraphNormalizedParent S F X
    shellGraphOriginalChild S F X (bCanonicalCell b o C e P j.val)=SuffixParent b o C j.val∩K := by
  dsimp only
  rw [shellGraphOriginalChild_physical_eq F _ hXS b o C e hF j.val]
  have hsub : SuffixParent b o C j.val⊆SuffixParent b o C parent := by
    intro x hx
    rw [←bCanonicalParent_take leaves a p parent j]
    exact C.descend_take_subset j.val a hx
  ext x
  constructor
  · rintro ⟨⟨_,hK⟩,hc⟩
    exact ⟨hc,hK⟩
  · rintro ⟨hc,hK⟩
    exact ⟨⟨hsub hc,hK⟩,hc⟩

/-- Original canonical occupied child count paid by original profile
mass lower bounds and ancestor upper mass, not by a free count
premise. All actual half-open cells are pairwise disjoint. -/
theorem literalCanonical_parent_count_mass (μ : Measure E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a p : ℕ) (hp : p≤N)
    (parent : List (Fin d→Bool)) {L U : ℝ} (hL : 0<L) (hU : 0≤U)
    (hlow : ∀ j : bCanonicalParentPrefixes leaves a p parent, ENNReal.ofReal L≤μ (SuffixParent b o C j.val))
    (hup : μ (SuffixParent b o C parent)≤ENNReal.ofReal U) :
    ((bCanonicalParentPrefixes leaves a p parent).card:ℝ)≤U/L := by
  classical
  let s := bCanonicalParentPrefixes leaves a p parent
  have H := occupied_count_mul_mass (Finset.univ : Finset s) (fun j=>SuffixParent b o C j.val)
    (SuffixParent b o C parent) μ (ENNReal.ofReal L)
    (fun j _=>suffixPhysicalCube_measurable b o _) (by
      intro i hi j hj hij
      change Disjoint (SuffixParent b o C i.val) (SuffixParent b o C j.val)
      rw [Set.disjoint_left]
      intro x hx hy
      apply hij
      exact Subtype.ext (C.descend_eq_of_mem _ _
        ((bCanonicalParent_length leaves a p hp parent i).trans (bCanonicalParent_length leaves a p hp parent j).symm) hx hy))
    (fun j _=>hlow j) (by
      intro j _
      rw [←bCanonicalParent_take leaves a p parent j]
      intro x hx
      exact C.descend_take_subset j.val a hx)
  have HH := H.trans hup
  rw [Finset.card_univ,Fintype.card_coe,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)] at HH
  exact (le_div_iff₀ hL).mpr ((ENNReal.ofReal_le_ofReal_iff hU).mp HH)

/-- Original regular model mass bounds imply the exact count power
I(a,p)+2err for the actual original canonical child labels. -/
theorem literalCanonical_parent_count_profile (μ : Measure E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a p : ℕ) (hp : p≤N)
    (parent : List (Fin d→Bool)) (m : ℕ→ℝ) (err : ℝ)
    (hlow : ∀ j : bCanonicalParentPrefixes leaves a p parent,
      ENNReal.ofReal (((2:ℝ)^N)^(-m p-err))≤μ (SuffixParent b o C j.val))
    (hup : μ (SuffixParent b o C parent)≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err))) :
    ((bCanonicalParentPrefixes leaves a p parent).card:ℝ)≤((2:ℝ)^N)^(m p-m a+2*err) := by
  have H := literalCanonical_parent_count_mass μ b o C leaves a p hp parent (by positivity) (by positivity) hlow hup
  refine H.trans_eq ?_
  rw [←Real.rpow_sub (by positivity : 0<(2:ℝ)^N)]
  congr 1
  ring
end
end Falconer
