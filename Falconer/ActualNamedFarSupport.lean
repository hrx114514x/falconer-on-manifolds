import Falconer.ActualSuffixNamedState
import Falconer.ActualBCanonicalAnchor
import Falconer.ActualFarNestedSupport

open Set Metric MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- The canonical ambient lookup used in the actual B symbol agrees
literally with the finest leaf used in the original named D state. -/
theorem suffixParentLeaf_eq_ambient (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (P : List (Fin d→Bool)) (N : ℕ)
    (x : SuffixParent b o C P) :
    bCanonicalAmbientLeaf b o C N (x:E) = suffixParentLeaf b o C P N x := by
  apply Subtype.ext
  exact C.descend_eq_of_mem _ _ (by simp [(bCanonicalAmbientLeaf b o C N (x:E)).property,
    (suffixParentLeaf b o C P N x).property])
    (bCanonicalAmbientLeaf_mem b o C N x (C.descend_subset P x.property))
    (suffixParentLeaf_mem b o C P N x)

/-- The actual original anchored symbol retains every included
descriptor at a topological support point, including the antipode. -/
theorem anchoredAngularSymbol_tsupport_tests {I K : Type} [DecidableEq I] [DecidableEq K]
    (F : FullAnchorTests (I×K) E) (i : ℕ) (s : Finset I)
    (w₀ w : DirectionSphere E) (anchor : I→E→K) (m : E→ℂ) (x : E)
    (h : (w:E)∈tsupport (fun u=>anchoredAngularSymbol F i s w₀ anchor m (x,u))) :
    ∀ j∈s, w∈F.good (i+1) (j,anchor j x) ∧ -w∈F.good (i+1) (j,anchor j x) := by
  rw [anchoredAngularSymbol_eq_product] at h
  have hh : (w:E)∈tsupport (fun u=>(F.product i (anchoredTestList s anchor x) w₀ u:ℂ)) :=
    tsupport_mul_subset_right h
  have he : tsupport (fun u=>(F.product i (anchoredTestList s anchor x) w₀ u:ℂ)) =
      tsupport (F.product i (anchoredTestList s anchor x) w₀) := by
    unfold tsupport
    apply congrArg closure
    ext u
    change ((F.product i (anchoredTestList s anchor x) w₀ u:ℂ)≠0) ↔ _
    exact not_congr Complex.ofReal_eq_zero
  rw [he] at hh
  intro j hj
  exact F.product_tsupport_signed i (Subset.rfl) w₀ w hh (j,anchor j x)
    (Finset.mem_map.mpr ⟨j,hj,rfl⟩)

theorem far_tsupport_conj {X : Type*} [TopologicalSpace X] (f : X→ℂ) :
    tsupport (fun x=>conj (f x))=tsupport f := by
  unfold tsupport
  apply congrArg closure
  ext x
  change conj (f x)≠0 ↔ f x≠0
  simp

/-- A nonzero stationary coefficient of the actual two-endpoint
ambient B amplitude may live only on the exact next named D tests.
This uses the literal suffix/original leaf lookup and not a new
direction test or a buffered distance-density assumption. -/
theorem actualNamedFar_pair_tsupport_relation
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (A : ℕ→ℝ) (q a t a' t' i : ℕ)
    (ha : a≤a') (ht : t'≤t)
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w₀ : DirectionSphere E)
    (m₁ m₂ : E→ℂ)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (xy : SuffixParent b o C P×SuffixParent b o C Q)
    (h : (w xy:E)∈tsupport (fun u=>
      anchoredAngularSymbol (F.toBAnchor N) i (listedMaskDescriptors A q N a t) w₀
        (bCanonicalAmbientAnchor b o C N) m₁ (xy.1,u) *
      conj (anchoredAngularSymbol (F.toBAnchor N) i (listedMaskDescriptors A q N a t) w₀
        (bCanonicalAmbientAnchor b o C N) m₂ (xy.2,u)))) :
    xy∈actualSuffixTestRelation A q a' t' (i+1) F
      (suffixParentLeaf b o C P N) (suffixParentLeaf b o C Q N) w := by
  let anchor := bCanonicalAmbientAnchor b o C N
  let s := listedMaskDescriptors A q N a t
  have hx : (w xy:E)∈tsupport (fun u=>anchoredAngularSymbol (F.toBAnchor N) i s w₀ anchor m₁ (xy.1,u)) :=
    tsupport_mul_subset_left h
  have hy : (w xy:E)∈tsupport (fun u=>anchoredAngularSymbol (F.toBAnchor N) i s w₀ anchor m₂ (xy.2,u)) := by
    rw [← far_tsupport_conj]
    exact tsupport_mul_subset_right h
  intro desc hd
  have hs := listedMaskDescriptors_nested A q N ha ht hd
  have hx' := (anchoredAngularSymbol_tsupport_tests (F.toBAnchor N) i s w₀ (w xy)
    anchor m₁ xy.1 hx desc hs).1
  have hy' := (anchoredAngularSymbol_tsupport_tests (F.toBAnchor N) i s w₀ (w xy)
    anchor m₂ xy.2 hy desc hs).1
  have hAx : (anchor desc (xy.1:E)).val=(suffixParentLeaf b o C P N xy.1).val.take desc.1 := by
    dsimp [anchor,bCanonicalAmbientAnchor]
    rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
  have hAy : (anchor desc (xy.2:E)).val=(suffixParentLeaf b o C Q N xy.2).val.take desc.1 := by
    dsimp [anchor,bCanonicalAmbientAnchor]
    rw [bCanonicalAnchor_val,suffixParentLeaf_eq_ambient]
  change w xy∈F.good (i+1) (desc,(anchor desc (xy.1:E)).val) at hx'
  change w xy∈F.good (i+1) (desc,(anchor desc (xy.2:E)).val) at hy'
  exact ⟨hAx ▸ hx',hAy ▸ hy'⟩

/-- The negative stationary cap gives the same exact named relation,
because all fixed original tests are antipodal. -/
theorem actualNamedFar_pair_tsupport_relation_signed
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (A : ℕ→ℝ) (q a t a' t' i : ℕ)
    (ha : a≤a') (ht : t'≤t)
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w₀ : DirectionSphere E) (m₁ m₂ : E→ℂ)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (xy : SuffixParent b o C P×SuffixParent b o C Q) :
    let amp := fun u : E =>
      anchoredAngularSymbol (F.toBAnchor N) i (listedMaskDescriptors A q N a t) w₀
        (bCanonicalAmbientAnchor b o C N) m₁ (xy.1,u) *
      conj (anchoredAngularSymbol (F.toBAnchor N) i (listedMaskDescriptors A q N a t) w₀
        (bCanonicalAmbientAnchor b o C N) m₂ (xy.2,u))
    (w xy:E)∈tsupport amp ∨ (-w xy:E)∈tsupport amp →
      xy∈actualSuffixTestRelation A q a' t' (i+1) F
        (suffixParentLeaf b o C P N) (suffixParentLeaf b o C Q N) w := by
  dsimp only
  intro h
  rcases h with h|h
  · exact actualNamedFar_pair_tsupport_relation b o C P Q A q a t a' t' i ha ht F w₀ m₁ m₂ w xy h
  · have H := actualNamedFar_pair_tsupport_relation b o C P Q A q a t a' t' i ha ht F w₀ m₁ m₂
      (fun xy=>-w xy) xy h
    intro desc hd
    exact ⟨(F.antipodal (i+1) _ (w xy)).mp (H desc hd).1,
      (F.antipodal (i+1) _ (w xy)).mp (H desc hd).2⟩

end
end Falconer
