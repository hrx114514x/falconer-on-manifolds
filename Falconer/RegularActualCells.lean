import Falconer.RegularLabelMassAssembly
import Falconer.RegularConditionalFrostman
import Falconer.RegularClassCounting

/-! The bottom-up regular labels are instantiated on actual half-open
dyadic leaves. The mass of the class in an ancestor cell is the exact
sum of original measure masses of its labelled descendant leaves. -/
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d N : ℕ}

abbrev GridLeaf (d N : ℕ) := {p : List (Fin d → Bool) // p.length = N}

def meshNode (depth : ℕ → ℕ) (j : ℕ) (l : GridLeaf d N) :
    List (Fin d → Bool) := l.val.take (depth j)

theorem meshNode_inj (depth : ℕ → ℕ) (h : depth 0 = N) :
    Function.Injective (meshNode (d:=d) (N:=N) depth 0) := by
  intro l l' he
  apply Subtype.ext
  rw [meshNode,meshNode,h,List.take_of_length_le (by rw [l.property]),
    List.take_of_length_le (by rw [l'.property])] at he
  exact he

theorem meshNode_coarse (depth : ℕ → ℕ)
    (h : ∀ j, depth (j+1) ≤ depth j) :
    ∀ j (l l' : GridLeaf d N), meshNode depth j l = meshNode depth j l' →
      meshNode depth (j+1) l = meshNode depth (j+1) l' := by
  intro j l l' he
  have H := congrArg (List.take (depth (j+1))) he
  simpa [meshNode,List.take_take,Nat.min_eq_left (h j)] using H

theorem descend_take_subset (C : FrostmanCube d) (p : List (Fin d → Bool)) (n : ℕ) :
    (C.descend p).carrier ⊆ (C.descend (p.take n)).carrier := by
  conv_lhs => rw [← List.take_append_drop n p]
  rw [descend_append]
  exact descend_subset _ _

theorem meshNode_length (depth : ℕ → ℕ) (j : ℕ) (l : GridLeaf d N)
    (hj : depth j ≤ N) : (meshNode depth j l).length = depth j := by
  simp [meshNode,l.property,Nat.min_eq_left hj]

theorem meshNode_eq_of_mem (C : FrostmanCube d) (depth : ℕ → ℕ) (j : ℕ)
    (hj : depth j ≤ N) (l : GridLeaf d N) (p : List (Fin d → Bool))
    (hp : p.length = depth j) {x : Fin d → ℝ}
    (hl : x ∈ (C.descend l.val).carrier) (hx : x ∈ (C.descend p).carrier) :
    meshNode depth j l = p :=
  C.descend_eq_of_mem _ _ ((meshNode_length depth j l hj).trans hp.symm)
    (C.descend_take_subset l.val (depth j) hl) hx

def originalLeafWeight (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (l : GridLeaf d N) : ℝ := (μ (C.descend l.val).carrier).toReal

def gridLeafUnion (C : FrostmanCube d) (s : Finset (GridLeaf d N)) :
    Set (Fin d → ℝ) := ⋃ l ∈ s, (C.descend l.val).carrier

theorem gridLeafUnion_measurable (C : FrostmanCube d) (s : Finset (GridLeaf d N)) :
    MeasurableSet (C.gridLeafUnion s) :=
  s.measurableSet_biUnion fun l _ => (C.descend l.val).carrier_measurable

theorem gridLeaf_pairwiseDisjoint (C : FrostmanCube d) (s : Finset (GridLeaf d N)) :
    (↑s : Set (GridLeaf d N)).PairwiseDisjoint (fun l => (C.descend l.val).carrier) := by
  intro a ha b hb hab
  change Disjoint (C.descend a.val).carrier (C.descend b.val).carrier
  rw [Set.disjoint_left]
  intro x hxa hxb
  apply hab
  exact Subtype.ext (C.descend_eq_of_mem _ _ (a.property.trans b.property.symm) hxa hxb)

theorem gridLeafUnion_mass (C : FrostmanCube d) (s : Finset (GridLeaf d N))
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] :
    (μ (C.gridLeafUnion s)).toReal = ∑ l ∈ s, C.originalLeafWeight μ l := by
  rw [gridLeafUnion,measure_biUnion_finset (C.gridLeaf_pairwiseDisjoint s)
    (fun l _ => (C.descend l.val).carrier_measurable), ENNReal.toReal_sum]
  · rfl
  · intro l _
    exact measure_ne_top _ _

def actualRegularClassLeaves (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N) :
    Finset (GridLeaf d N) :=
  s.filter fun l => regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth)
    (fun l => regularMassBin M (C.originalLeafWeight μ l)) J l =
      regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth)
        (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref

def actualRegularClassLaw (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N) :
    Measure (Fin d → ℝ) :=
  μ.restrict (C.gridLeafUnion (C.actualRegularClassLeaves μ s depth M J ref))

theorem gridLeafUnion_inter_node (C : FrostmanCube d)
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (j : ℕ)
    (hj : depth j ≤ N) (p : List (Fin d → Bool)) (hp : p.length = depth j) :
    C.gridLeafUnion s ∩ (C.descend p).carrier =
      C.gridLeafUnion (s.filter fun l => meshNode depth j l = p) := by
  ext x
  simp only [gridLeafUnion,Set.mem_inter_iff,Set.mem_iUnion,Finset.mem_filter]
  constructor
  · rintro ⟨⟨l,hl,hx⟩,hp'⟩
    exact ⟨l,⟨hl,C.meshNode_eq_of_mem depth j hj l p hp hx hp'⟩,hx⟩
  · rintro ⟨l,⟨hl,he⟩,hx⟩
    refine ⟨⟨l,hl,hx⟩,?_⟩
    rw [← he]
    exact C.descend_take_subset l.val (depth j) hx

theorem actualRegularClassLaw_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ)
    (M J : ℕ) (ref : GridLeaf d N) (j : ℕ) (hj : depth j ≤ N)
    (p : List (Fin d → Bool)) (hp : p.length = depth j) :
    ((C.actualRegularClassLaw μ s depth M J ref) (C.descend p).carrier).toReal =
      ∑ l ∈ regularFinalLeaves s (meshNode depth)
        (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref j p,
        C.originalLeafWeight μ l := by
  rw [actualRegularClassLaw,Measure.restrict_apply (C.descend p).carrier_measurable,
    inter_comm,C.gridLeafUnion_inter_node _ depth j hj p hp,C.gridLeafUnion_mass]
  congr 1
  ext l
  simp only [actualRegularClassLeaves,regularFinalLeaves,Finset.mem_filter]
  tauto

theorem gridLeafUnion_disjoint (C : FrostmanCube d)
    (s t : Finset (GridLeaf d N)) (h : Disjoint s t) :
    Disjoint (C.gridLeafUnion s) (C.gridLeafUnion t) := by
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [gridLeafUnion,Set.mem_iUnion] at hx hy
  obtain ⟨l,hl,hxl⟩ := hx
  obtain ⟨l',hl',hxl'⟩ := hy
  have he : l = l' := Subtype.ext
    (C.descend_eq_of_mem _ _ (l.property.trans l'.property.symm) hxl hxl')
  exact Finset.disjoint_left.mp h hl (he.symm ▸ hl')

theorem actualRegularClassLeaves_disjoint (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref ref' : GridLeaf d N)
    (hne : regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref ≠
      regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref') :
    Disjoint (C.actualRegularClassLeaves μ s depth M J ref)
      (C.actualRegularClassLeaves μ s depth M J ref') := by
  rw [Finset.disjoint_left]
  intro l hx hy
  exact hne ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

theorem actualRegularClassLeaves_cover (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) :
    C.gridLeafUnion s = ⋃ ref ∈ s, C.gridLeafUnion (C.actualRegularClassLeaves μ s depth M J ref) := by
  ext x
  simp only [gridLeafUnion,Set.mem_iUnion,actualRegularClassLeaves,Finset.mem_filter]
  constructor
  · rintro ⟨l,hl,hx⟩
    exact ⟨l,hl,l,⟨hl,rfl⟩,hx⟩
  · rintro ⟨ref,hr,l,⟨hl,he⟩,hx⟩
    exact ⟨l,hl,hx⟩

theorem actualRegularClassLaw_occupied_pos
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)
    (hw : ∀ l ∈ s, 0 < C.originalLeafWeight μ l)
    (j : ℕ) (hj : depth j ≤ N) (p : List (Fin d → Bool)) (hp : p.length = depth j)
    (hx : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref j p).Nonempty) :
    0 < ((C.actualRegularClassLaw μ s depth M J ref) (C.descend p).carrier).toReal := by
  rw [C.actualRegularClassLaw_mass μ s depth M J ref j hj p hp]
  obtain ⟨l,hl⟩ := hx
  exact (hw l (Finset.mem_filter.mp hl).1).trans_le
    (Finset.single_le_sum (f := C.originalLeafWeight μ) (fun l _ => ENNReal.toReal_nonneg) hl)

/-- At actual mesh cells the full original class law satisfies the
regular-label normalized estimate, with no model-weight substitution. -/
theorem actualRegularClassLaw_normalized_mass
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)
    (h0 : depth 0 = N) (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l ≤ 1)
    (i k : ℕ) (p r : List (Fin d → Bool)) (hrJ : i+k ≤ J)
    (hi : depth i ≤ N) (hik : depth (i+k) ≤ N)
    (hp : p.length = depth i) (hr : r.length = depth (i+k))
    (hx : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref i p).Nonempty)
    (hy : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref (i+k) r).Nonempty) :
    let mb := fun l => regularMassBin M (C.originalLeafWeight μ l)
    let b := fun j => (2:ℝ)^(Nat.log 2 (regularLabelChildren s (meshNode depth (j+1))
      (meshNode depth j)
      (regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth) mb j) ref).card)
    let Q := ∏ j ∈ Finset.range k, b (i+j)
    let ν := C.actualRegularClassLaw μ s depth M J ref
    (2^(i+k+1)*Q)⁻¹ ≤ (ν (C.descend p).carrier).toReal / (ν (C.descend r).carrier).toReal ∧
      (ν (C.descend p).carrier).toReal / (ν (C.descend r).carrier).toReal ≤ 2^(i+1)/Q := by
  dsimp only
  rw [C.actualRegularClassLaw_mass μ s depth M J ref i hi p hp,
    C.actualRegularClassLaw_mass μ s depth M J ref (i+k) hik r hr]
  exact regularFinalLabel_normalized_mass s (meshNode depth) (C.originalLeafWeight μ)
    M J ref (meshNode_inj depth h0) (meshNode_coarse depth hdepth) hw i k p r hrJ hx hy

/-- An intermediate dyadic cell intersects the selected class only via
actual terminal leaves. A positive mass supplies an occupied finer cell;
there is no selection of witnesses needed for the class law itself. -/
theorem actualRegularClassLaw_nonzero_exists_leaf
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)
    (p : List (Fin d → Bool)) (hp : p.length ≤ N)
    (hpos : C.actualRegularClassLaw μ s depth M J ref (C.descend p).carrier ≠ 0) :
    ∃ l ∈ C.actualRegularClassLeaves μ s depth M J ref, l.val.take p.length = p := by
  by_contra! h
  apply hpos
  rw [actualRegularClassLaw,Measure.restrict_apply (C.descend p).carrier_measurable]
  have he : (C.descend p).carrier ∩
      C.gridLeafUnion (C.actualRegularClassLeaves μ s depth M J ref) = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hxp,hxU⟩ := hx
    simp only [gridLeafUnion,Set.mem_iUnion] at hxU
    obtain ⟨l,hl,hxl⟩ := hxU
    apply h l hl
    exact C.meshNode_eq_of_mem (fun _ => p.length) 0 hp l p rfl hxl hxp
  rw [he,measure_empty]

/-- Exact class restriction has no boundary error across arbitrary finite
dyadic prefixes, including intermediate (non-mesh) depths. -/
theorem actualRegularClassLaw_intermediate_mass
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)
    (p : List (Fin d → Bool)) (hp : p.length ≤ N) :
    ((C.actualRegularClassLaw μ s depth M J ref) (C.descend p).carrier).toReal =
      ∑ l ∈ (C.actualRegularClassLeaves μ s depth M J ref).filter
        (fun l => l.val.take p.length = p), C.originalLeafWeight μ l := by
  rw [actualRegularClassLaw,Measure.restrict_apply (C.descend p).carrier_measurable,
    inter_comm,C.gridLeafUnion_inter_node _ (fun _ => p.length) 0 hp p rfl,
    C.gridLeafUnion_mass]
  rfl

/-- True masses along a terminal address are monotone, including non-mesh
depths. This is the bracketing step in the interpolation of the profile. -/
theorem original_prefix_mass_antitone (C : FrostmanCube d) (ν : Measure (Fin d → ℝ))
    [IsFiniteMeasure ν] (l : List (Fin d → Bool)) {n m : ℕ} (hnm : n ≤ m) :
    (ν (C.descend (l.take m)).carrier).toReal ≤
      (ν (C.descend (l.take n)).carrier).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  have h := C.descend_take_subset (l.take m) n
  rw [List.take_take,Nat.min_eq_left hnm] at h
  exact h

/-- Interpolate the mass of an actual arbitrary intermediate dyadic cell
between its occupied mesh ancestors/descendants. The same law and same
denominator are used at every scale. -/
theorem original_prefix_mass_interpolation
    (C : FrostmanCube d) (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    (l : List (Fin d → Bool)) {a j b : ℕ} (haj : a ≤ j) (hjb : j ≤ b)
    {x y m B D R e : ℝ} (hxy : x < y) (hR : 1 ≤ R) (hB : 0 ≤ B) (hBD : B ≤ D*(y-x))
    {t : ℝ} (hxt : x ≤ t) (hty : t ≤ y)
    (hlo : R^(-(m+B)-e) ≤ (ν (C.descend (l.take b)).carrier).toReal)
    (hhi : (ν (C.descend (l.take a)).carrier).toReal ≤ R^(-m+e)) :
    R^(-regularMeshLine x y m B t - (e+D*(y-x))) ≤
      (ν (C.descend (l.take j)).carrier).toReal ∧
    (ν (C.descend (l.take j)).carrier).toReal ≤
      R^(-regularMeshLine x y m B t + (e+D*(y-x))) :=
  regularMeshLine_intermediate hxy hR hB hBD hxt hty hlo hhi
    (C.original_prefix_mass_antitone ν l hjb) (C.original_prefix_mass_antitone ν l haj)

/-- A lower anchor mass and upper descendant mass at the same original
class law yield the true ratio budget used in projection. The endpoint
losses add in the exponent; there is no second class normalization. -/
theorem originalClass_profile_ratio_budget (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    (C : FrostmanCube d) (m : ℕ → ℝ) (p n : ℕ) (e : ℝ)
    (ha : (2:ℝ)^(-m p-e) ≤ (ν C.carrier).toReal)
    (hq : ∀ q : List (Fin d → Bool), q.length ≤ n →
      (ν (C.descend q).carrier).toReal ≤ (2:ℝ)^(-m (p+q.length)+e)) :
    ∀ q : List (Fin d → Bool), q.length ≤ n →
      ν (C.descend q).carrier ≤ ENNReal.ofReal ((2:ℝ)^(2*e)*(2:ℝ)^(m p-m (p+q.length))) *
        ν C.carrier := by
  intro q hq'
  have hpos : 0 < (2:ℝ)^(2*e)*(2:ℝ)^(m p-m (p+q.length)) := by positivity
  have he : (2:ℝ)^(-m (p+q.length)+e) =
      ((2:ℝ)^(2*e)*(2:ℝ)^(m p-m (p+q.length)))*(2:ℝ)^(-m p-e) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have h := (hq q hq').trans (he ▸ mul_le_mul_of_nonneg_left ha hpos.le)
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul hpos.le,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
  exact h'

/-- The true class law, with absolute profile bounds on the ancestor
and all descendants, produces a normalized fixed-support probability
law ready for the actual Fourier projection estimate. -/
theorem originalClass_profile_projection_ready
    (ν : Measure (Fin d → ℝ)) [IsFiniteMeasure ν]
    (C : FrostmanCube d) (m : ℕ → ℝ) (p n : ℕ) (e : ℝ)
    {S Amin : ℝ} (hS : 0 ≤ S)
    (hmin : ∀ j, j ≤ n → Amin ≤ m (p+j) - S*((p+j:ℕ):ℝ))
    (ha : (2:ℝ)^(-m p-e) ≤ (ν C.carrier).toReal)
    (hq : ∀ q : List (Fin d → Bool), q.length ≤ n →
      (ν (C.descend q).carrier).toReal ≤ (2:ℝ)^(-m (p+q.length)+e)) :
    ∃ τ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure τ ∧
      (∀ᵐ x ∂τ, ‖x‖ ≤ max 1 ((↑((Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2:ℝ≥0∞)).toReal)) : ℝ)) ∧
      (∀ r : ℝ, ((2:ℝ)^n)⁻¹ ≤ r → r ≤ 1 → ∀ z,
        τ (Metric.closedBall z r) ≤ ENNReal.ofReal (max 1 ((7:ℝ)^d*(2:ℝ)^(2*e)*
          (2:ℝ)^(m p-S*(p:ℝ)-Amin)*(2:ℝ)^S)*r^S)) := by
  have hpos : ν C.carrier ≠ 0 := by
    intro he
    rw [he,ENNReal.toReal_zero] at ha
    exact (not_le_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)) ha
  exact C.conditionalLaw_projection_ready ν m p n hS (by positivity)
    hpos (measure_ne_top _ _) hmin (C.originalClass_profile_ratio_budget ν m p n e ha hq)

end
end FrostmanCube
end Falconer
