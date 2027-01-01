import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! The fixed-size matrix formula supplies a Borel moving tangent label.
No continuously varying basis of the moving tangent plane is chosen.
Nonsingularity (and any smooth geodesic log-collar estimates) are separate
geometric inputs; the formula is measurable even at singular matrices. -/
open Set Matrix
open scoped Matrix.L2OpNorm

namespace Falconer
namespace PlateProjectionBorel
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev Mat (n : Type*) := Matrix n n ℝ
scoped instance : MeasurableSpace (Mat n) := borel _
scoped instance : BorelSpace (Mat n) := ⟨rfl⟩

def normalDerivative (P A : Mat n) : Mat n := (1-P)*A

def normalGram (P A : Mat n) : Mat n :=
  P + normalDerivative P A * (normalDerivative P A)ᵀ

def tangentLabel (P A : Mat n) : Mat n :=
  1 - (normalDerivative P A)ᵀ * (normalGram P A)⁻¹ * normalDerivative P A

theorem continuous_normalDerivative (P : Mat n) :
    Continuous (normalDerivative P) :=
  continuous_const.matrix_mul continuous_id

theorem continuous_normalGram (P : Mat n) :
    Continuous (normalGram P) :=
  continuous_const.add ((continuous_normalDerivative P).matrix_mul
    (continuous_normalDerivative P).matrix_transpose)

theorem continuousAt_matrixInverse (S : Mat n) (hS : S.det ≠ 0) :
    ContinuousAt (Inv.inv : Mat n → Mat n) S := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hS

theorem continuousAt_tangentLabel (P A : Mat n) (h : (normalGram P A).det ≠ 0) :
    ContinuousAt (tangentLabel P) A := by
  unfold tangentLabel
  exact continuousAt_const.sub (((continuous_normalDerivative P).matrix_transpose.continuousAt.mul
    ((continuousAt_matrixInverse (normalGram P A) h).comp
      (continuous_normalGram P).continuousAt)).mul
        (continuous_normalDerivative P).continuousAt)

theorem continuousOn_tangentLabel (P : Mat n) :
    ContinuousOn (tangentLabel P) {A | (normalGram P A).det ≠ 0} :=
  fun A hA => (continuousAt_tangentLabel P A hA).continuousWithinAt

theorem isOpen_nonsingularLabelDomain (P : Mat n) :
    IsOpen {A | (normalGram P A).det ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage (continuous_normalGram P).matrix_det

theorem measurable_matrixInverse : Measurable (Inv.inv : Mat n → Mat n) := by
  have h : (Inv.inv : Mat n → Mat n) =
      fun A => (A.det)⁻¹ • A.adjugate := by
    funext A
    rw [Matrix.inv_def,Ring.inverse_eq_inv]
  rw [h]
  exact (measurable_inv.comp continuous_id.matrix_det.measurable).smul
    continuous_id.matrix_adjugate.measurable

theorem measurable_tangentLabel (P : Mat n) : Measurable (tangentLabel P) := by
  unfold tangentLabel
  exact measurable_const.sub
    (((continuous_normalDerivative P).matrix_transpose.measurable.mul
      (measurable_matrixInverse.comp (continuous_normalGram P).measurable)).mul
        (continuous_normalDerivative P).measurable)

/-- Transpose is a continuous real-linear map in the operator norm. -/
def transposeCLM : Mat n →L[ℝ] Mat n where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  cont := continuous_id.matrix_transpose

theorem contDiff_transpose {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun A : Mat n => Aᵀ) :=
  (transposeCLM (n := n)).contDiff

theorem contDiff_normalDerivative (P : Mat n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (normalDerivative P) :=
  contDiff_const.mul contDiff_id

theorem contDiff_normalGram (P : Mat n) {k : WithTop ℕ∞} :
    ContDiff ℝ k (normalGram P) :=
  contDiff_const.add ((contDiff_normalDerivative P).mul
    (contDiff_transpose.comp (contDiff_normalDerivative P)))

theorem contDiffAt_matrixInverse (S : Mat n) (hS : S.det ≠ 0)
    {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (Inv.inv : Mat n → Mat n) S := by
  have hU : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS)
  obtain ⟨u, hu⟩ := hU
  rw [← hu]
  have hf : (Inv.inv : Mat n → Mat n) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  rw [hf]
  exact contDiffAt_ringInverse (n := k) ℝ u

theorem contDiffAt_tangentLabel (P A : Mat n) (h : (normalGram P A).det ≠ 0)
    {k : WithTop ℕ∞} : ContDiffAt ℝ k (tangentLabel P) A := by
  unfold tangentLabel
  exact contDiffAt_const.sub (((contDiff_transpose.comp
    (contDiff_normalDerivative P)).contDiffAt.mul
    ((contDiffAt_matrixInverse (normalGram P A) h).comp A
      (contDiff_normalGram P).contDiffAt)).mul
        (contDiff_normalDerivative P).contDiffAt)

theorem contDiffOn_tangentLabel (P : Mat n) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (tangentLabel P) {A | (normalGram P A).det ≠ 0} :=
  fun A hA => (contDiffAt_tangentLabel P A hA).contDiffWithinAt

/-- Collar-local continuous derivative fields suffice; extend arbitrarily
off the measurable collar without changing any actual label there. -/
theorem exists_measurable_collarLabel {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (U : Set Y) (hU : MeasurableSet U)
    (P : Mat n) (A : Y → Mat n) (hA : ContinuousOn A U) :
    ∃ L : Y → Mat n, Measurable L ∧
      ∀ y ∈ U, L y = tangentLabel P (A y) := by
  have hm : Measurable (fun y : U => tangentLabel P (A y)) :=
    (measurable_tangentLabel P).comp (hA.restrict.measurable)
  obtain ⟨L,hL,he⟩ :=
    (MeasurableEmbedding.subtype_coe hU).exists_measurable_extend hm (fun _ => ⟨0⟩)
  exact ⟨L,hL,fun y hy => congrFun he ⟨y,hy⟩⟩


variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A finite certificate family covers each deleted relation piece; its
pair-gap event retains these labels explicitly rather than selecting a
measurable reference plane in each pin fibre. -/
def labelledGap (F : Finset I) (C : I → Set (Y × X))
    (L : I → Y → Mat n) (δ : ℝ) : Set (Y × (X × X)) :=
  ⋃ i ∈ F, ⋃ j ∈ F,
    {p | (p.1,p.2.1) ∈ C i ∧ (p.1,p.2.2) ∈ C j ∧
      δ < ‖L i p.1 - L j p.1‖}

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem mem_labelledGap (F : Finset I) (C : I → Set (Y × X))
    (L : I → Y → Mat n) (δ : ℝ) (y : Y) (x x' : X) :
    (y,x,x') ∈ labelledGap F C L δ ↔
      ∃ i ∈ F, ∃ j ∈ F, (y,x) ∈ C i ∧ (y,x') ∈ C j ∧
        δ < ‖L i y - L j y‖ := by
  simp [labelledGap]; aesop

theorem measurableSet_labelledGap (F : Finset I) (C : I → Set (Y × X))
    (hC : ∀ i ∈ F, MeasurableSet (C i))
    (L : I → Y → Mat n) (hL : ∀ i ∈ F, Measurable (L i)) (δ : ℝ) :
    MeasurableSet (labelledGap F C L δ) := by
  apply F.measurableSet_biUnion
  intro i hi
  apply F.measurableSet_biUnion
  intro j hj
  have h₁ : MeasurableSet {p : Y × (X × X) | (p.1,p.2.1) ∈ C i} := (measurable_fst.prodMk measurable_snd.fst) (hC i hi)
  have h₂ : MeasurableSet {p : Y × (X × X) | (p.1,p.2.2) ∈ C j} := (measurable_fst.prodMk measurable_snd.snd) (hC j hj)
  have h₃ : Measurable (fun p : Y × (X × X) => ‖L i p.1 - L j p.1‖) :=
    (((hL i hi).comp measurable_fst).sub ((hL j hj).comp measurable_fst)).norm
  exact h₁.inter (h₂.inter (measurableSet_lt measurable_const h₃))

/-- Matrix formula itself suffices, with measurable derivative in fixed
coordinates. The real operator norm is used for the gap. -/
theorem measurableSet_matrixGap (F : Finset I) (C : I → Set (Y × X))
    (hC : ∀ i ∈ F, MeasurableSet (C i))
    (P : I → Mat n) (A : I → Y → Mat n)
    (hA : ∀ i ∈ F, Measurable (A i)) (δ : ℝ) :
    MeasurableSet (labelledGap F C (fun i y => tangentLabel (P i) (A i y)) δ) :=
  measurableSet_labelledGap F C hC _ (fun i hi =>
    (measurable_tangentLabel (P i)).comp (hA i hi)) δ

/-- For actual finite cell rectangles, the label can also require an
arbitrary measurable deletion mask. -/
theorem measurableSet_maskedCellGap (F : Finset I)
    (U : I → Set X) (V : I → Set Y)
    (hU : ∀ i ∈ F, MeasurableSet (U i)) (hV : ∀ i ∈ F, MeasurableSet (V i))
    (D : Set (Y × X)) (hD : MeasurableSet D)
    (P : I → Mat n) (A : I → Y → Mat n)
    (hA : ∀ i ∈ F, Measurable (A i)) (δ : ℝ) :
    MeasurableSet (labelledGap F (fun i => (V i ×ˢ U i) ∩ D)
      (fun i y => tangentLabel (P i) (A i y)) δ) :=
  measurableSet_matrixGap F _ (fun i hi => ((hV i hi).prod (hU i hi)).inter hD)
    P A hA δ

omit [Fintype n] [DecidableEq n] in
/-- The Borel projection label on a finite labelled union can be made a
single total measurable map when overlapping labels agree. This is not
a reference-plane choice on the removed-pair fibres. -/
theorem exists_measurable_cellLabel
    (F : Finset I) (C : I → Set (Y × X))
    (hC : ∀ i ∈ F, MeasurableSet (C i))
    (L : I → Y → Mat n) (hL : ∀ i ∈ F, Measurable (L i))
    (hcompat : ∀ i ∈ F, ∀ j ∈ F, ∀ p ∈ C i ∩ C j, L i p.1 = L j p.1) :
    ∃ f : Y × X → Mat n, Measurable f ∧
      (∀ i ∈ F, ∀ p ∈ C i, f p = L i p.1) := by
  classical
  let D : Set (Y × X) := ⋃ i ∈ F, C i
  have hD : MeasurableSet D := F.measurableSet_biUnion hC
  have hm : ∀ p, p ∈ D ↔ ∃ i ∈ F, p ∈ C i := by
    intro p
    simp [D,and_comm]
  let f : Y × X → Mat n := fun p =>
    if h : ∃ i ∈ F, p ∈ C i then L h.choose p.1 else 0
  have hf : ∀ i ∈ F, ∀ p ∈ C i, f p = L i p.1 := by
    intro i hi p hp
    have h : ∃ j ∈ F, p ∈ C j := ⟨i,hi,hp⟩
    simp only [f,dif_pos h]
    exact hcompat h.choose h.choose_spec.1 i hi p ⟨h.choose_spec.2,hp⟩
  refine ⟨f, ?_, hf⟩
  intro S hS
  have heq : f ⁻¹' S =
      (⋃ i ∈ F, C i ∩ (fun p : Y × X => L i p.1) ⁻¹' S) ∪
      (if (0 : Mat n) ∈ S then Dᶜ else ∅) := by
    ext p
    by_cases hd : p ∈ D
    · obtain ⟨i,hi,hp⟩ := (hm p).mp hd
      constructor
      · intro h
        apply Or.inl
        simp only [mem_iUnion,mem_inter_iff,mem_preimage]
        exact ⟨i,hi,hp,by simpa only [mem_preimage,hf i hi p hp] using h⟩
      · intro h
        rcases h with h|h
        · simp only [mem_iUnion,mem_inter_iff,mem_preimage] at h
          obtain ⟨j,hj,hpj,hLjp⟩ := h
          simpa only [mem_preimage,hf j hj p hpj] using hLjp
        · by_cases hz : (0 : Mat n) ∈ S <;> simp [hz,hd] at h
    · have hn : ¬ ∃ i ∈ F, p ∈ C i := mt (hm p).mpr hd
      have h0 : f p = 0 := dif_neg hn
      have hnone : p ∉ ⋃ i ∈ F, C i ∩ (fun p : Y × X => L i p.1) ⁻¹' S := by
        intro h
        simp only [mem_iUnion,mem_inter_iff,mem_preimage] at h
        obtain ⟨j,hj,hpj,_⟩ := h
        exact hn ⟨j,hj,hpj⟩
      by_cases hz : (0 : Mat n) ∈ S <;> simp [h0,hd,hnone,hz]
  rw [heq]
  refine (F.measurableSet_biUnion fun i hi =>
    (hC i hi).inter (((hL i hi).comp measurable_fst) hS)).union ?_
  split_ifs
  · exact hD.compl
  · exact MeasurableSet.empty

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- With agreement on cell overlaps, the finite certificate event
is exactly the strict gap between the two actual labels on the
deleted relation. -/
theorem labelledGap_eq_cellLabel
    (F : Finset I) (C : I → Set (Y × X)) (L : I → Y → Mat n)
    (f : Y × X → Mat n)
    (hf : ∀ i ∈ F, ∀ p ∈ C i, f p = L i p.1) (δ : ℝ) :
    labelledGap F C L δ =
      {p | (p.1,p.2.1) ∈ (⋃ i ∈ F, C i) ∧ (p.1,p.2.2) ∈ (⋃ i ∈ F, C i) ∧
        δ < ‖f (p.1,p.2.1) - f (p.1,p.2.2)‖} := by
  ext p
  rcases p with ⟨y,x,x'⟩
  rw [mem_labelledGap]
  simp only [mem_setOf_eq,mem_iUnion]
  constructor
  · rintro ⟨i,hi,j,hj,hp,hp',hgap⟩
    exact ⟨⟨i,hi,hp⟩,⟨j,hj,hp'⟩,by simpa only [hf i hi (y,x) hp,hf j hj (y,x') hp']⟩
  · rintro ⟨⟨i,hi,hp⟩,⟨j,hj,hp'⟩,hgap⟩
    exact ⟨i,hi,j,hj,hp,hp',by simpa only [hf i hi (y,x) hp,hf j hj (y,x') hp'] using hgap⟩

end
end PlateProjectionBorel
end Falconer
