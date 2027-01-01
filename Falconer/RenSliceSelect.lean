import Falconer.RenSliceActualOverlap
import Falconer.RenExhaustionProjection
import Mathlib.MeasureTheory.Function.Floor
open Set Finset MeasureTheory
namespace Falconer
noncomputable section
attribute [local instance] Classical.propDecidable
variable {Ω L : Type*} [MeasurableSpace Ω]

def renSliceSelect (P : Ω → L → Prop) (ω : Ω) : List L → Option L
  | [] => none
  | l :: ls => if P ω l then some l else renSliceSelect P ω ls

theorem renSliceSelect_good (P : Ω → L → Prop) (ω : Ω) (ls : List L)
    {l : L} (h : renSliceSelect P ω ls = some l) : l ∈ ls ∧ P ω l := by
  induction ls with
  | nil => simp [renSliceSelect] at h
  | cons x xs ih =>
    by_cases hx : P ω x
    · have he : x = l := by simpa [renSliceSelect,hx] using h
      subst l
      exact ⟨by simp,hx⟩
    · have h' : renSliceSelect P ω xs = some l := by simpa [renSliceSelect,hx] using h
      exact ⟨List.mem_cons_of_mem _ (ih h').1,(ih h').2⟩

theorem renSliceSelect_exists (P : Ω → L → Prop) (ω : Ω) (ls : List L)
    (h : ∃ l ∈ ls, P ω l) : ∃ l, renSliceSelect P ω ls = some l := by
  induction ls with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : P ω x
    · exact ⟨x,by simp [renSliceSelect,hx]⟩
    · obtain ⟨l,hl,hPl⟩ := h
      have hls : l ∈ xs := by
        rcases List.mem_cons.mp hl with rfl|hl
        · exact (hx hPl).elim
        · exact hl
      obtain ⟨l',hl'⟩ := ih ⟨l,hls,hPl⟩
      exact ⟨l',by simpa [renSliceSelect,hx] using hl'⟩

theorem renSliceSelect_fibre (P : Ω → L → Prop) (ls : List L)
    (hP : ∀ l ∈ ls, MeasurableSet {ω | P ω l}) (r : Option L) :
    MeasurableSet {ω | renSliceSelect P ω ls = r} := by
  induction ls with
  | nil =>
    have h : {ω : Ω | renSliceSelect P ω [] = r} =
        (if none = r then Set.univ else ∅) := by ext ω; by_cases hr : none = r <;> simp [renSliceSelect,hr]
    rw [h]
    split <;> simp
  | cons l ls ih =>
    have hhead := hP l (by simp)
    have htail := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
    have h : {ω : Ω | renSliceSelect P ω (l::ls) = r} =
      ({ω | P ω l} ∩ (if some l = r then Set.univ else ∅)) ∪
        (({ω | P ω l}ᶜ) ∩ {ω | renSliceSelect P ω ls = r}) := by
      ext ω
      by_cases hp : P ω l <;> by_cases hr : some l = r <;> simp [renSliceSelect,hp,hr]
    rw [h]
    exact (hhead.inter (by split <;> simp)).union (hhead.compl.inter htail)

theorem renSliceSelect_total (P : Ω → L → Prop) (ls : List L)
    (hP : ∀ l ∈ ls, MeasurableSet {ω | P ω l})
    (h : ∀ ω, ∃ l ∈ ls, P ω l)
    (l₀ : L) :
    ∃ f : Ω → L, (∀ ω, f ω ∈ ls ∧ P ω (f ω)) ∧
      ∀ r : L, MeasurableSet {ω | f ω = r} := by
  let f := fun ω => (renSliceSelect P ω ls).getD l₀
  have hs (ω : Ω) : renSliceSelect P ω ls = some (f ω) := by
    obtain ⟨l,hl⟩ := renSliceSelect_exists P ω ls (h ω)
    simp [f,hl]
  refine ⟨f,fun ω => renSliceSelect_good P ω ls (hs ω),?_⟩
  intro r
  have he : {ω | f ω = r} = {ω | renSliceSelect P ω ls = some r} := by
    ext ω
    simp [hs ω]
  rw [he]
  exact renSliceSelect_fibre P ls hP (some r)

end
end Falconer


open Set Finset MeasureTheory
open scoped Pointwise
namespace Falconer
noncomputable section
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem renSliceProjection_bad_select {T Z : Type*} [DecidableEq T] [DecidableEq Z]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (F : Finset T) (π : Ω → T → Z)
    (hπ : ∀ t, Measurable (fun ω => π ω t)) (ρ : ℝ) (M : ℕ)
    (hbad : ∀ ω, ω ∈ renProjectionBad F π ρ M) :
    ∃ W : Ω → Finset T,
      (∀ ω, W ω ⊆ F ∧ ρ*(F.card:ℝ) ≤ (W ω).card ∧
        ((W ω).image (π ω)).card ≤ M) ∧
      ∀ V, MeasurableSet {ω | W ω = V} := by
  classical
  let P : Ω → Finset T → Prop := fun ω V =>
      ρ*(F.card:ℝ) ≤ V.card ∧ (V.image (π ω)).card ≤ M
  have hP (V : Finset T) : MeasurableSet {ω | P ω V} := by
    change MeasurableSet {ω | ρ*(F.card:ℝ) ≤ V.card ∧ (V.image (π ω)).card ≤ M}
    have he : {ω | ρ*(F.card:ℝ) ≤ V.card ∧ (V.image (π ω)).card ≤ M} =
      (if ρ*(F.card:ℝ) ≤ V.card then {ω | (V.image (π ω)).card ≤ M} else ∅) := by
      ext ω
      by_cases h : ρ*(F.card:ℝ) ≤ V.card <;> simp [h]
    rw [he]
    split
    · exact renProjectionImage_measurable V π hπ M
    · exact MeasurableSet.empty
  obtain ⟨W,hW,hmeas⟩ := renSliceSelect_total P F.powerset.toList (fun V _ => hP V)
    (fun ω => by
      obtain ⟨V,hV,hcard,himg⟩ := hbad ω
      exact ⟨V,by simpa using Finset.mem_powerset.mpr hV,⟨hcard,himg⟩⟩) ∅
  refine ⟨W,?_,hmeas⟩
  intro ω
  obtain ⟨hmem,hgood⟩ := hW ω
  exact ⟨Finset.mem_powerset.mp (by simpa using hmem),hgood⟩

theorem renSliceAddr_measurable {d : ℕ} (δ : ℝ)
    (f : Ω → (Fin d → ℝ)) (hf : ∀ i, Measurable (fun ω => f ω i)) :
    Measurable (fun ω => renBSGAddr δ (f ω)) := by
  apply measurable_pi_lambda
  intro i
  exact Int.measurable_floor.comp ((hf i).div_const δ)

/-- Actual scaled half-open cell address maps are measurable in the
slice parameter. -/
theorem renSliceAddr_scaled_measurable {d : ℕ} (δ : ℝ)
    (a : Ω → ℝ) (ha : Measurable a) (x : RenScalarSpace d) :
    Measurable (fun ω => renBSGAddr δ (fun i => a ω * x i)) := by
  exact renSliceAddr_measurable δ _ (fun i => ha.mul_const (x i))

theorem renSliceAddr_affine_measurable {d : ℕ} (δ : ℝ)
    (a : Ω → ℝ) (ha : Measurable a) (x y : RenScalarSpace d) :
    Measurable (fun ω => renBSGAddr δ (fun i => a ω * x i + (1-a ω)*y i)) := by
  exact renSliceAddr_measurable δ _ (fun i =>
    (ha.mul_const (x i)).add ((measurable_const.sub ha).mul_const (y i)))

theorem renSliceImage_card_ge_measurable {T Z : Type*} [DecidableEq T] [DecidableEq Z]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (W : Finset T) (π : Ω → T → Z) (hπ : ∀ x, Measurable (fun ω => π ω x)) (l : ℕ) :
    MeasurableSet {ω | l ≤ (W.image (π ω)).card} := by
  cases l with
  | zero => simp
  | succ l =>
    have he : {ω | l+1 ≤ (W.image (π ω)).card} =
        {ω | (W.image (π ω)).card ≤ l}ᶜ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_compl_iff]
      omega
    rw [he]
    exact (renProjectionImage_measurable W π hπ l).compl

end
end Falconer


open Set Finset MeasureTheory
namespace Falconer
noncomputable section
attribute [local instance] Classical.propDecidable
variable {A B G : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq G] [AddCommGroup G]

theorem renSliceBSG_original_lift (P : Finset A) (Q : Finset B)
    (W : Finset (A×B)) (hW : W ⊆ P.product Q)
    (p : A → G) (q : B → G) {K : ℝ} (hK : 1 ≤ K)
    (hedge : ((P.image p).card:ℝ)*(Q.image q).card/K ≤
        (W.image (fun e => (p e.1,q e.2))).card)
    (hsmall : ((W.image (fun e => p e.1+q e.2)).card:ℝ) ≤
      K*Real.sqrt (((P.image p).card:ℝ)*(Q.image q).card)) :
    ∃ P' ⊆ P, ∃ Q' ⊆ Q, ∃ W' ⊆ W,
      W' ⊆ P'.product Q' ∧
      ((P.image p).card:ℝ)/(16*K^2) ≤ (P'.image p).card ∧
      ((Q.image q).card:ℝ)/(16*K^2) ≤ (Q'.image q).card ∧
      (((P'.product Q').image (fun e => p e.1+q e.2)).card:ℝ) ≤
        4096*K^8*Real.sqrt (((P.image p).card:ℝ)*(Q.image q).card) ∧
      ((P.image p).card:ℝ)*(Q.image q).card/(16*K^2) ≤
        (W'.image (fun e => (p e.1,q e.2))).card := by
  classical
  let E := W.image (fun e => (p e.1,q e.2))
  have hE : E ⊆ (P.image p).product (Q.image q) := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := mem_image.mp he
    obtain ⟨hp,hq⟩ := mem_product.mp (hW hw)
    exact mem_product.mpr ⟨mem_image_of_mem p hp,mem_image_of_mem q hq⟩
  have hsmall' : ((E.image (fun e => e.1+e.2)).card:ℝ) ≤
      K*Real.sqrt (((P.image p).card:ℝ)*(Q.image q).card) := by
    simpa only [E,Finset.image_image,Function.comp_apply] using hsmall
  obtain ⟨U,hU,V,hV,hcardU,hcardV,hsum,hE'⟩ :=
    renBSG_finite_edges (P.image p) (Q.image q) E hE hK hedge hsmall'
  let P' := P.filter (fun x => p x ∈ U)
  let Q' := Q.filter (fun y => q y ∈ V)
  let W' := W.filter (fun e => p e.1 ∈ U ∧ q e.2 ∈ V)
  have hP : P'.image p = U := by
    ext u
    constructor
    · rintro hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hx).2
    · intro hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hU hu)
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hu⟩,rfl⟩
  have hQ : Q'.image q = V := by
    ext v
    constructor
    · rintro hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hy).2
    · intro hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (hV hv)
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hv⟩,rfl⟩
  have hW' : W'.image (fun e => (p e.1,q e.2)) = E∩U.product V := by
    ext e
    constructor
    · intro he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      obtain ⟨hw₁,hw₂,hw₃⟩ := mem_filter.mp hw
      exact mem_inter.mpr ⟨mem_image_of_mem _ hw₁,mem_product.mpr ⟨hw₂,hw₃⟩⟩
    · intro he
      obtain ⟨hE,hUV⟩ := mem_inter.mp he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hE
      obtain ⟨hu,hv⟩ := mem_product.mp hUV
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hu,hv⟩,rfl⟩
  have hsum' : (P'.product Q').image (fun e => p e.1+q e.2) =
      (U.product V).image (fun e => e.1+e.2) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      obtain ⟨hw₁,hw₂⟩ := mem_product.mp hw
      have hu : p w.1 ∈ U := by rw [← hP]; exact mem_image_of_mem p hw₁
      have hv : q w.2 ∈ V := by rw [← hQ]; exact mem_image_of_mem q hw₂
      exact mem_image.mpr ⟨(p w.1,q w.2),mem_product.mpr ⟨hu,hv⟩,rfl⟩
    · intro hz
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      obtain ⟨he₁,he₂⟩ := mem_product.mp he
      rw [← hP] at he₁
      rw [← hQ] at he₂
      obtain ⟨x,hx,hxe⟩ := mem_image.mp he₁
      obtain ⟨y,hy,hye⟩ := mem_image.mp he₂
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,by simp [hxe,hye]⟩
  refine ⟨P',filter_subset _ _,Q',filter_subset _ _,W',filter_subset _ _,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨hw₁,hu,hv⟩ := mem_filter.mp hw
    obtain ⟨hp,hq⟩ := mem_product.mp (hW hw₁)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp,hu⟩,mem_filter.mpr ⟨hq,hv⟩⟩
  · rwa [hP]
  · rwa [hQ]
  · rwa [hsum']
  · rwa [hW']

end
end Falconer
