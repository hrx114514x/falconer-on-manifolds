import Falconer.RenActualBushPlateBridge
import Falconer.RenActualTubeWitness
import Falconer.RenBushAxisWitness

/-! The original bad-direction selected finite anchor lists become
literal canonical graph tube labels on the same occupied spatial cells.
Dominant-chart rounding is performed once per direction label, and
all incidence, cardinal and directional tests use that same map. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators

variable {d : ℕ}
abbrev RenGraphSampleSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem renGraph_ofLine_axis_near
    (b : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
    {δ : ℝ} (hδ : 0 < δ) (a w : RenGraphSampleSpace d) (hw : ‖w‖ = 1)
    (k : Fin d) (hk : b.repr w k ≠ 0) :
    let T := RenGraphNetTube.ofLine δ (fun j => b.repr a j) (fun j => b.repr w j) k
    dist w (T.physicalAxis b δ) ≤ 2*(d:ℝ)*δ ∨
      dist w (-(T.physicalAxis b δ)) ≤ 2*(d:ℝ)*δ := by
  dsimp only
  let w' := fun j => b.repr w j
  let a' := fun j => b.repr a j
  let T := RenGraphNetTube.ofLine δ a' w' k
  let v := renGraphLift b (T.sl δ)
  have hvk : b.repr v k = 1 := by
    rw [show v = renGraphLift b (T.sl δ) by rfl,renGraphLift_coord]
    simp [RenGraphNetTube.sl,T,RenGraphNetTube.ofLine]
  have hv : 1 ≤ ‖v‖ := by
    have hh := abs_real_inner_le_norm (b k) v
    rw [b.norm_eq_one,one_mul,← b.repr_apply_apply,hvk,abs_one] at hh
    exact hh
  have hs : renGraphSlope w' k = (w' k)⁻¹ • w' := by
    funext j
    simp [renGraphSlope,div_eq_mul_inv,mul_comm]
  have hlift : renGraphLift b (renGraphSlope w' k) = (w' k)⁻¹ • w := by
    rw [hs,renGraphLift_smul,show renGraphLift b w'=w from b.sum_repr w]
  have herr : ‖v-(w' k)⁻¹ • w‖ ≤ (d:ℝ)*δ := by
    rw [← hlift,show v=renGraphLift b (T.sl δ) by rfl,← renGraphLift_sub]
    apply renGraphLift_coord_bound b _ hδ.le
    intro j
    change |T.sl δ j-renGraphSlope w' k j| ≤ δ
    rw [show T=RenGraphNetTube.ofLine δ a' w' k from rfl,RenGraphNetTube.ofLine_sl]
    exact ren_rounded_slope_error hδ w' k hk j
  obtain ⟨s,hs,hnear⟩ := renUnit_axis_error v w ((w' k)⁻¹) ((d:ℝ)*δ) 1 hw
    (by norm_num) hv (by positivity) herr
  change ‖T.physicalAxis b δ-s • w‖ ≤ 2*((d:ℝ)*δ)/1 at hnear
  rw [div_one] at hnear
  rcases hs with hs|hs
  · left
    rw [hs,one_smul,norm_sub_rev] at hnear
    simpa [dist_eq_norm,mul_assoc] using hnear
  · right
    rw [hs,neg_one_smul,sub_neg_eq_add,add_comm] at hnear
    simpa [dist_eq_norm,sub_neg_eq_add,mul_assoc] using hnear

/-- Exact selected graph relation obtained directly from original
Borel lists; graph tags are integer slope/intercept addresses and
cannot be duplicated by repeated sample direction labels. -/
theorem ren_actual_graph_lists {n : ℕ} (hn : 0 < n)
    (b : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
    (o : Fin d → ℝ) (α : Measure (RenGraphSampleSpace d))
    (G : Finset (RenGraphSampleSpace d)) (m : ℕ)
    {δ C c : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (l : Fin n → RenGraphSampleSpace d)
    (hl : ∀ i, l i ∈ renBadDirections α G m (C*δ) (ENNReal.ofReal c))
    (hunit : ∀ i, ‖l i‖ = 1)
    (P : Finset (Fin d → ℤ)) (rep : (Fin d → ℤ) → RenGraphSampleSpace d)
    (hAddr : ∀ p ∈ P, renBushAddress o δ (fun j => b.repr (rep p) j) = p)
    (hB : ∀ p ∈ P, ∀ j, |b.repr (rep p) j| ≤ 1)
    (hRich : ∀ p ∈ P, rep p ∈ renRichRegion
      (renBadSelectedRelation α G m (C*δ) (ENNReal.ofReal c)) l c) :
    ∃ (S : Finset (RenGraphNetTube d)) (E : Finset ((Fin d → ℤ) × RenGraphNetTube d))
      (lists : Fin n → Finset (RenGraphNetTube d))
      (inc : (Fin d → ℤ) → Finset (Fin n))
      (f : (Fin d → ℤ) → Fin n → RenGraphNetTube d),
      S = Finset.univ.biUnion lists ∧
      S.card ≤ n*m ∧
      (∀ i, (lists i).card ≤ m) ∧
      (∀ t ∈ S, t.canonical ∧ ∀ j, |t.sl δ j| ≤ 2) ∧
      (∀ i, ∀ t ∈ lists i, dist (l i) (t.physicalAxis b δ) ≤ 2*(d:ℝ)*δ ∨
        dist (l i) (-(t.physicalAxis b δ)) ≤ 2*(d:ℝ)*δ) ∧
      (∀ p ∈ P, (n:ℝ)*c/4 ≤ (inc p).card) ∧
      (∀ p ∈ P, ∀ i ∈ inc p, f p i ∈ lists i ∧
        (f p i).hit δ ((2*C+5)*δ) (RenGraphNetTube.gridPoint o δ p)) ∧
      (∀ z ∈ E, z.1 ∈ P ∧ z.2 ∈ S ∧
        z.2.hit δ ((2*C+5)*δ) (RenGraphNetTube.gridPoint o δ z.1)) ∧
      (∀ p ∈ P, RenGraphNetTube.pointBush S E p = (inc p).image (f p)) := by
  classical
  obtain ⟨A,hA,hiff,hcount⟩ := ren_actual_anchor_lists hn α G m (C*δ) hc l hl
  let w := fun i : Fin n => fun j : Fin d => b.repr (l i) j
  have hw (i : Fin n) : w i ≠ (0:Fin d → ℝ) := by
    intro h
    have he : b.repr (l i) = 0 := by
      ext j
      exact congrFun h j
    have hz : l i = 0 := b.repr.injective (by simpa using he)
    have hh := hunit i
    rw [hz,norm_zero] at hh
    norm_num at hh
  have hchart (i : Fin n) := ren_dominant_chart (w i) (hw i)
  choose k hk hdom hcoord hs using hchart
  let code := fun i a => RenGraphNetTube.ofLine δ (fun j => b.repr a j) (w i) (k i)
  let lists : Fin n → Finset (RenGraphNetTube d) := fun i => (A i).image (code i)
  let inc : (Fin d → ℤ) → Finset (Fin n) := fun p =>
    Finset.univ.filter fun i => ∃ a ∈ A i, rep p ∈ renAnchorTube (l i) a (C*δ)
  have hex (p : Fin d → ℤ) (i : Fin n) (hi : i ∈ inc p) :
      ∃ a ∈ A i, rep p ∈ renAnchorTube (l i) a (C*δ) :=
    (Finset.mem_filter.mp hi).2
  let f : (Fin d → ℤ) → Fin n → RenGraphNetTube d := fun p i =>
    if hi : i ∈ inc p then code i (Classical.choose (hex p i hi)) else code i 0
  let S := Finset.univ.biUnion lists
  let E := P.biUnion (fun p => (inc p).image (fun i => (p,f p i)))
  have hf (p : Fin d → ℤ) (hp : p ∈ P) (i : Fin n) (hi : i ∈ inc p) :
      f p i ∈ lists i ∧ (f p i).hit δ ((2*C+5)*δ) (RenGraphNetTube.gridPoint o δ p) := by
    let a := Classical.choose (hex p i hi)
    have ha := Classical.choose_spec (hex p i hi)
    have he : f p i = code i a := by simp only [f,dif_pos hi,a]
    rw [he]
    refine ⟨Finset.mem_image.mpr ⟨a,ha.1,rfl⟩,?_⟩
    have hh := renBush_hilbert_line_error b a (l i) (rep p) ha.2
    have hhit := renBush_cell_hit hδ hδ1 hC o (fun j => b.repr a j) (w i)
      (fun j => b.repr (rep p) j) (k i) (hk i) (hs i) (hB p hp) _ hh
    rw [hAddr p hp] at hhit
    exact hhit
  have hmem (p : Fin d → ℤ) (hp : p ∈ P) (i : Fin n) (hi : i ∈ inc p) :
      f p i ∈ S := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(hf p hp i hi).1⟩
  refine ⟨S,E,lists,inc,f,rfl,?_,?_,?_,?_,?_,hf,?_,?_⟩
  · simpa using ren_total_family_bound (Finset.univ : Finset (Fin n)) lists m
      (fun i _ => Finset.card_image_le.trans (hA i).2.1)
  · intro i
    exact Finset.card_image_le.trans (hA i).2.1
  · intro t ht
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨RenGraphNetTube.ofLine_canonical _ _ _ _,
      RenGraphNetTube.ofLine_slope_bound hδ hδ1 _ _ _ (hk i) (hs i)⟩
  · intro i t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    exact renGraph_ofLine_axis_near b hδ a (l i) (hunit i) (k i) (hk i)
  · intro p hp
    exact hcount (rep p) (hRich p hp)
  · intro z hz
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hp,hmem p hp i hi,(hf p hp i hi).2⟩
  · intro p hp
    ext t
    constructor
    · intro ht
      have ht' := Finset.mem_filter.mp ht
      obtain ⟨p',hp',h⟩ := Finset.mem_biUnion.mp ht'.2
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      have hpEq : p'=p := congrArg Prod.fst he
      subst p'
      exact Finset.mem_image.mpr ⟨i,hi,congrArg Prod.snd he⟩
    · intro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨hmem p hp i hi,Finset.mem_biUnion.mpr
        ⟨p,hp,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩⟩

end
end Falconer
