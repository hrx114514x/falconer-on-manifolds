import Falconer.RegularTreeLabels
import Falconer.RegularTreeMass

/-! Instantiate the normalized mass theorem on the actual bottom-up
final label, with actual mesh ancestor addresses and full leaf weights. -/
open scoped BigOperators
namespace Falconer
noncomputable section
set_option maxHeartbeats 1000000
variable {L K : Type*} [DecidableEq L] [DecidableEq K]

def regularFinalLeaves (s : Finset L) (node : ℕ → L → K)
    (massBin : L → ℕ) (J : ℕ) (ref : L) (k : ℕ) (x : K) : Finset L :=
  s.filter fun l => node k l = x ∧
    regularTreeLabel s (fun n => node (n+1)) node massBin J l =
      regularTreeLabel s (fun n => node (n+1)) node massBin J ref

def regularFinalChildren (s : Finset L) (node : ℕ → L → K)
    (massBin : L → ℕ) (J : ℕ) (ref : L) (k : ℕ) (x : K) : Finset K :=
  (regularFinalLeaves s node massBin J ref (k+1) x).image (node k)

theorem regularFinalChildren_nonempty (s : Finset L) (node : ℕ → L → K)
    (massBin : L → ℕ) (J : ℕ) (ref : L) (k : ℕ) (x y : K)
    (hy : y ∈ regularFinalChildren s node massBin J ref k x) :
    (regularFinalLeaves s node massBin J ref k y).Nonempty := by
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hs,_,hb⟩ := Finset.mem_filter.mp hl
  exact ⟨l, Finset.mem_filter.mpr ⟨hs,rfl,hb⟩⟩

theorem regularFinalLeaves_union (s : Finset L) (node : ℕ → L → K)
    (massBin : L → ℕ) (J : ℕ) (ref : L) (k : ℕ) (x : K)
    (hcoarse : ∀ l l', node k l = node k l' → node (k+1) l = node (k+1) l') :
    regularFinalLeaves s node massBin J ref (k+1) x =
      (regularFinalChildren s node massBin J ref k x).biUnion
      (regularFinalLeaves s node massBin J ref k) := by
  ext l
  constructor
  · intro hl
    obtain ⟨hs,hn,hb⟩ := Finset.mem_filter.mp hl
    apply Finset.mem_biUnion.mpr
    refine ⟨node k l, Finset.mem_image.mpr ⟨l,hl,rfl⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨hs,rfl,hb⟩
  · intro hl
    obtain ⟨y,hy,hly⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
    obtain ⟨hs,hln,hb⟩ := Finset.mem_filter.mp hly
    obtain ⟨_,hzn,_⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hs,(hcoarse l z (hln.trans hzy.symm)).trans hzn,hb⟩

theorem regularFinalLeaves_disjoint (s : Finset L) (node : ℕ → L → K)
    (massBin : L → ℕ) (J : ℕ) (ref : L) (k : ℕ) {x y : K} (h : x ≠ y) :
    Disjoint (regularFinalLeaves s node massBin J ref k x)
      (regularFinalLeaves s node massBin J ref k y) := by
  apply Finset.disjoint_left.mpr
  intro l hx hy
  exact h ((Finset.mem_filter.mp hx).2.1.symm.trans (Finset.mem_filter.mp hy).2.1)

/-- Every actual occupied final-label parent satisfies the one uniform
branching interval computed from the reference leaf's prior label. -/
theorem regularFinalChildren_card_bin (s : Finset L) (node : ℕ → L → K)
    (massBin : L → ℕ) (J : ℕ) (ref : L) (k : ℕ) (x : K)
    (hk : k+1 ≤ J)
    (hcoarse : ∀ l l', node (k+1) l = node (k+1) l' →
      ∀ i, k ≤ i → i < J → node (i+1) l = node (i+1) l')
    (hx : (regularFinalLeaves s node massBin J ref (k+1) x).Nonempty) :
    let b := Nat.log 2 (regularLabelChildren s (node (k+1)) (node k)
      (regularTreeLabel s (fun n => node (n+1)) node massBin k) ref).card
    2^b ≤ (regularFinalChildren s node massBin J ref k x).card ∧
      (regularFinalChildren s node massBin J ref k x).card < 2^(b+1) := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨hs,hn,hb⟩ := Finset.mem_filter.mp hl
  have he : regularFinalChildren s node massBin J ref k x =
      regularLabelChildren s (node (k+1)) (node k)
        (regularTreeLabel s (fun n => node (n+1)) node massBin J) l := by
    unfold regularFinalChildren regularLabelChildren
    congr 1
    ext z
    simp only [regularFinalLeaves,regularLabelGroup,Finset.mem_filter]
    rw [hn,hb]
  rw [he]
  exact regularTreeLabel_final_branching_bin s (fun n => node (n+1)) node massBin hk hcoarse hs hb.symm

/-- Occupied cell leaf-node sets are singletons if the finest node
address identifies the original leaf. -/
theorem regularFinalLeaves_singleton (s : Finset L) (node : ℕ → L → K)
    (massBin : L → ℕ) (J : ℕ) (ref : L) (x : K)
    (hinj : Function.Injective (node 0))
    (hx : (regularFinalLeaves s node massBin J ref 0 x).Nonempty) :
    ∃ l ∈ s, regularFinalLeaves s node massBin J ref 0 x = {l} ∧
      massBin l = massBin ref := by
  obtain ⟨l,hl⟩ := hx
  obtain ⟨hs,hn,hb⟩ := Finset.mem_filter.mp hl
  refine ⟨l,hs,?_,regularTreeLabel_massBin_eq s (fun n => node (n+1)) node massBin hb⟩
  ext l'
  constructor
  · intro hl'
    exact Finset.mem_singleton.mpr (hinj ((Finset.mem_filter.mp hl').2.1.trans hn.symm))
  · intro hl'
    rwa [Finset.mem_singleton.mp hl']


/-- The concrete regular class has actual normalized mass controlled
by its upstream branching product. No post hoc pruning of leaves or
normalization by a model mass is used. -/
theorem regularFinalLabel_normalized_mass
    (s : Finset L) (node : ℕ → L → K) (w : L → ℝ) (M J : ℕ) (ref : L)
    (hinj : Function.Injective (node 0))
    (hcoarse : ∀ k l l', node k l = node k l' → node (k+1) l = node (k+1) l')
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ w l ∧ w l ≤ 1)
    (i k : ℕ) (x r : K) (hrJ : i+k ≤ J)
    (hx : (regularFinalLeaves s node (fun l => regularMassBin M (w l)) J ref i x).Nonempty)
    (hr : (regularFinalLeaves s node (fun l => regularMassBin M (w l)) J ref (i+k) r).Nonempty) :
    let mb := fun l => regularMassBin M (w l)
    let b := fun j => (2:ℝ)^(Nat.log 2 (regularLabelChildren s (node (j+1)) (node j)
      (regularTreeLabel s (fun n => node (n+1)) node mb j) ref).card)
    let Q := ∏ j ∈ Finset.range k, b (i+j)
    (2^(i+k+1)*Q)⁻¹ ≤
      (∑ l ∈ regularFinalLeaves s node mb J ref i x,w l) /
        (∑ l ∈ regularFinalLeaves s node mb J ref (i+k) r,w l) ∧
      (∑ l ∈ regularFinalLeaves s node mb J ref i x,w l) /
        (∑ l ∈ regularFinalLeaves s node mb J ref (i+k) r,w l) ≤ 2^(i+1)/Q := by
  dsimp only
  let mb := fun l => regularMassBin M (w l)
  let leaves := regularFinalLeaves s node mb J ref
  let child := regularFinalChildren s node mb J ref
  let occ := fun j y => j ≤ J ∧ (leaves j y).Nonempty
  let b := fun j => (2:ℝ)^(Nat.log 2 (regularLabelChildren s (node (j+1)) (node j)
    (regularTreeLabel s (fun n => node (n+1)) node mb j) ref).card)
  let a := (2:ℝ)^(mb ref)/(2:ℝ)^M
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : ∀ j, 1 ≤ b j := fun _ => one_le_pow₀ (by norm_num)
  have hch : ∀ j y, occ (j+1) y → ∀ z ∈ child j y, occ j z := by
    intro j y hy z hz
    exact ⟨by omega,regularFinalChildren_nonempty s node mb J ref j y z hz⟩
  have hcoarse' : ∀ n m l l', n ≤ m → node n l = node n l' → node m l = node m l' := by
    intro n m l l' hn he
    induction m with
    | zero =>
      have h : n = 0 := Nat.eq_zero_of_le_zero hn
      simpa [h] using he
    | succ m ih =>
      by_cases h : n=m+1
      · simpa [h] using he
      · exact hcoarse m _ _ (ih (by omega))
  have hcard : ∀ j y, occ (j+1) y → b j ≤ ((child j y).card:ℝ) ∧
      ((child j y).card:ℝ) ≤ 2*b j := by
    intro j y hy
    have h := regularFinalChildren_card_bin s node mb J ref j y hy.1
      (fun l l' he n hn _ => hcoarse' (j+1) (n+1) l l' (by omega) he) hy.2
    constructor
    · dsimp [b,child]
      exact_mod_cast h.1
    · have h' := Nat.le_of_lt h.2
      rw [pow_succ] at h'
      dsimp [b,child]
      exact_mod_cast (by simpa [Nat.mul_comm] using h')
  have hunion : ∀ j y, leaves (j+1) y = (child j y).biUnion (leaves j) :=
    fun j y => regularFinalLeaves_union s node mb J ref j y (hcoarse j)
  have hdisj : ∀ j y z, z ∈ child j y → ∀ z' ∈ child j y, z ≠ z' →
      Disjoint (leaves j z) (leaves j z') :=
    fun j _ _ _ _ _ h => regularFinalLeaves_disjoint s node mb J ref j h
  have hbase : ∀ y, occ 0 y → ∃ l, leaves 0 y = {l} ∧ a ≤ w l ∧ w l ≤ 2*a := by
    intro y hy
    obtain ⟨l,hl,he,hmb⟩ := regularFinalLeaves_singleton s node mb J ref y hinj hy.2
    obtain ⟨_,hlo,hhi⟩ := regularMassBin_bounds M (hw l hl).1 (hw l hl).2
    change mb l = mb ref at hmb
    change (2:ℝ)^(mb l) ≤ (2:ℝ)^M*w l at hlo
    change (2:ℝ)^(mb l+1) > (2:ℝ)^M*w l at hhi
    rw [hmb] at hlo hhi
    refine ⟨l,he,?_,?_⟩
    · exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^M)).mpr (by simpa [mul_comm] using hlo)
    · dsimp [a]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^M)).mpr
      rw [pow_succ] at hhi
      linarith
  exact regularMeshTreeMass_actual_normalized child leaves occ b w ha hb hch hcard hunion hdisj hbase i k x r
    ⟨by omega,hx⟩ ⟨hrJ,hr⟩


end
end Falconer
