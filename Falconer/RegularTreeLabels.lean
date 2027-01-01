import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! Finite bottom-up regularization labels. Each step counts occupied
children of an old label inside the parent, not the number of leaves.
Appending a label never splits an old-label group inside that parent.
The compatibility of higher levels then preserves the exact earlier
child groups. -/
namespace Falconer
open scoped BigOperators
noncomputable section
variable {L K : Type*} [DecidableEq L] [DecidableEq K]

def regularLabelGroup (s : Finset L) (P : L → K)
    (old : L → List ℕ) (x : L) : Finset L :=
  s.filter fun y => P y = P x ∧ old y = old x

def regularLabelChildren (s : Finset L) (P D : L → K)
    (old : L → List ℕ) (x : L) : Finset K :=
  (regularLabelGroup s P old x).image D

def regularLabelStep (s : Finset L) (P D : L → K)
    (old : L → List ℕ) (x : L) : List ℕ :=
  Nat.log 2 (regularLabelChildren s P D old x).card :: old x

theorem regularLabelGroup_mem_self (s : Finset L) (P : L → K)
    (old : L → List ℕ) {x : L} (hx : x ∈ s) :
    x ∈ regularLabelGroup s P old x := by simp [regularLabelGroup,hx]

theorem regularLabelChildren_card_pos (s : Finset L) (P D : L → K)
    (old : L → List ℕ) {x : L} (hx : x ∈ s) :
    0 < (regularLabelChildren s P D old x).card := by
  apply Finset.card_pos.mpr
  exact ⟨D x, Finset.mem_image.mpr ⟨x, regularLabelGroup_mem_self s P old hx, rfl⟩⟩

theorem regularLabelGroup_eq_of_same (s : Finset L) (P : L → K)
    (old : L → List ℕ) {x y : L} (hp : P x = P y) (ho : old x = old y) :
    regularLabelGroup s P old x = regularLabelGroup s P old y := by
  simp [regularLabelGroup,hp,ho]

theorem regularLabelStep_eq_of_same (s : Finset L) (P D : L → K)
    (old : L → List ℕ) {x y : L} (hp : P x = P y) (ho : old x = old y) :
    regularLabelStep s P D old x = regularLabelStep s P D old y := by
  simp [regularLabelStep,regularLabelChildren,regularLabelGroup_eq_of_same s P old hp ho,ho]

theorem regularLabelStep_old_eq (s : Finset L) (P D : L → K)
    (old : L → List ℕ) {x y : L}
    (h : regularLabelStep s P D old x = regularLabelStep s P D old y) :
    old x = old y := by
  exact congrArg List.tail h

theorem regularLabelStep_group_iff (s : Finset L) (P D : L → K)
    (old : L → List ℕ) {x y : L} (hp : P x = P y) :
    regularLabelStep s P D old x = regularLabelStep s P D old y ↔ old x = old y :=
  ⟨regularLabelStep_old_eq s P D old,regularLabelStep_eq_of_same s P D old hp⟩

theorem regularLabelStep_different_bin (s : Finset L) (P D : L → K)
    (old : L → List ℕ) {x y : L}
    (h : Nat.log 2 (regularLabelChildren s P D old x).card ≠
      Nat.log 2 (regularLabelChildren s P D old y).card) :
    regularLabelStep s P D old x ≠ regularLabelStep s P D old y := by
  intro he
  apply h
  exact congrArg (List.headD · 0) he

theorem regularLabelStep_branching_bin (s : Finset L) (P D : L → K)
    (old : L → List ℕ) {x : L} (hx : x ∈ s) :
    2^(regularLabelStep s P D old x).headD 0 ≤
      (regularLabelChildren s P D old x).card ∧
    (regularLabelChildren s P D old x).card <
      2^((regularLabelStep s P D old x).headD 0+1) := by
  constructor
  · exact Nat.pow_log_le_self 2 (regularLabelChildren_card_pos s P D old hx).ne'
  · exact Nat.lt_pow_succ_log_self (by decide) _

/-- The index increases towards the root. The initial mass-bin label
is retained verbatim as the last entry of the final label. -/
def regularTreeLabel (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) : ℕ → L → List ℕ
  | 0 => fun x => [massBin x]
  | n+1 => regularLabelStep s (P n) (D n) (regularTreeLabel s P D massBin n)

theorem regularTreeLabel_eq_prior (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {x y : L} {n m : ℕ} (hnm : n ≤ m)
    (h : regularTreeLabel s P D massBin m x = regularTreeLabel s P D massBin m y) :
    regularTreeLabel s P D massBin n x = regularTreeLabel s P D massBin n y := by
  induction m with
  | zero => simpa [Nat.eq_zero_of_le_zero hnm] using h
  | succ m ih =>
    by_cases he : n = m+1
    · subst n; exact h
    · exact ih (by omega) (regularLabelStep_old_eq s (P m) (D m) _ h)

theorem regularTreeLabel_massBin_eq (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {x y : L} {m : ℕ}
    (h : regularTreeLabel s P D massBin m x = regularTreeLabel s P D massBin m y) :
    massBin x = massBin y := by
  have he := regularTreeLabel_eq_prior s P D massBin (Nat.zero_le m) h
  simpa [regularTreeLabel] using he

theorem regularTreeLabel_eq_later (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {x y : L} {n m : ℕ} (hnm : n ≤ m)
    (h : regularTreeLabel s P D massBin n x = regularTreeLabel s P D massBin n y)
    (hp : ∀ i, n ≤ i → i < m → P i x = P i y) :
    regularTreeLabel s P D massBin m x = regularTreeLabel s P D massBin m y := by
  induction m with
  | zero => simpa [Nat.eq_zero_of_le_zero hnm] using h
  | succ m ih =>
    by_cases he : n = m+1
    · subst n; exact h
    · have hn : n ≤ m := by omega
      exact regularLabelStep_eq_of_same s (P m) (D m) _
        (hp m hn (Nat.lt_succ_self _)) (ih hn fun i hi hlt => hp i hi (by omega))

/-- The full old-label child group is retained, or none of it, by a
later final label. This is the precise no-splitting invariant. -/
theorem regularTreeLabel_group_saturated (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {n m : ℕ} (hnm : n ≤ m) {x y : L}
    (h : regularTreeLabel s P D massBin n x = regularTreeLabel s P D massBin n y)
    (hp : ∀ i, n ≤ i → i < m → P i x = P i y) (final : List ℕ) :
    regularTreeLabel s P D massBin m x = final ↔ regularTreeLabel s P D massBin m y = final := by
  rw [regularTreeLabel_eq_later s P D massBin hnm h hp]

/-- For a retained parent, its earlier old-label group is exactly the
final-label group inside that parent. Hence its occupied children and
the original branching bin are unchanged. -/
theorem regularTreeLabel_preserves_group (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {n m : ℕ} (hnm : n ≤ m)
    (hcoarse : ∀ x y : L, P n x = P n y →
      ∀ i, n ≤ i → i < m → P i x = P i y) (x : L) :
    regularLabelGroup s (P n) (regularTreeLabel s P D massBin m) x =
      regularLabelGroup s (P n) (regularTreeLabel s P D massBin n) x := by
  ext y
  simp only [regularLabelGroup,Finset.mem_filter]
  constructor
  · rintro ⟨hy,hp,h⟩
    exact ⟨hy,hp,regularTreeLabel_eq_prior s P D massBin hnm h⟩
  · rintro ⟨hy,hp,h⟩
    exact ⟨hy,hp,regularTreeLabel_eq_later s P D massBin hnm h (hcoarse y x hp)⟩

theorem regularTreeLabel_preserves_children (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {n m : ℕ} (hnm : n ≤ m)
    (hcoarse : ∀ x y : L, P n x = P n y →
      ∀ i, n ≤ i → i < m → P i x = P i y) (x : L) :
    regularLabelChildren s (P n) (D n) (regularTreeLabel s P D massBin m) x =
      regularLabelChildren s (P n) (D n) (regularTreeLabel s P D massBin n) x := by
  unfold regularLabelChildren
  rw [regularTreeLabel_preserves_group s P D massBin hnm hcoarse]

/-- Same final label forces the same earlier branching-bin index,
including in different parents. -/
theorem regularTreeLabel_branchingBin_eq (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {n m : ℕ} (hnm : n+1 ≤ m) {x y : L}
    (h : regularTreeLabel s P D massBin m x = regularTreeLabel s P D massBin m y) :
    Nat.log 2 (regularLabelChildren s (P n) (D n) (regularTreeLabel s P D massBin n) x).card =
      Nat.log 2 (regularLabelChildren s (P n) (D n) (regularTreeLabel s P D massBin n) y).card := by
  have h' := regularTreeLabel_eq_prior s P D massBin hnm h
  exact congrArg (List.headD · 0) h'


/-- The actual final branching counts lie in the same dyadic bin
as the old count, not merely in an approximation after pruning. -/
theorem regularTreeLabel_final_branching_bin (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) {n m : ℕ} (hnm : n+1 ≤ m)
    (hcoarse : ∀ x y : L, P n x = P n y →
      ∀ i, n ≤ i → i < m → P i x = P i y) {x y : L}
    (hy : y ∈ s)
    (h : regularTreeLabel s P D massBin m x = regularTreeLabel s P D massBin m y) :
    let b := Nat.log 2 (regularLabelChildren s (P n) (D n)
      (regularTreeLabel s P D massBin n) x).card
    let c := (regularLabelChildren s (P n) (D n)
      (regularTreeLabel s P D massBin m) y).card
    2^b ≤ c ∧ c < 2^(b+1) := by
  dsimp only
  rw [regularTreeLabel_preserves_children s P D massBin (by omega : n ≤ m) hcoarse,
    regularTreeLabel_branchingBin_eq s P D massBin hnm h]
  exact regularLabelStep_branching_bin s (P n) (D n) _ hy

/-- Each refinement appends only one integer bin, so a bounded bin
range gives a controlled number of labels independently of leaf count. -/
theorem regularLabelStep_card_le (s : Finset L) (P D : L → K)
    (old : L → List ℕ) (B : ℕ)
    (hB : ∀ x ∈ s, Nat.log 2 (regularLabelChildren s P D old x).card ≤ B) :
    (s.image (regularLabelStep s P D old)).card ≤ (B+1)*(s.image old).card := by
  classical
  let f : ℕ × List ℕ → List ℕ := fun p => p.1 :: p.2
  have hsub : s.image (regularLabelStep s P D old) ⊆
      ((Finset.range (B+1)).product (s.image old)).image f := by
    rintro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr
      ⟨(Nat.log 2 (regularLabelChildren s P D old x).card,old x),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := hB x hx; omega),
          Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans_eq (by simp))

theorem regularTreeLabel_count_le (s : Finset L) (P D : ℕ → L → K)
    (massBin : L → ℕ) (M B : ℕ)
    (hM : ∀ x ∈ s, massBin x ≤ M)
    (hB : ∀ n x, x ∈ s → Nat.log 2
      (regularLabelChildren s (P n) (D n) (regularTreeLabel s P D massBin n) x).card ≤ B)
    (n : ℕ) :
    (s.image (regularTreeLabel s P D massBin n)).card ≤ (M+1)*(B+1)^n := by
  classical
  induction n with
  | zero =>
    have hsub : s.image (regularTreeLabel s P D massBin 0) ⊆
        (Finset.range (M+1)).image (fun t => [t]) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_image.mpr ⟨massBin x,Finset.mem_range.mpr (by have := hM x hx; omega),rfl⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans_eq (by simp))
  | succ n ih =>
    calc
      _ ≤ (B+1)*(s.image (regularTreeLabel s P D massBin n)).card :=
        regularLabelStep_card_le s (P n) (D n) _ B (hB n)
      _ ≤ (B+1)*((M+1)*(B+1)^n) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring



/-- Original leaf weight is binned once at the bottom. Scaling by
the discard threshold avoids negative logarithm labels. -/
def regularMassBin (M : ℕ) (w : ℝ) : ℕ :=
  Nat.log 2 ⌊(2:ℝ)^M*w⌋₊

theorem regularMassBin_bounds (M : ℕ) {w : ℝ}
    (hw : ((2:ℝ)^M)⁻¹ ≤ w) (hw' : w ≤ 1) :
    regularMassBin M w ≤ M ∧
      (2:ℝ)^(regularMassBin M w) ≤ (2:ℝ)^M*w ∧
      (2:ℝ)^M*w < (2:ℝ)^(regularMassBin M w+1) := by
  let v := (2:ℝ)^M*w
  have hp : 0 < (2:ℝ)^M := by positivity
  have hmin : 1 ≤ v := by
    change 1 ≤ (2:ℝ)^M*w
    have h := mul_le_mul_of_nonneg_left hw hp.le
    rw [mul_inv_cancel₀ hp.ne'] at h
    exact h
  have hn : 0 < ⌊v⌋₊ := by
    have h : (1:ℕ) ≤ ⌊v⌋₊ := Nat.le_floor (by simp; exact hmin)
    omega
  have hfloor : (⌊v⌋₊:ℝ) ≤ v := Nat.floor_le (by linarith)
  have hv : v ≤ (2:ℝ)^M := by
    dsimp [v]; exact mul_le_of_le_one_right hp.le hw'
  have hn' : ⌊v⌋₊ ≤ (2:ℕ)^M := by exact_mod_cast hfloor.trans hv
  have hlo : (2:ℝ)^(Nat.log 2 ⌊v⌋₊) ≤ v := by
    exact (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne' :
      (2:ℝ)^(Nat.log 2 ⌊v⌋₊) ≤ (⌊v⌋₊:ℝ)).trans hfloor
  have hhi : v < (2:ℝ)^(Nat.log 2 ⌊v⌋₊+1) := by
    have h : ⌊v⌋₊+1 ≤ (2:ℕ)^(Nat.log 2 ⌊v⌋₊+1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    exact (Nat.lt_floor_add_one v).trans_le (by exact_mod_cast h)
  refine ⟨?_,hlo,hhi⟩
  exact (Nat.log_mono_right hn').trans_eq (Nat.log_pow (by decide : 1 < 2) M)



/-- The initial weight class really is a factor-two class in the
original weights (rather than a class of rounded atomic masses). -/
theorem regularMassBin_same_weight_comparable (M : ℕ) {u w : ℝ}
    (hu : ((2:ℝ)^M)⁻¹ ≤ u) (hu' : u ≤ 1)
    (hw : ((2:ℝ)^M)⁻¹ ≤ w) (hw' : w ≤ 1)
    (h : regularMassBin M u = regularMassBin M w) :
    u < 2*w ∧ w < 2*u := by
  obtain ⟨_,hl₁,hh₁⟩ := regularMassBin_bounds M hu hu'
  obtain ⟨_,hl₂,hh₂⟩ := regularMassBin_bounds M hw hw'
  rw [h,pow_succ] at hh₁
  rw [← h,pow_succ] at hh₂
  have hp : 0 < (2:ℝ)^M := by positivity
  constructor
  · apply (mul_lt_mul_left hp).mp
    linarith
  · apply (mul_lt_mul_left hp).mp
    linarith

theorem regularMass_discard_bound (s : Finset L) (w : L → ℝ) (M : ℕ) :
    ∑ x ∈ s.filter (fun x => w x < ((2:ℝ)^M)⁻¹), w x ≤
      (s.card : ℝ)*((2:ℝ)^M)⁻¹ := by
  classical
  calc
    _ ≤ ∑ _x ∈ s.filter (fun x => w x < ((2:ℝ)^M)⁻¹), ((2:ℝ)^M)⁻¹ :=
      Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
        (by positivity)


end
end Falconer
