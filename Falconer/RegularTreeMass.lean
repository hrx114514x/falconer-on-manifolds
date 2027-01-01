import Mathlib

/-! Uniform weighted leaf masses on one final-label class. Heights
run upward from the original leaves. The only branching count is
the number of occupied children, not their descendant count.
-/
open scoped BigOperators
namespace Falconer
noncomputable section

variable {X : Type*}

/-- A finite mesh-tree mass, using full original leaf weights. -/
def regularMeshTreeMass (child : ℕ → X → Finset X) (w : X → ℝ) :
    ℕ → X → ℝ
  | 0, x => w x
  | k+1, x => ∑ y ∈ child k x, regularMeshTreeMass child w k y

/-- The lower and upper branching products for an occupied subtree.
The leaf mass bin is included once (not once at every level). -/
theorem regularMeshTreeMass_bounds
    (child : ℕ → X → Finset X) (occ : ℕ → X → Prop)
    (b : ℕ → ℝ) (w : X → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ k, 1 ≤ b k)
    (hchild : ∀ k x, occ (k+1) x → ∀ y ∈ child k x, occ k y)
    (hcard : ∀ k x, occ (k+1) x →
      b k ≤ ((child k x).card : ℝ) ∧ ((child k x).card : ℝ) ≤ 2*b k)
    (hw : ∀ x, occ 0 x → a ≤ w x ∧ w x ≤ 2*a) :
    ∀ k x, occ k x →
      a * (∏ j ∈ Finset.range k, b j) ≤ regularMeshTreeMass child w k x ∧
      regularMeshTreeMass child w k x ≤
        2^(k+1) * a * (∏ j ∈ Finset.range k, b j) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa [regularMeshTreeMass] using hw x hx
  | succ k ih =>
    intro x hx
    let P := ∏ j ∈ Finset.range k, b j
    have hP : 0 ≤ P := Finset.prod_nonneg (fun j _ => (zero_le_one.trans (hb j)))
    obtain ⟨hnlo,hnhi⟩ := hcard k x hx
    have hsumlo : a*P * ((child k x).card : ℝ) ≤
        ∑ y ∈ child k x, regularMeshTreeMass child w k y := by
      calc
        _ = ∑ _y ∈ child k x, a*P := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun y hy => (ih y (hchild k x hx y hy)).1
    have hsumhi : (∑ y ∈ child k x, regularMeshTreeMass child w k y) ≤
        (2^(k+1)*a*P) * ((child k x).card : ℝ) := by
      calc
        _ ≤ ∑ _y ∈ child k x, 2^(k+1)*a*P :=
          Finset.sum_le_sum fun y hy => (ih y (hchild k x hx y hy)).2
        _ = _ := by simp [mul_comm]
    constructor
    · rw [regularMeshTreeMass, Finset.prod_range_succ]
      change a * (P*b k) ≤ _
      exact (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hnlo (mul_nonneg ha hP) : a*(P*b k) ≤ a*P*((child k x).card : ℝ)) |>.trans hsumlo
    · rw [regularMeshTreeMass, Finset.prod_range_succ]
      change _ ≤ 2^(k+1+1)*a*(P*b k)
      calc
        _ ≤ 2^(k+1)*a*P*((child k x).card : ℝ) := hsumhi
        _ ≤ 2^(k+1)*a*P*(2*b k) :=
          mul_le_mul_of_nonneg_left hnhi (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- Uniform positive subtree mass follows already from the lower
branching endpoints and the positive original leaf bin. -/
theorem regularMeshTreeMass_pos
    (child : ℕ → X → Finset X) (occ : ℕ → X → Prop)
    (b : ℕ → ℝ) (w : X → ℝ) {a : ℝ} (ha : 0 < a)
    (hb : ∀ k, 1 ≤ b k)
    (hchild : ∀ k x, occ (k+1) x → ∀ y ∈ child k x, occ k y)
    (hcard : ∀ k x, occ (k+1) x →
      b k ≤ ((child k x).card : ℝ) ∧ ((child k x).card : ℝ) ≤ 2*b k)
    (hw : ∀ x, occ 0 x → a ≤ w x ∧ w x ≤ 2*a)
    {k : ℕ} {x : X} (hx : occ k x) :
    0 < regularMeshTreeMass child w k x :=
  (mul_pos ha (Finset.prod_pos fun j _ => zero_lt_one.trans_le (hb j))).trans_le
    (regularMeshTreeMass_bounds child occ b w ha.le hb hchild hcard hw k x hx).1

/-- Prefix and suffix branching factors cancel in the normalized node
mass. The class denominator is its actual original weighted mass. -/
theorem regularMeshTreeMass_normalized
    (child : ℕ → X → Finset X) (occ : ℕ → X → Prop)
    (b : ℕ → ℝ) (w : X → ℝ) {a : ℝ} (ha : 0 < a)
    (hb : ∀ k, 1 ≤ b k)
    (hchild : ∀ k x, occ (k+1) x → ∀ y ∈ child k x, occ k y)
    (hcard : ∀ k x, occ (k+1) x →
      b k ≤ ((child k x).card : ℝ) ∧ ((child k x).card : ℝ) ≤ 2*b k)
    (hw : ∀ x, occ 0 x → a ≤ w x ∧ w x ≤ 2*a)
    (i k : ℕ) (x r : X) (hx : occ i x) (hr : occ (i+k) r) :
    let Q := ∏ j ∈ Finset.range k, b (i+j)
    (2^(i+k+1)*Q)⁻¹ ≤ regularMeshTreeMass child w i x /
       regularMeshTreeMass child w (i+k) r ∧
     regularMeshTreeMass child w i x / regularMeshTreeMass child w (i+k) r ≤
       2^(i+1)/Q := by
  dsimp only
  let P := ∏ j ∈ Finset.range i, b j
  let Q := ∏ j ∈ Finset.range k, b (i+j)
  have hP : 0 < P := Finset.prod_pos fun j _ => zero_lt_one.trans_le (hb j)
  have hQ : 0 < Q := Finset.prod_pos fun j _ => zero_lt_one.trans_le (hb (i+j))
  have hsplit : (∏ j ∈ Finset.range (i+k), b j) = P*Q := Finset.prod_range_add b i k
  have hR := regularMeshTreeMass_bounds child occ b w ha.le hb hchild hcard hw (i+k) r hr
  rw [hsplit] at hR
  have hX := regularMeshTreeMass_bounds child occ b w ha.le hb hchild hcard hw i x hx
  have hp := regularMeshTreeMass_pos child occ b w ha hb hchild hcard hw hr
  constructor
  · apply (le_div_iff₀ hp).mpr
    calc
      _ ≤ (2^(i+k+1)*Q)⁻¹ * (2^(i+k+1)*a*(P*Q)) :=
        mul_le_mul_of_nonneg_left hR.2 (by positivity)
      _ = a*P := by field_simp; ring
      _ ≤ _ := hX.1
  · apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ 2^(i+1)*a*P := hX.2
      _ = 2^(i+1)/Q * (a*(P*Q)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR.1 (by positivity)

/-- Actual descendant leaf sets induce the same mass recurrence if
each parent leaf set is the disjoint union of its children's sets. -/
theorem regularMeshTreeMass_eq_sum {L : Type*} [DecidableEq L]
    (child : ℕ → X → Finset X) (leaves : ℕ → X → Finset L)
    (w : L → ℝ)
    (hunion : ∀ k x, leaves (k+1) x = (child k x).biUnion (leaves k))
    (hdisj : ∀ k x y, y ∈ child k x → ∀ z ∈ child k x, y ≠ z →
      Disjoint (leaves k y) (leaves k z)) :
    ∀ k x, regularMeshTreeMass child (fun x => ∑ l ∈ leaves 0 x, w l) k x =
      ∑ l ∈ leaves k x, w l := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [regularMeshTreeMass,hunion]
    simp_rw [ih]
    symm
    apply Finset.sum_biUnion
    intro y hy z hz hyz
    exact hdisj k x y hy z hz hyz


/-- Exact leaf cardinality bounds (the leaf itself costs one, not the
factor two used for a mass bin). -/
theorem regularMeshTreeCount_bounds
    (child : ℕ → X → Finset X) (occ : ℕ → X → Prop) (b : ℕ → ℝ)
    (hb : ∀ k, 1 ≤ b k)
    (hchild : ∀ k x, occ (k+1) x → ∀ y ∈ child k x, occ k y)
    (hcard : ∀ k x, occ (k+1) x →
      b k ≤ ((child k x).card : ℝ) ∧ ((child k x).card : ℝ) ≤ 2*b k) :
    ∀ k x, occ k x →
      (∏ j ∈ Finset.range k, b j) ≤ regularMeshTreeMass child (fun _ => 1) k x ∧
      regularMeshTreeMass child (fun _ => 1) k x ≤
        2^k * (∏ j ∈ Finset.range k, b j) := by
  intro k
  induction k with
  | zero => intro x hx; simp [regularMeshTreeMass]
  | succ k ih =>
    intro x hx
    let P := ∏ j ∈ Finset.range k, b j
    have hP : 0 ≤ P := Finset.prod_nonneg (fun j _ => (zero_le_one.trans (hb j)))
    obtain ⟨hnlo,hnhi⟩ := hcard k x hx
    constructor
    · rw [regularMeshTreeMass,Finset.prod_range_succ]
      change P*b k ≤ _
      calc
        _ ≤ P*((child k x).card : ℝ) := mul_le_mul_of_nonneg_left hnlo hP
        _ = ∑ _y ∈ child k x, P := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun y hy => (ih y (hchild k x hx y hy)).1
    · rw [regularMeshTreeMass,Finset.prod_range_succ]
      change _ ≤ 2^(k+1)*(P*b k)
      calc
        _ ≤ ∑ _y ∈ child k x, 2^k*P :=
          Finset.sum_le_sum fun y hy => (ih y (hchild k x hx y hy)).2
        _ = 2^k*P*((child k x).card : ℝ) := by simp [mul_comm]
        _ ≤ 2^k*P*(2*b k) := mul_le_mul_of_nonneg_left hnhi (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- Changes to weights at unoccupied leaves do not affect an occupied
subtree whose children all remain occupied. -/
theorem regularMeshTreeMass_congr_occupied
    (child : ℕ → X → Finset X) (occ : ℕ → X → Prop)
    (w w' : X → ℝ)
    (hchild : ∀ k x, occ (k+1) x → ∀ y ∈ child k x, occ k y)
    (hbase : ∀ x, occ 0 x → w x = w' x) :
    ∀ k x, occ k x →
      regularMeshTreeMass child w k x = regularMeshTreeMass child w' k x := by
  intro k
  induction k with
  | zero => intro x hx; exact hbase x hx
  | succ k ih =>
    intro x hx
    rw [regularMeshTreeMass,regularMeshTreeMass]
    exact Finset.sum_congr rfl (fun y hy => ih y (hchild k x hx y hy))

/-- Apply the exact count result to actual finite descendant sets.
No measurable selection or reweighting of the leaves occurs. -/
theorem regularMeshTreeCount_actual_bounds {L : Type*} [DecidableEq L]
    (child : ℕ → X → Finset X) (leaves : ℕ → X → Finset L)
    (occ : ℕ → X → Prop) (b : ℕ → ℝ)
    (hb : ∀ k, 1 ≤ b k)
    (hchild : ∀ k x, occ (k+1) x → ∀ y ∈ child k x, occ k y)
    (hcard : ∀ k x, occ (k+1) x →
      b k ≤ ((child k x).card : ℝ) ∧ ((child k x).card : ℝ) ≤ 2*b k)
    (hunion : ∀ k x, leaves (k+1) x = (child k x).biUnion (leaves k))
    (hdisj : ∀ k x y, y ∈ child k x → ∀ z ∈ child k x, y ≠ z →
      Disjoint (leaves k y) (leaves k z))
    (hbase : ∀ x, occ 0 x → (leaves 0 x).card = 1) :
    ∀ k x, occ k x →
      (∏ j ∈ Finset.range k, b j) ≤ ((leaves k x).card : ℝ) ∧
      ((leaves k x).card : ℝ) ≤ 2^k * (∏ j ∈ Finset.range k, b j) := by
  intro k x hx
  have he := regularMeshTreeMass_eq_sum child leaves (fun _ => (1:ℝ)) hunion hdisj k x
  have hbase' : ∀ x, occ 0 x → (∑ _l ∈ leaves 0 x, (1:ℝ)) = 1 := by
    intro x hx; simp [hbase x hx]
  rw [regularMeshTreeMass_congr_occupied child occ _ (fun _ => 1) hchild hbase' k x hx] at he
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
  rw [← he]
  exact regularMeshTreeCount_bounds child occ b hb hchild hcard k x hx



/-- Original weighted descendant sums obey the normalized mesh bound
directly. In particular the root normalization is the original class
mass, not a model mass. -/
theorem regularMeshTreeMass_actual_normalized {L : Type*} [DecidableEq L]
    (child : ℕ → X → Finset X) (leaves : ℕ → X → Finset L)
    (occ : ℕ → X → Prop) (b : ℕ → ℝ) (w : L → ℝ)
    {a : ℝ} (ha : 0 < a) (hb : ∀ k, 1 ≤ b k)
    (hchild : ∀ k x, occ (k+1) x → ∀ y ∈ child k x, occ k y)
    (hcard : ∀ k x, occ (k+1) x →
      b k ≤ ((child k x).card : ℝ) ∧ ((child k x).card : ℝ) ≤ 2*b k)
    (hunion : ∀ k x, leaves (k+1) x = (child k x).biUnion (leaves k))
    (hdisj : ∀ k x y, y ∈ child k x → ∀ z ∈ child k x, y ≠ z →
      Disjoint (leaves k y) (leaves k z))
    (hbase : ∀ x, occ 0 x → ∃ l, leaves 0 x = {l} ∧ a ≤ w l ∧ w l ≤ 2*a)
    (i k : ℕ) (x r : X) (hx : occ i x) (hr : occ (i+k) r) :
    let Q := ∏ j ∈ Finset.range k, b (i+j)
    (2^(i+k+1)*Q)⁻¹ ≤ (∑ l ∈ leaves i x, w l) / (∑ l ∈ leaves (i+k) r, w l) ∧
      (∑ l ∈ leaves i x, w l) / (∑ l ∈ leaves (i+k) r, w l) ≤ 2^(i+1)/Q := by
  have hw : ∀ x, occ 0 x → a ≤ (∑ l ∈ leaves 0 x,w l) ∧
      (∑ l ∈ leaves 0 x,w l) ≤ 2*a := by
    intro x hx
    obtain ⟨l,hl,hlo,hhi⟩ := hbase x hx
    simpa [hl] using And.intro hlo hhi
  have h := regularMeshTreeMass_normalized child occ b
    (fun x => ∑ l ∈ leaves 0 x,w l) ha hb hchild hcard hw i k x r hx hr
  simpa only [regularMeshTreeMass_eq_sum child leaves w hunion hdisj] using h


end
end Falconer
