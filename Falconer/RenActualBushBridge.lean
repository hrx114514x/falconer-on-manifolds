import Falconer.RenActualBushGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Bridge true Hilbert-space line incidences to the actual occupied
coordinate cells of the rounded graph-form tube family. The cell's
representative can be any true witness in the original half-open cell. -/
namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace

variable {d : ℕ}

/-- Exact half-open address in an arbitrary translated δ-grid. -/
def renBushAddress (o : Fin d → ℝ) (δ : ℝ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun j => ⌊(x j-o j)/δ⌋

theorem renBushAddress_coordinate {δ : ℝ} (hδ : 0 < δ)
    (o x : Fin d → ℝ) (j : Fin d) :
    RenGraphNetTube.gridPoint o δ (renBushAddress o δ x) j ≤ x j ∧
    x j < RenGraphNetTube.gridPoint o δ (renBushAddress o δ x) j+δ := by
  have h1 := Int.floor_le ((x j-o j)/δ)
  have h2 := Int.lt_floor_add_one ((x j-o j)/δ)
  have h3 := (le_div_iff₀ hδ).mp h1
  have h4 := (div_lt_iff₀ hδ).mp h2
  dsimp [renBushAddress,RenGraphNetTube.gridPoint]
  rw [add_mul,one_mul] at h4
  constructor <;> linarith

theorem renBushAddress_near {δ : ℝ} (hδ : 0 < δ)
    (o x : Fin d → ℝ) :
    ‖RenGraphNetTube.gridPoint o δ (renBushAddress o δ x)-x‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro j
  change ‖RenGraphNetTube.gridPoint o δ (renBushAddress o δ x) j-x j‖ ≤ δ
  rw [Real.norm_eq_abs,abs_le]
  have h := renBushAddress_coordinate hδ o x j
  constructor <;> linarith

/-- The coordinate gap of two representatives in the same occupied
cell is at most the fine mesh width. -/
theorem renBushAddress_same_cell {δ : ℝ} (hδ : 0 < δ)
    (o x y : Fin d → ℝ) (h : renBushAddress o δ x = renBushAddress o δ y) :
    ‖x-y‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro j
  have hx := renBushAddress_coordinate hδ o x j
  have hy := renBushAddress_coordinate hδ o y j
  rw [← h] at hy
  change |x j-y j| ≤ δ
  rw [abs_le]
  constructor <;> linarith

/-- Enlarge a graph-rounded tube for arbitrary bounded point
coordinates rather than assuming the unit box. -/
theorem renBush_rounded_hit_bound {δ e B : ℝ} (hδ : 0 < δ)
    (he : 0 ≤ e) (hB : 0 ≤ B)
    (a w x : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hdom : ∀ j, |renGraphSlope w k j| ≤ 1)
    (hx : |x k| ≤ B) (t : ℝ)
    (hclose : ∀ j, |x j-(a j+t*w j)| ≤ e) :
    (RenGraphNetTube.ofLine δ a w k).hit δ (2*e+δ*(B+1)) x := by
  intro j
  rw [RenGraphNetTube.ofLine_sl,RenGraphNetTube.ofLine_it]
  change |x j-(renRoundedSlope δ w k j*x k+renRoundedIntercept δ a w k j)| ≤ _
  have hEq : x j-(renRoundedSlope δ w k j*x k+renRoundedIntercept δ a w k j) =
      (x j-(renGraphSlope w k j*x k+renGraphIntercept a w k j)) -
      ((renRoundedSlope δ w k j-renGraphSlope w k j)*x k+
        (renRoundedIntercept δ a w k j-renGraphIntercept a w k j)) := by ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  have hm : |(renRoundedSlope δ w k j-renGraphSlope w k j)*x k| ≤ δ*B := by
    rw [abs_mul]
    exact mul_le_mul (ren_rounded_slope_error hδ w k hk j) hx (abs_nonneg _) hδ.le
  have hi := ren_rounded_intercept_error hδ a w k hk j
  have hplus := (abs_add_le _ _).trans (add_le_add hm hi)
  linarith [ren_graph_strip a w x k hk hdom he t hclose j]

/-- Every original coordinate witness on a true line tube contributes
its occupied cell to the enlarged rounded graph tube. Width increases
by a fixed multiple of δ, independent of the line and point. -/
theorem renBush_cell_hit {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C)
    (o a w x : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hdom : ∀ j, |renGraphSlope w k j| ≤ 1)
    (hx : ∀ j, |x j| ≤ 1) (t : ℝ)
    (hclose : ∀ j, |x j-(a j+t*w j)| ≤ C*δ) :
    (RenGraphNetTube.ofLine δ a w k).hit δ ((2*C+5)*δ)
      (RenGraphNetTube.gridPoint o δ (renBushAddress o δ x)) := by
  let y := RenGraphNetTube.gridPoint o δ (renBushAddress o δ x)
  have hnear (j : Fin d) : |y j-x j| ≤ δ := by
    have hh := (norm_le_pi_norm (y-x) j).trans (renBushAddress_near hδ o x)
    simpa [Real.norm_eq_abs] using hh
  have hy (j : Fin d) : |y j| ≤ 2 := by
    have hh := abs_add_le (y j-x j) (x j)
    rw [sub_add_cancel] at hh
    linarith [hnear j,hx j]
  have hclose' (j : Fin d) : |y j-(a j+t*w j)| ≤ C*δ+δ := by
    have hh := abs_add_le (y j-x j) (x j-(a j+t*w j))
    convert hh.trans (add_le_add (hnear j) (hclose j)) using 1 <;> ring
  have hh := renBush_rounded_hit_bound hδ (show 0 ≤ C*δ+δ by positivity)
    (by norm_num : 0 ≤ (2:ℝ)) a w y k hk hdom (hy k) t hclose'
  intro j
  exact (hh j).trans_eq (by ring)

/-- Same-cell deduplication for truly sup-norm separated witnesses
introduces no mass multiplicity, and every retained cell has an
original witness by construction. -/
theorem renBushAddress_injective_on_separated (P : Finset (Fin d → ℝ))
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ < ‖x-y‖) :
    Set.InjOn (renBushAddress o δ) (↑P : Set (Fin d → ℝ)) := by
  intro x hx y hy hEq
  by_contra hn
  exact (not_lt_of_ge (renBushAddress_same_cell hδ o x y hEq)) (hsep x hx y hy hn)

/-- In a Hilbert orthonormal frame, the true perpendicular residual
bound immediately gives every coordinate of the original line error. -/
theorem renBush_hilbert_line_error
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) (a w x : E) {e : ℝ}
    (h : ‖(x-a)-⟪x-a,w⟫_ℝ • w‖ ≤ e) :
    ∀ j, |b.repr x j-(b.repr a j+⟪x-a,w⟫_ℝ*b.repr w j)| ≤ e := by
  intro j
  let z := (x-a)-⟪x-a,w⟫_ℝ • w
  have hnorm := abs_real_inner_le_norm (b j) z
  rw [b.norm_eq_one,one_mul,← b.repr_apply_apply] at hnorm
  have heq : b.repr z j = b.repr x j-(b.repr a j+⟪x-a,w⟫_ℝ*b.repr w j) := by
    simp [z,map_sub,map_smul]
    ring
  rw [heq] at hnorm
  exact hnorm.trans h

/-- A true original Hilbert tube incidence on the bounded working
coordinate cube gives a tag of the canonical rounded graph family
that contains the representative's occupied-cell corner. -/
theorem renBush_hilbert_cell_hit
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : Fin d → ℝ) (a w x : E)
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C)
    (hw : w ≠ 0) (hx : ∀ j, |b.repr x j| ≤ 1)
    (h : ‖(x-a)-⟪x-a,w⟫_ℝ • w‖ ≤ C*δ) :
    ∃ k : Fin d, b.repr w k ≠ 0 ∧
      let T := RenGraphNetTube.ofLine δ (fun j => b.repr a j) (fun j => b.repr w j) k
      T.canonical ∧ (∀ j, |T.sl δ j| ≤ 2) ∧
      T.hit δ ((2*C+5)*δ) (RenGraphNetTube.gridPoint o δ
        (renBushAddress o δ (fun j => b.repr x j))) := by
  have hw' : (fun j => b.repr w j) ≠ (0:Fin d → ℝ) := by
    intro h
    have he : b.repr w = 0 := by
      ext j
      exact congrFun h j
    exact hw (b.repr.injective (by simpa using he))
  obtain ⟨k,hk,_,_,hdom⟩ := ren_dominant_chart (fun j => b.repr w j) hw'
  refine ⟨k,hk,RenGraphNetTube.ofLine_canonical _ _ _ _,?_,?_⟩
  · exact RenGraphNetTube.ofLine_slope_bound hδ hδ1 _ _ k hk hdom
  · exact renBush_cell_hit hδ hδ1 hC o _ _ _ k hk hdom hx _ (renBush_hilbert_line_error b a w x h)

end
end Falconer
