import Falconer.ActualRetainedGrid
import Falconer.GraphBound

/-! The near branch uses only bounded cubical lattice adjacency
at depth h, with no angular test or extra cap count. -/
open scoped BigOperators
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {d : ℕ}

/-- Physical near neighbors on the actual lattice are contained in
a fixed integer coordinate box, independently of the grid spacing. -/
theorem near_grid_card (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h)
    (s : Finset (Fin d → ℤ)) (z₀ : Fin d → ℤ) (k : ℕ) :
    (s.filter (fun z => dist (retainedGridCenter b o h z)
      (retainedGridCenter b o h z₀) ≤ (k:ℝ)*h)).card ≤ (2*k+1)^d := by
  classical
  apply card_grid_box_le _ (fun i => z₀ i-(k:ℤ))
  intro z hz i
  have H := retainedGridCenter_coordinate_le b o hh z z₀ i
  have hdist := (Finset.mem_filter.mp hz).2
  have hle : ((|z i-z₀ i|:ℤ):ℝ) ≤ k := by
    refine H.trans ?_
    calc
      _ ≤ h⁻¹*((k:ℝ)*h) := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hh.le)
      _ = k := by field_simp <;> ring
  have hk : |z i-z₀ i| ≤ (k:ℤ) := by exact_mod_cast hle
  have H' := abs_le.mp hk
  push_cast
  omega

/-- Both internal pairs are near precisely when each endpoint's
near test holds. Each row and column thus has bounded degree
(2k+1)^(2d), with no dependence on the number of occupied cells. -/
theorem near_pair_grid_degree (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) {h : ℝ} (hh : 0 < h)
    (s₁ s₂ : Finset (Fin d → ℤ)) (row : (Fin d → ℤ) × (Fin d → ℤ)) (k : ℕ) :
    ((s₁ ×ˢ s₂).filter (fun z =>
      dist (retainedGridCenter b o₁ h z.1) (retainedGridCenter b o₁ h row.1) ≤ (k:ℝ)*h ∧
      dist (retainedGridCenter b o₂ h z.2) (retainedGridCenter b o₂ h row.2) ≤ (k:ℝ)*h)).card ≤
      (2*k+1)^(2*d) := by
  classical
  let t₁ := s₁.filter (fun z => dist (retainedGridCenter b o₁ h z)
    (retainedGridCenter b o₁ h row.1) ≤ (k:ℝ)*h)
  let t₂ := s₂.filter (fun z => dist (retainedGridCenter b o₂ h z)
    (retainedGridCenter b o₂ h row.2) ≤ (k:ℝ)*h)
  have he : (s₁ ×ˢ s₂).filter (fun z =>
      dist (retainedGridCenter b o₁ h z.1) (retainedGridCenter b o₁ h row.1) ≤ (k:ℝ)*h ∧
      dist (retainedGridCenter b o₂ h z.2) (retainedGridCenter b o₂ h row.2) ≤ (k:ℝ)*h) = t₁ ×ˢ t₂ := by
    ext z
    simp [t₁,t₂]
    tauto
  rw [he,Finset.card_product, Nat.mul_comm 2 d,pow_mul,pow_two]
  exact Nat.mul_le_mul (near_grid_card b o₁ hh s₁ row.1 k) (near_grid_card b o₂ hh s₂ row.2 k)

end
end Falconer
