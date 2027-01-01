import Falconer.ActualNearShellTransform
import Falconer.ActualRetainedEnergy

/-! Exact near/far decomposition and near branch bound after both
original endpoint transforms have been split at the physical grid.
The two-angle radial measure may include the nonnegative shell
cutoff. The far part remains an oscillatory remainder, not counted
as a near term. -/
open Set MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {d : ℕ}
abbrev NearShellGridPair (d : ℕ) := (Fin d → ℤ) × (Fin d → ℤ)

def nearShellAdj (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ)
    (i j : NearShellGridPair d) : Prop :=
  dist (retainedGridCenter b o₁ h i.1) (retainedGridCenter b o₁ h j.1) ≤ (k:ℝ)*h ∧
  dist (retainedGridCenter b o₂ h i.2) (retainedGridCenter b o₂ h j.2) ≤ (k:ℝ)*h

theorem nearShellAdj_symm (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) :
    Symmetric (nearShellAdj b o₁ o₂ h k) := by
  intro i j hij
  exact ⟨by rw [dist_comm]; exact hij.1, by rw [dist_comm]; exact hij.2⟩

def nearShellTerm (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) (s₁ s₂ : Finset (Fin d → ℤ))
    (f : NearShellGridPair d → ℂ) : ℂ := by
  classical
  exact ∑ i ∈ s₁ ×ˢ s₂, ∑ j ∈ (s₁ ×ˢ s₂).filter (nearShellAdj b o₁ o₂ h k i),
    f i * conj (f j)

def farShellTerm (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) (s₁ s₂ : Finset (Fin d → ℤ))
    (f : NearShellGridPair d → ℂ) : ℂ := by
  classical
  exact ∑ i ∈ s₁ ×ˢ s₂, ∑ j ∈ (s₁ ×ˢ s₂).filter (fun j => ¬ nearShellAdj b o₁ o₂ h k i j),
    f i * conj (f j)

/-- Partitioning by true lattice centres gives the exact near and far
terms of the squared tensor transform, before any error estimate. -/
theorem nearShellTerm_add_far (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) (s₁ s₂ : Finset (Fin d → ℤ))
    (f : NearShellGridPair d → ℂ) :
    nearShellTerm b o₁ o₂ h k s₁ s₂ f + farShellTerm b o₁ o₂ h k s₁ s₂ f =
      ((‖∑ i ∈ s₁ ×ˢ s₂, f i‖^2 : ℝ):ℂ) := by
  classical
  unfold nearShellTerm farShellTerm
  rw [← Finset.sum_add_distrib]
  convert sum_pair_conj_eq_sq_norm (s₁ ×ˢ s₂) f using 1
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_filter_add_sum_filter_not _ _ _

theorem nearShellTerm_pointwise (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) {h : ℝ} (hh : 0 < h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d → ℤ)) (f : NearShellGridPair d → ℂ) :
    ‖nearShellTerm b o₁ o₂ h k s₁ s₂ f‖ ≤
      (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*∑ i ∈ s₁ ×ˢ s₂, ‖f i‖^2 := by
  classical
  have hdeg : ∀ i ∈ s₁ ×ˢ s₂,
      ((s₁ ×ˢ s₂).filter (nearShellAdj b o₁ o₂ h k i)).card ≤ (2*k+1)^(2*d) := by
    intro i hi
    have ht := near_pair_grid_degree b o₁ o₂ hh s₁ s₂ i k
    have he : (s₁ ×ˢ s₂).filter (nearShellAdj b o₁ o₂ h k i) =
        (s₁ ×ˢ s₂).filter (fun j =>
          dist (retainedGridCenter b o₁ h j.1) (retainedGridCenter b o₁ h i.1) ≤ (k:ℝ)*h ∧
          dist (retainedGridCenter b o₂ h j.2) (retainedGridCenter b o₂ h i.2) ≤ (k:ℝ)*h) := by
      ext j
      simp only [Finset.mem_filter,nearShellAdj]
      rw [dist_comm (retainedGridCenter b o₁ h j.1),dist_comm (retainedGridCenter b o₂ h j.2)]
    rw [he]
    exact ht
  have H := two_mul_norm_sum_symmetric_edge_pairing_le (s₁ ×ˢ s₂)
    (nearShellAdj b o₁ o₂ h k) (nearShellAdj_symm b o₁ o₂ h k)
    f (fun i => conj (f i)) (fun _ _ => 1) ((2*k+1)^(2*d))
    (by intros; simp) hdeg
  simp only [one_mul,Complex.norm_conj] at H
  change 2*‖nearShellTerm b o₁ o₂ h k s₁ s₂ f‖ ≤ _ at H
  linarith

variable {Z : Type*} [MeasurableSpace Z]

/-- The near contribution can be integrated before taking the bound.
The count of pairs is just the product of occupied grid lengths;
no parallel-direction count enters this branch. -/
theorem nearShellTerm_integrated (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) {h : ℝ} (hh : 0 < h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d → ℤ)) (σ : Measure Z)
    (f : NearShellGridPair d → Z → ℂ)
    (hf : ∀ i ∈ s₁ ×ˢ s₂, Measurable (f i))
    (hi : ∀ i ∈ s₁ ×ˢ s₂, Integrable (fun z => ‖f i z‖^2) σ)
    (H : ℝ) (hH : ∀ i ∈ s₁ ×ˢ s₂, (∫ z, ‖f i z‖^2 ∂σ) ≤ H) :
    ‖∫ z, nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i => f i z) ∂σ‖ ≤
      (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*(s₁.card:ℝ)*(s₂.card:ℝ)*H := by
  classical
  let K := fun z => nearShellTerm b o₁ o₂ h k s₁ s₂ (fun i => f i z)
  let C : ℝ := ((2*k+1:ℕ)^(2*d):ℕ)
  let D := fun z => C*∑ i ∈ s₁ ×ˢ s₂, ‖f i z‖^2
  have hK : Measurable K := by
    unfold K nearShellTerm
    apply Finset.measurable_sum
    intro i hi'
    apply Finset.measurable_sum
    intro j hj
    exact (hf i hi').mul (Complex.continuous_conj.measurable.comp (hf j (Finset.mem_filter.mp hj).1))
  have hD : Integrable D σ := (integrable_finset_sum _ hi).const_mul C
  have hb (z : Z) : ‖K z‖ ≤ D z := nearShellTerm_pointwise b o₁ o₂ hh k s₁ s₂ _
  have hKi : Integrable K σ := hD.mono' hK.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  calc
    _ = ‖∫ z, K z ∂σ‖ := rfl
    _ ≤ ∫ z, ‖K z‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, D z ∂σ := integral_mono hKi.norm hD hb
    _ = C*(∑ i ∈ s₁ ×ˢ s₂, ∫ z, ‖f i z‖^2 ∂σ) := by
      rw [integral_const_mul,integral_finset_sum _ hi]
    _ ≤ C*∑ _i ∈ s₁ ×ˢ s₂, H := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hH) (by dsimp [C]; positivity)
    _ = _ := by rw [Finset.sum_const,Finset.card_product]; simp [C,nsmul_eq_mul]; ring

end
end Falconer
