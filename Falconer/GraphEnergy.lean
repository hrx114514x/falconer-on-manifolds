import Falconer.GraphPairing
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Falconer
open scoped BigOperators
open MeasureTheory

/-- A symmetric retained relation gives the same degree bound in both directions. -/
theorem two_mul_norm_sum_symmetric_edge_pairing_le {ι : Type*}
    (s : Finset ι) (Adj : ι → ι → Prop) [DecidableRel Adj]
    (hsym : Symmetric Adj) (u v : ι → ℂ) (z : ι → ι → ℂ) (R : ℕ)
    (hz : ∀ i ∈ s, ∀ j ∈ s.filter (Adj i), ‖z i j‖ ≤ 1)
    (hR : ∀ i ∈ s, (s.filter (Adj i)).card ≤ R) :
    2 * ‖∑ i ∈ s, ∑ j ∈ s.filter (Adj i), z i j * (u i * v j)‖ ≤
      (R : ℝ) * (∑ i ∈ s, ‖u i‖ ^ 2) + (R : ℝ) * (∑ j ∈ s, ‖v j‖ ^ 2) := by
  apply two_mul_norm_sum_edge_pairing_le s s Adj u v z R R hz hR
  intro j hj
  have hfilter : s.filter (fun i => Adj i j) = s.filter (Adj j) := by
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => ⟨fun h => hsym h, fun h => hsym h⟩
  rw [hfilter]
  exact hR j hj

/-- Sum cap weights before taking any uniform bound on the integrated energy. -/
theorem sum_integral_weight_mul_eq_integral_of_partition
    {α κ : Type*} [MeasurableSpace α] (μ : Measure α) (caps : Finset κ)
    (w : κ → α → ℝ) (energy : α → ℝ)
    (hpart : ∀ x, ∑ k ∈ caps, w k x = 1)
    (hint : ∀ k ∈ caps, Integrable (fun x => w k x * energy x) μ) :
    (∑ k ∈ caps, ∫ x, w k x * energy x ∂μ) = ∫ x, energy x ∂μ := by
  rw [← integral_finset_sum caps hint]
  congr 1
  funext x
  rw [← Finset.sum_mul, hpart x, one_mul]

/-- For cap-dependent retained edges, sum the weights before bounding by
the full child energy. The child profiles themselves are cap independent. -/
theorem sum_weighted_symmetric_edge_pairing_le {ι κ : Type*}
    (s : Finset ι) (caps : Finset κ) (Adj : κ → ι → ι → Prop)
    [∀ k, DecidableRel (Adj k)] (hsym : ∀ k, Symmetric (Adj k))
    (u v : ι → ℂ) (z : κ → ι → ι → ℂ) (R : ℕ) (w : κ → ℝ)
    (hw : ∀ k ∈ caps, 0 ≤ w k) (hpart : ∑ k ∈ caps, w k = 1)
    (hz : ∀ k ∈ caps, ∀ i ∈ s, ∀ j ∈ s.filter (Adj k i), ‖z k i j‖ ≤ 1)
    (hR : ∀ k ∈ caps, ∀ i ∈ s, (s.filter (Adj k i)).card ≤ R) :
    (∑ k ∈ caps, w k * (2 * ‖∑ i ∈ s, ∑ j ∈ s.filter (Adj k i),
        z k i j * (u i * v j)‖)) ≤
      (R : ℝ) * (∑ i ∈ s, ‖u i‖ ^ 2) + (R : ℝ) * (∑ j ∈ s, ‖v j‖ ^ 2) := by
  refine (Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left
      (two_mul_norm_sum_symmetric_edge_pairing_le s (Adj k) (hsym k) u v (z k) R
        (hz k hk) (hR k hk)) (hw k hk)).trans_eq ?_
  rw [← Finset.sum_mul, hpart, one_mul]

end Falconer
