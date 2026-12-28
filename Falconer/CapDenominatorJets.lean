import Falconer.SmoothCaps

/-! The denominator of the smooth cap partition has bounded ambient jets.
Only the bumps in a closed cap contribute, including at its boundary. -/

open Metric Set MeasureTheory
open scoped ContDiff

namespace Falconer
set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The sum of the unnormalized bumps for the given set of centers. -/
noncomputable def angularCapDenominator (S : Finset (sphere (0 : V) 1))
    {δ : ℝ} (hδ : 0 < δ) (x : V) : ℝ :=
  ∑ c ∈ S, halfCapBump (c : V) hδ x

theorem angularCapDenominator_contDiff (S : Finset (sphere (0 : V) 1))
    {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (angularCapDenominator S hδ) :=
  ContDiff.sum (fun _ _ => (halfCapBump _ hδ).contDiff)

theorem angularCapDenominator_one_le (S : Finset (sphere (0 : V) 1))
    {δ : ℝ} (hδ : 0 < δ) {x : V}
    (hx : ∃ c ∈ S, dist x (c : V) ≤ δ/2) : 1 ≤ angularCapDenominator S hδ x := by
  obtain ⟨c, hc, hxc⟩ := hx
  have hc₁ : halfCapBump (c : V) hδ x = 1 :=
    (halfCapBump (c : V) hδ).one_of_mem_closedBall (mem_closedBall.mpr hxc)
  rw [← hc₁]
  exact Finset.single_le_sum (f := fun c : sphere (0 : V) 1 => halfCapBump (c : V) hδ x)
    (fun c _ => (halfCapBump (c : V) hδ).nonneg) hc

theorem halfCapBump_iteratedFDeriv_eq_zero_of_lt_dist
    (n : ℕ) (c : V) {δ : ℝ} (hδ : 0 < δ) {x : V} (hx : δ < dist x c) :
    iteratedFDeriv ℝ n (halfCapBump c hδ : V → ℝ) x = 0 := by
  apply image_eq_zero_of_nmem_tsupport
  intro hmem
  have hb := tsupport_iteratedFDeriv_subset (𝕜 := ℝ)
    (f := (halfCapBump c hδ : V → ℝ)) n hmem
  rw [(halfCapBump c hδ).tsupport_eq] at hb
  exact (not_le_of_gt hx) (mem_closedBall.mp hb)

/-- Separated cap centers give uniform derivative bounds on the denominator
at every ambient point, without any total-cardinality factor. -/
theorem angularCapDenominator_derivative_bound
    (μ : Measure V) [μ.IsAddHaarMeasure] (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S : Finset (sphere (0 : V) 1)) (δ : ℝ) (hδ : 0 < δ),
      (∀ c ∈ S, ∀ d ∈ S, c ≠ d → δ/2 < dist c d) →
      ∀ x, ‖iteratedFDeriv ℝ n (angularCapDenominator S hδ) x‖ ≤ C * (δ⁻¹)^n := by
  classical
  obtain ⟨A, hA, hb⟩ := halfCapBump_derivative_bound (V := V) n
  refine ⟨(5 : ℝ)^Module.finrank ℝ V * A, by positivity, fun S δ hδ hsep x => ?_⟩
  let I := sphere (0 : V) 1
  let T := S.filter (fun c : I => dist x (c : V) ≤ δ)
  let f (c : I) : V → ℝ := halfCapBump (c : V) hδ
  let J (c : I) := iteratedFDeriv ℝ n (f c) x
  have hpack : (T.card : ℝ) ≤ (5 : ℝ)^Module.finrank ℝ V := by
    have hp := card_separated_centers_in_ball μ T (fun c : I => (c : V))
      (fun _ _ => rfl) x hδ.le (half_pos hδ)
      (fun c hc => by simpa only [dist_comm] using (Finset.mem_filter.mp hc).2)
      (fun c hc d hd hcd => (hsep c (Finset.mem_filter.mp hc).1
        d (Finset.mem_filter.mp hd).1 hcd).le)
    have hratio : 2*δ/(δ/2) + 1 = (5 : ℝ) := by field_simp; ring
    simpa only [hratio] using hp
  have hJS : iteratedFDeriv ℝ n (angularCapDenominator S hδ) x = ∑ c ∈ S, J c := by
    change iteratedFDeriv ℝ n (∑ c ∈ S, f c ·) x = _
    rw [iteratedFDeriv_sum (f := f) (u := S) (i := n) (fun c _ => (halfCapBump (c : V) hδ).contDiff)]
    simp only [Finset.sum_apply, J]
    rfl
  have hST : (∑ c ∈ T, J c) = ∑ c ∈ S, J c := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro c hc hnot
    have hfar : δ < dist x (c : V) := by
      exact lt_of_not_ge (fun h => hnot (Finset.mem_filter.mpr ⟨hc,h⟩))
    exact halfCapBump_iteratedFDeriv_eq_zero_of_lt_dist n (c : V) hδ hfar
  rw [hJS, ← hST]
  calc
    _ ≤ ∑ c ∈ T, ‖J c‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ T, A * (δ⁻¹)^n := Finset.sum_le_sum (fun c _ => hb c δ hδ x)
    _ = (T.card : ℝ) * (A * (δ⁻¹)^n) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hpack (by positivity)

end Falconer
