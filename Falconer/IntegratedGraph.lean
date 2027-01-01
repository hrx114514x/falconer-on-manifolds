import Falconer.GraphEnergy
import Falconer.RetainedAdjacency
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Falconer.RawEdgeMass

/-! Integral assembly for the retained graph and rejected edges in (B).
The ambient integration variable can be the product of the two angular
variables and the radial variable. The radial window may be included in
the measure. Rejected errors are bounded after integration, not before. -/

namespace Falconer

open MeasureTheory
open scoped ComplexConjugate

theorem sum_pair_conj_eq_sq_norm {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, f i * conj (f j)) = (‖∑ i ∈ s, f i‖ ^ 2 : ℝ) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' (∑ i ∈ s, f i)

/-- Pointwise expansion: sum the partition before forming the energy,
then split the finite label set. No test is imposed inside any integral. -/
theorem cap_edge_energy_expansion {ι κ : Type*} (s : Finset ι) (caps : Finset κ)
    (Adj : κ → ι → ι → Prop) [∀ c, DecidableRel (Adj c)] (f : ι → ℂ)
    (w : κ → ℝ) (hpart : ∑ c ∈ caps, w c = 1) :
    ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) =
      (∑ c ∈ caps, (w c : ℂ) *
        (∑ i ∈ s, ∑ j ∈ s.filter (Adj c i), f i * conj (f j))) +
      ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j),
        (w c : ℂ) * (f i * conj (f j)) := by
  have hw : (∑ c ∈ caps, (w c : ℂ)) = 1 := by exact_mod_cast hpart
  rw [← Finset.sum_add_distrib]
  symm
  calc
    _ = ∑ c ∈ caps, (w c : ℂ) * (∑ i ∈ s, ∑ j ∈ s, f i * conj (f j)) := by
      apply Finset.sum_congr rfl
      intro c _
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter_add_sum_filter_not s (Adj c i)]
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul, sum_pair_conj_eq_sq_norm]

/-- Rejection is a decision on labels, not a restriction on integration
variables. Inactive, first angle, second angle, and scalar failures each
supply the corresponding bound on the integrated coefficient. -/
theorem integrated_error_of_not_retained
    {A D E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {active₁ : A → Prop} {active₂ : D → Prop} {φ₁ : A → ℝ} {φ₂ : D → ℝ}
    {B₁ : A → E} {B₂ : D → F} {τ : ℝ} {u v : A × D} {z : ℂ} {err : ℝ}
    (h : ¬ RetainedAdj active₁ active₂ φ₁ φ₂ B₁ B₂ τ u v)
    (hε : 0 ≤ err)
    (hn : ¬(active₁ u.1 ∧ active₂ u.2 ∧ active₁ v.1 ∧ active₂ v.2) → z = 0)
    (h₁ : τ < ‖B₁ u.1 - B₁ v.1‖ → ‖z‖ ≤ err)
    (h₂ : τ < ‖B₂ u.2 - B₂ v.2‖ → ‖z‖ ≤ err)
    (hs : τ < |(φ₁ u.1 - φ₁ v.1) + (φ₂ u.2 - φ₂ v.2)| → ‖z‖ ≤ err) :
    ‖z‖ ≤ err := by
  classical
  by_cases ha : active₁ u.1 ∧ active₂ u.2 ∧ active₁ v.1 ∧ active₂ v.2
  · by_cases hx : ‖B₁ u.1 - B₁ v.1‖ ≤ τ
    · by_cases hy : ‖B₂ u.2 - B₂ v.2‖ ≤ τ
      · apply hs
        apply lt_of_not_ge
        intro hscalar
        exact h ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hx, hy, hscalar⟩
      · exact h₂ (lt_of_not_ge hy)
    · exact h₁ (lt_of_not_ge hx)
  · simpa [hn ha] using hε

/-- Complex rejected coefficients are integrated first; only then is
their norm bounded. The retained pointwise Schur estimate pays no cap
count, because the nonnegative weights sum to one at each parameter. -/
theorem integrated_graph_energy_le
    {Z ι κ : Type*} [MeasurableSpace Z] (μ : Measure Z) (s : Finset ι) (caps : Finset κ)
    (Adj : κ → ι → ι → Prop) [∀ c, DecidableRel (Adj c)]
    (hsym : ∀ c, Symmetric (Adj c)) (R : ℕ)
    (hR : ∀ c ∈ caps, ∀ i ∈ s, (s.filter (Adj c i)).card ≤ R)
    (F : ι → Z → ℂ) (w : κ → Z → ℝ)
    (hw : ∀ x c, c ∈ caps → 0 ≤ w c x)
    (hpart : ∀ x, ∑ c ∈ caps, w c x = 1)
    (hchild : ∀ i ∈ s, Integrable (fun x => ‖F i x‖ ^ 2) μ)
    (hedge : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x => (w c x : ℂ) * (F i x * conj (F j x))) μ)
    (err : κ → ι → ι → ℝ)
    (herr : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s.filter (fun j => ¬Adj c i j),
      ‖∫ x, (w c x : ℂ) * (F i x * conj (F j x)) ∂μ‖ ≤ err c i j) :
    (∫ x, ‖∑ i ∈ s, F i x‖ ^ 2 ∂μ) ≤
      (R : ℝ) * (∑ i ∈ s, ∫ x, ‖F i x‖ ^ 2 ∂μ) +
      ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j), err c i j := by
  let K : Z → ℂ := fun x => ∑ c ∈ caps, (w c x : ℂ) *
    (∑ i ∈ s, ∑ j ∈ s.filter (Adj c i), F i x * conj (F j x))
  let D : Z → ℂ := fun x => ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j),
    (w c x : ℂ) * (F i x * conj (F j x))
  have hKi : Integrable K μ := by
    simp only [K, Finset.mul_sum]
    exact integrable_finset_sum _ fun c hc => integrable_finset_sum _ fun i hi =>
      integrable_finset_sum _ fun j hj => hedge c hc i hi j (Finset.mem_filter.mp hj).1
  have hDi : Integrable D μ := by
    exact integrable_finset_sum _ fun c hc => integrable_finset_sum _ fun i hi =>
      integrable_finset_sum _ fun j hj => hedge c hc i hi j (Finset.mem_filter.mp hj).1
  have hpt : ∀ x, ‖∑ i ∈ s, F i x‖ ^ 2 = (K x).re + (D x).re := by
    intro x
    simpa only [K, D, Complex.ofReal_re, Complex.add_re] using congrArg Complex.re
      (cap_edge_energy_expansion s caps Adj (fun i => F i x) (fun c => w c x) (hpart x))
  have hK : ∀ x, (K x).re ≤ (R : ℝ) * ∑ i ∈ s, ‖F i x‖ ^ 2 := by
    intro x
    have ht := sum_weighted_symmetric_edge_pairing_le s caps Adj hsym
      (fun i => F i x) (fun i => conj (F i x)) (fun _ _ _ => 1) R (fun c => w c x)
      (hw x) (hpart x) (by intros; simp) hR
    simp only [one_mul, Complex.norm_conj] at ht
    have hp : (K x).re ≤ ∑ c ∈ caps, w c x *
        ‖∑ i ∈ s, ∑ j ∈ s.filter (Adj c i), F i x * conj (F j x)‖ := by
      simp only [K, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      apply Finset.sum_le_sum
      intro c hc
      apply mul_le_mul_of_nonneg_left _ (hw x c hc)
      simpa only [Complex.re_sum, Complex.mul_re] using
        Complex.re_le_norm (∑ i ∈ s, ∑ j ∈ s.filter (Adj c i), F i x * conj (F j x))
    -- Keep the factor of two through the Schur estimate, then cancel it.
    have ht' : 2 * (∑ c ∈ caps, w c x *
        ‖∑ i ∈ s, ∑ j ∈ s.filter (Adj c i), F i x * conj (F j x)‖) ≤
        (R : ℝ) * (∑ i ∈ s, ‖F i x‖ ^ 2) + (R : ℝ) * (∑ i ∈ s, ‖F i x‖ ^ 2) := by
      simpa only [Finset.mul_sum, mul_left_comm (2 : ℝ)] using ht
    linarith
  have hmain : (∫ x, (K x).re ∂μ) ≤ (R : ℝ) * ∑ i ∈ s, ∫ x, ‖F i x‖ ^ 2 ∂μ := by
    calc
      _ ≤ ∫ x, (R : ℝ) * ∑ i ∈ s, ‖F i x‖ ^ 2 ∂μ :=
        integral_mono hKi.re ((integrable_finset_sum s hchild).const_mul _) hK
      _ = _ := by rw [integral_const_mul, integral_finset_sum s hchild]
  have herror : (∫ x, (D x).re ∂μ) ≤
      ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j), err c i j := by
    have h := integral_re hDi
    change (∫ x, (D x).re ∂μ) = (∫ x, D x ∂μ).re at h
    rw [h]
    unfold D
    rw [integral_finset_sum]
    · simp only [Complex.re_sum]
      apply Finset.sum_le_sum
      intro c hc
      rw [integral_finset_sum]
      · simp only [Complex.re_sum]
        apply Finset.sum_le_sum
        intro i hi
        rw [integral_finset_sum]
        · simp only [Complex.re_sum]
          exact Finset.sum_le_sum fun j hj => (Complex.re_le_norm _).trans (herr c hc i hi j hj)
        · exact fun j hj => hedge c hc i hi j (Finset.mem_filter.mp hj).1
      · exact fun i hi => integrable_finset_sum _ fun j hj =>
          hedge c hc i hi j (Finset.mem_filter.mp hj).1
    · exact fun c hc => integrable_finset_sum _ fun i hi =>
        integrable_finset_sum _ fun j hj => hedge c hc i hi j (Finset.mem_filter.mp hj).1
  simp_rw [hpt]
  have hKi' : Integrable (fun x => (K x).re) μ := hKi.re
  have hDi' : Integrable (fun x => (D x).re) μ := hDi.re
  rw [integral_add hKi' hDi']
  exact add_le_add hmain herror

/-- An exact measurable disjoint partition splits a parent transform,
even when the measure charges geometric grid boundaries. -/
theorem integral_transform_eq_sum_disjoint_cells
    {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset ι)
    (cell : ι → Set X) (parent : Set X) (g : X → ℂ)
    (hcover : parent = ⋃ i ∈ s, cell i)
    (hmeas : ∀ i ∈ s, MeasurableSet (cell i))
    (hdisj : Set.PairwiseDisjoint (↑s) cell)
    (hint : ∀ i ∈ s, IntegrableOn g (cell i) μ) :
    (∫ x in parent, g x ∂μ) = ∑ i ∈ s, ∫ x in cell i, g x ∂μ := by
  rw [hcover]
  exact integral_finset_biUnion s hmeas hdisj hint

/-- Bound exactly the nested error sum in `integrated_graph_energy_le`.
Only the number of cap pairs can appear, not the number of child edges. -/
theorem integrated_graph_raw_errors_le {A B κ : Type*}
    (s : Finset A) (t : Finset B) (caps : Finset κ)
    (Adj : κ → (A × B) → (A × B) → Prop) [∀ c, DecidableRel (Adj c)]
    (m : A → ℝ) (n : B → ℝ) (err : κ → (A × B) → (A × B) → ℝ)
    {M N ε : ℝ} (hε : 0 ≤ ε) (hm : ∀ a, 0 ≤ m a) (hn : ∀ b, 0 ≤ n b)
    (hM : ∑ a ∈ s, m a ≤ M) (hN : ∑ b ∈ t, n b ≤ N)
    (herr : ∀ c ∈ caps, ∀ i ∈ s ×ˢ t, ∀ j ∈ (s ×ˢ t).filter (fun j => ¬Adj c i j),
      err c i j ≤ ε * ((m i.1 * n i.2) * (m j.1 * n j.2))) :
    (∑ c ∈ caps, ∑ i ∈ s ×ˢ t, ∑ j ∈ (s ×ˢ t).filter (fun j => ¬Adj c i j),
      err c i j) ≤ (caps.card : ℝ) * (ε * (M ^ 2 * N ^ 2)) := by
  classical
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c hc
  let reject : (A × B) × (A × B) → Prop := fun z => ¬Adj c z.1 z.2
  have hp := sum_filtered_raw_edge_errors_le s t reject m n (fun z => err c z.1 z.2)
    hε hm hn hM hN (by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      have hz'' := Finset.mem_product.mp hz'.1
      exact herr c hc z.1 hz''.1 z.2 (Finset.mem_filter.mpr ⟨hz''.2, hz'.2⟩))
  simpa only [Finset.sum_filter, Finset.sum_product, reject] using hp

end Falconer
