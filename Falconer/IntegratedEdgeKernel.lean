import Falconer.SpatialPairing
import Falconer.RejectedRadial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Pair-of-pairs Fubini transfer for a rejected edge in §4. The norm
is taken after the oscillatory parameter integral, not on its integrand. -/

namespace Falconer

open MeasureTheory
open scoped ComplexConjugate

/-- Four scalar characters in the edge form carry the row-minus-column
phase, including the sign flip from complex conjugation. -/
theorem four_phase_mul_conj (a b c d : ℝ) :
    (Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I)) *
        conj (Complex.exp ((c : ℂ) * Complex.I) * Complex.exp ((d : ℂ) * Complex.I)) =
      Complex.exp ((((a - c) + (b - d) : ℝ) : ℂ) * Complex.I) := by
  simp only [← Complex.exp_add, ← Complex.exp_conj, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

theorem integral_weighted_pair_eq_swap
    {T U V : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
    (ρ : Measure T) (μ : Measure U) (ν : Measure V)
    [SFinite ρ] [SFinite μ] [SFinite ν]
    (w : T → ℂ) (F : T → U → ℂ) (G : T → V → ℂ)
    (hi : Integrable (fun q : T × (U × V) =>
      w q.1 * (F q.1 q.2.1 * conj (G q.1 q.2.2))) (ρ.prod (μ.prod ν))) :
    (∫ t, w t * ((∫ u, F t u ∂μ) * conj (∫ v, G t v ∂ν)) ∂ρ) =
      ∫ z, (∫ t, w t * (F t z.1 * conj (G t z.2)) ∂ρ) ∂μ.prod ν := by
  calc
    _ = ∫ t, (∫ z : U × V, w t * (F t z.1 * conj (G t z.2)) ∂μ.prod ν) ∂ρ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [integral_const_mul, integral_prod_mul (F t) (fun v => conj (G t v)), integral_conj]
    _ = _ := integral_integral_swap hi

/-- A uniform bound on the already integrated kernel costs only the total
raw mass of the pair of pairs. It does not require positive mass. -/
theorem norm_integral_weighted_pair_le
    {T U V : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]
    (ρ : Measure T) (μ : Measure U) (ν : Measure V)
    [SFinite ρ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : T → ℂ) (F : T → U → ℂ) (G : T → V → ℂ)
    (hi : Integrable (fun q : T × (U × V) =>
      w q.1 * (F q.1 q.2.1 * conj (G q.1 q.2.2))) (ρ.prod (μ.prod ν)))
    {ε : ℝ}
    (hb : ∀ᵐ z ∂μ.prod ν,
      ‖∫ t, w t * (F t z.1 * conj (G t z.2)) ∂ρ‖ ≤ ε) :
    ‖∫ t, w t * ((∫ u, F t u ∂μ) * conj (∫ v, G t v ∂ν)) ∂ρ‖ ≤
      ε * (μ.prod ν).real Set.univ := by
  rw [integral_weighted_pair_eq_swap ρ μ ν w F G hi]
  exact norm_integral_le_of_norm_le_const hb

/-- Under a weight, an oscillatory slice may be estimated only on the
nonzero-weight set. The complementary slices contribute exactly zero. -/
theorem norm_weighted_slice_integral_le
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (a K : Z → ℂ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hw : ∀ᵐ z ∂μ, ‖a z‖ ≤ M) (hK : ∀ᵐ z ∂μ, a z ≠ 0 → ‖K z‖ ≤ ε)
    [IsFiniteMeasure μ] :
    ‖∫ z, a z * K z ∂μ‖ ≤ (M * ε) * μ.real Set.univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hw, hK] with z hz hk
  by_cases ha : a z = 0
  · simpa [ha] using mul_nonneg hM hε
  · rw [norm_mul]
    exact mul_le_mul hz (hk ha) (norm_nonneg _) hM

/-- Pass a fixed-four-point integrated oscillatory estimate to the
actual product of the four child transforms. -/
theorem norm_integral_weighted_four_spatial_le
    {T A B C D : Type*} [MeasurableSpace T]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (ρ : Measure T) (μ₁ : Measure A) (μ₂ : Measure B) (ν₁ : Measure C) (ν₂ : Measure D)
    [SFinite ρ] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (w : T → ℂ) (f₁ : T → A → ℂ) (f₂ : T → B → ℂ) (g₁ : T → C → ℂ) (g₂ : T → D → ℂ)
    (hi : Integrable (fun q : T × ((A × B) × (C × D)) =>
      w q.1 * ((f₁ q.1 q.2.1.1 * f₂ q.1 q.2.1.2) *
        conj (g₁ q.1 q.2.2.1 * g₂ q.1 q.2.2.2)))
      (ρ.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))))
    {ε : ℝ}
    (hb : ∀ᵐ z ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂),
      ‖∫ t, w t * ((f₁ t z.1.1 * f₂ t z.1.2) * conj (g₁ t z.2.1 * g₂ t z.2.2)) ∂ρ‖ ≤ ε) :
    ‖∫ t, w t * (((∫ x, f₁ t x ∂μ₁) * (∫ x, f₂ t x ∂μ₂)) *
      conj ((∫ x, g₁ t x ∂ν₁) * (∫ x, g₂ t x ∂ν₂))) ∂ρ‖ ≤
        ε * ((μ₁.real Set.univ * μ₂.real Set.univ) * (ν₁.real Set.univ * ν₂.real Set.univ)) := by
  simpa only [integral_prod_mul, measureReal_prod_four_univ] using
    norm_integral_weighted_pair_le ρ (μ₁.prod μ₂) (ν₁.prod ν₂) w
      (fun t z => f₁ t z.1 * f₂ t z.2) (fun t z => g₁ t z.1 * g₂ t z.2) hi hb

open Set
open scoped Interval

/-- With spatial points fixed, the radial failure needs phase control
only on the support of the angular weight multiplying the radial integral. -/
theorem norm_integral_rejected_radial_slices_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Ω → ℂ) (S : Ω → ℝ) {a b R S₀ τ M : ℝ}
    (hab : a ≤ b) (hR : 0 < R) (hτ : 0 < τ) (hM : 0 ≤ M)
    (hfail : τ < |S₀|) (hW : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ M)
    (hpert : ∀ᵐ ω ∂μ, W ω ≠ 0 → |S ω - S₀| ≤ τ / 2)
    (g : ℕ → ℝ → ℂ) (hc : ∀ n, ContinuousOn (g n) [[a, b]])
    (hd : ∀ n, ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (g n) (g (n + 1) x) x)
    (hz : ∀ n, g n a = 0 ∧ g n b = 0) (n : ℕ) :
    ‖∫ ω, W ω * (∫ x in a..b,
      Complex.exp ((((R * S ω : ℝ) : ℂ) * Complex.I) * (x : ℂ)) * g 0 x) ∂μ‖ ≤
      (M * ((∫ x in a..b, ‖g n x‖) / (R * (τ / 2)) ^ n)) * μ.real univ := by
  refine norm_weighted_slice_integral_le μ W _ M _ hM ?_ hW ?_
  · exact div_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
      (pow_nonneg (mul_nonneg hR.le (by positivity)) _)
  · filter_upwards [hpert] with ω hω hw
    exact rejected_radial_slice_decay hab hR hτ hfail (hω hw) g hc hd hz n

end Falconer
