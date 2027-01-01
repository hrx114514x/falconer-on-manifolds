import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! A smooth normal radius calibration, including the center. The relevant
Gauss identity and squared-speed conservation are explicit inputs. -/
open scoped InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem metric_inner_nonneg (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ) (v : E) : 0 ≤ ⟪G v,v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hp v hv).le

/-- Cauchy–Schwarz for a positive symmetric coordinate metric operator,
without installing a second inner-product-space instance on the chart. -/
theorem metric_inner_abs_le (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G v,w⟫_ℝ = ⟪G w,v⟫_ℝ)
    (T w : E) : |⟪G T,w⟫_ℝ| ≤ √⟪G T,T⟫_ℝ * √⟪G w,w⟫_ℝ := by
  by_cases ht : T = 0
  · simp [ht]
  let A : ℝ := ⟪G T,T⟫_ℝ
  let B : ℝ := ⟪G T,w⟫_ℝ
  let C : ℝ := ⟪G w,w⟫_ℝ
  have hA : 0 < A := hp _ ht
  have hC : 0 ≤ C := metric_inner_nonneg G hp w
  have h := metric_inner_nonneg G hp (w - (B/A) • T)
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    hsym w T] at h
  change 0 ≤ (C - B/A * B) - (B/A * B - (B/A) * ((B/A) * A)) at h
  have hmul : 0 ≤ ((C - B/A * B) - (B/A * B - (B/A) * ((B/A) * A))) * A :=
    mul_nonneg h hA.le
  have hsq : B^2 ≤ A*C := by
    have he : ((C - B/A * B) - (B/A * B - (B/A) * ((B/A) * A))) * A = A*C-B^2 := by
      field_simp [hA.ne']
      ring
    linarith [hmul,he]
  change |B| ≤ √A * √C
  have hr : 0 ≤ √A * √C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hs : |B|^2 ≤ (√A * √C)^2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hC]
    exact hsq
  exact (sq_le_sq₀ (abs_nonneg _) hr).mp hs

/-- Subtracting η normalizes the smooth radius to zero at the base point. -/
noncomputable def regularizedMetricRadius (G : E →L[ℝ] E) (η : ℝ) (v : E) : ℝ :=
  √(⟪G v,v⟫_ℝ + η^2) - η

theorem regularizedMetricRadius_zero (G : E →L[ℝ] E) {η : ℝ} (hη : 0 ≤ η) :
    regularizedMetricRadius G η 0 = 0 := by
  simp [regularizedMetricRadius, Real.sqrt_sq hη]

theorem metricRadius_sub_eta_le (G : E →L[ℝ] E) (η : ℝ) (v : E) :
    √⟪G v,v⟫_ℝ - η ≤ regularizedMetricRadius G η v := by
  apply sub_le_sub_right
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem hasDerivAt_regularizedMetricRadius (G : E →L[ℝ] E)
    (hp : ∀ v ≠ 0, 0 < ⟪G v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G v,w⟫_ℝ = ⟪G w,v⟫_ℝ)
    {η : ℝ} (hη : 0 < η) {V : ℝ → E} {t : ℝ} {w : E} (hV : HasDerivAt V w t) :
    HasDerivAt (fun s ↦ regularizedMetricRadius G η (V s))
      (⟪G (V t),w⟫_ℝ / √(⟪G (V t),V t⟫_ℝ + η^2)) t := by
  have hinner := (G.hasFDerivAt.comp_hasDerivAt t hV).inner ℝ hV
  have H := ((hinner.add_const (η^2)).sqrt
    (ne_of_gt (add_pos_of_nonneg_of_pos (metric_inner_nonneg G hp (V t)) (sq_pos_of_pos hη)))).sub_const η
  convert H using 1
  rw [hsym w (V t)]
  simp only [Function.comp_apply]
  generalize √(⟪G (V t),V t⟫_ℝ + η^2) = den
  ring

/-- Gauss and the constant-speed identity turn the smooth radius into a
metric 1-Lipschitz calibration along any differentiable competitor. -/
theorem regularizedMetricRadius_calibration
    (G₀ G₁ : E →L[ℝ] E)
    (hp₀ : ∀ v ≠ 0, 0 < ⟪G₀ v,v⟫_ℝ)
    (hsym₀ : ∀ v w, ⟪G₀ v,w⟫_ℝ = ⟪G₀ w,v⟫_ℝ)
    (hp₁ : ∀ v ≠ 0, 0 < ⟪G₁ v,v⟫_ℝ)
    (hsym₁ : ∀ v w, ⟪G₁ v,w⟫_ℝ = ⟪G₁ w,v⟫_ℝ)
    {η : ℝ} (hη : 0 < η) {V : ℝ → E} {t : ℝ} {v' T w : E}
    (hV : HasDerivAt V v' t)
    (hgauss : ⟪G₀ (V t),v'⟫_ℝ = ⟪G₁ T,w⟫_ℝ)
    (hspeed : ⟪G₁ T,T⟫_ℝ = ⟪G₀ (V t),V t⟫_ℝ) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ regularizedMetricRadius G₀ η (V s)) d t ∧
      |d| ≤ √⟪G₁ w,w⟫_ℝ := by
  let d := ⟪G₀ (V t),v'⟫_ℝ / √(⟪G₀ (V t),V t⟫_ℝ + η^2)
  refine ⟨d,hasDerivAt_regularizedMetricRadius G₀ hp₀ hsym₀ hη hV,?_⟩
  have hn := metric_inner_abs_le G₁ hp₁ hsym₁ T w
  have hs : √⟪G₁ T,T⟫_ℝ ≤ √(⟪G₀ (V t),V t⟫_ℝ + η^2) :=
    Real.sqrt_le_sqrt (hspeed ▸ le_add_of_nonneg_right (sq_nonneg _))
  have hz : 0 < √(⟪G₀ (V t),V t⟫_ℝ + η^2) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (metric_inner_nonneg G₀ hp₀ (V t)) (sq_pos_of_pos hη))
  dsimp [d]
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, hgauss]
  exact hn.trans (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg ⟪G₁ w,w⟫_ℝ))

end Falconer
