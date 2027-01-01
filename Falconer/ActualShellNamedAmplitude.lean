import Falconer.ActualNamedShellH
import Falconer.ActualNearShellTransform

open Set MeasureTheory Filter Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A scalar angular amplitude normalization commutes exactly with
the original model-normalized endpoint transform. -/
theorem nearShellTransform_scale_symbol {Z : Type*} [MeasurableSpace Z]
    (μ : Measure E) (X : Set E) (M : ℝ) (Φ : Z×E→ℝ) (b : Z×E→ℂ) (c : ℂ) (z : Z) :
    nearShellTransform μ X M Φ (fun x => c*b x) z=c*nearShellTransform μ X M Φ b z := by
  unfold nearShellTransform nearShellIntegrand
  have he : (fun x:E=>Complex.exp ((Φ (z,x):ℂ)*Complex.I)*(c*b (z,x))) =
      fun x => c*(Complex.exp ((Φ (z,x):ℂ)*Complex.I)*b (z,x)) := by
    funext x
    ring
  rw [he,integral_const_mul]
  ring

/-- The named positive angular H pays two amplitude scalings only
through their squared product. No scale or measure changes. -/
theorem shellNamedH_scale_symbols
    (μ ν : Measure E) (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (c₁ c₂ : ℂ) (d : ℕ) (P R : ℝ) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ (fun x=>c₁*b₁ x) (fun x=>c₂*b₂ x) d P R =
      (‖c₁‖ₑ*‖c₂‖ₑ)^2*shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R := by
  unfold shellNamedH
  simp_rw [nearShellTransform_scale_symbol,enorm_mul,mul_pow]
  simp_rw [lintegral_const_mul' _ _ (by simp : ‖c₁‖ₑ^2≠∞),
    lintegral_const_mul' _ _ (by simp : ‖c₂‖ₑ^2≠∞)]
  have hEq (r : ℝ) : (‖c₁‖ₑ^2 *
      ∫⁻ w : sphere (0:E) 1,‖nearShellTransform μ X M₁
        (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₁ (z.1.2,z.2))
        (fun z : (ℝ×sphere (0:E) 1)×E => b₁ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume:Measure E).toSphere) *
      (‖c₂‖ₑ^2 * ∫⁻ w : sphere (0:E) 1,‖nearShellTransform ν Y M₂
        (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₂ (z.1.2,z.2))
        (fun z : (ℝ×sphere (0:E) 1)×E => b₂ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume:Measure E).toSphere) =
      (‖c₁‖ₑ^2*‖c₂‖ₑ^2)*((∫⁻ w : sphere (0:E) 1,‖nearShellTransform μ X M₁
        (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₁ (z.1.2,z.2))
        (fun z : (ℝ×sphere (0:E) 1)×E => b₁ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume:Measure E).toSphere)*
        (∫⁻ w : sphere (0:E) 1,‖nearShellTransform ν Y M₂
        (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₂ (z.1.2,z.2))
        (fun z : (ℝ×sphere (0:E) 1)×E => b₂ (z.2,z.1.2)) (r,w)‖ₑ^2 ∂(volume:Measure E).toSphere)) := by
    ac_rfl
  simp_rw [hEq]
  rw [lintegral_const_mul' _ _ ((ENNReal.mul_lt_top (by simp : ‖c₁‖ₑ^2<∞) (by simp : ‖c₂‖ₑ^2<∞)).ne)]
  ac_rfl

/-- Removing the fixed positive amplitude normalization from two
actual B symbols restores exactly the original A named H. -/
theorem shellNamedH_unscale_positive
    (μ ν : Measure E) (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) {A B : ℝ} (hA : 0<A) (hB : 0<B)
    (d : ℕ) (P R : ℝ) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      (ENNReal.ofReal (A*B))^2 *
        shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂
          (fun z=>A⁻¹ • b₁ z) (fun z=>B⁻¹ • b₂ z) d P R := by
  have H := shellNamedH_scale_symbols μ ν X Y M₁ M₂ Φ₁ Φ₂
    (fun z => A⁻¹ • b₁ z) (fun z => B⁻¹ • b₂ z) (A:ℂ) (B:ℂ) d P R
  have hAeq : (fun z:E×E=>(A:ℂ)*(A⁻¹ • b₁ z))=b₁ := by
    funext z
    rw [Complex.real_smul,←mul_assoc,Complex.ofReal_inv,mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hA.ne'),one_mul]
  have hBeq : (fun z:E×E=>(B:ℂ)*(B⁻¹ • b₂ z))=b₂ := by
    funext z
    rw [Complex.real_smul,←mul_assoc,Complex.ofReal_inv,mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hB.ne'),one_mul]
  rw [hAeq,hBeq,←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hA,abs_of_pos hB,
    ←ENNReal.ofReal_mul hA.le] at H
  exact H
end
end Falconer
