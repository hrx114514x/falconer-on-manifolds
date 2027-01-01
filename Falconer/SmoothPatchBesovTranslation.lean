import Falconer.Dyadic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! An actual L¹ translation modulus from summable dyadic pieces. We
allow a strict small loss in the exponent, which avoids any issue at a
scale cutoff and suffices for the existence of a positive Besov index. -/
open Set MeasureTheory Filter
open scoped ENNReal FourierTransform InnerProductSpace
namespace Falconer
noncomputable section

abbrev PatchL1 := Lp ℂ 1 (volume : Measure ℝ)

def patchTranslate (h : ℝ) : PatchL1 →L[ℂ] PatchL1 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x+h)
    (measurePreserving_add_right (volume : Measure ℝ) h)).toContinuousLinearMap

def patchTranslateDiff (h : ℝ) : PatchL1 →L[ℂ] PatchL1 :=
  patchTranslate h - ContinuousLinearMap.id ℂ PatchL1

theorem patchTranslate_norm (h : ℝ) (u : PatchL1) : ‖patchTranslate h u‖ = ‖u‖ := by
  exact Lp.norm_compMeasurePreserving _ _

theorem patchTranslateDiff_bound (h : ℝ) (u : PatchL1) :
    ‖patchTranslateDiff h u‖ ≤ 2*‖u‖ := by
  change ‖patchTranslate h u-u‖ ≤ _
  calc
    _ ≤ ‖patchTranslate h u‖ + ‖u‖ := norm_sub_le _ _
    _ = _ := by rw [patchTranslate_norm]; ring

theorem patchTranslateDiff_coe (h : ℝ) (u : PatchL1) :
    (patchTranslateDiff h u : ℝ → ℂ) =ᵐ[volume] fun x => u (x+h)-u x := by
  change (patchTranslate h u - u : PatchL1) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (patchTranslate h u) u,
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right (volume : Measure ℝ) h)] with x hx hx'
  rw [hx]
  change (patchTranslate h u) x - u x = _
  rw [show (patchTranslate h u) x = u (x+h) from hx']

theorem patchTranslate_interpolate (x u v θ : ℝ)
    (hx : 0 ≤ x) (hu : x ≤ u) (hv : x ≤ v) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    x ≤ u^(1-θ)*v^θ := by
  by_cases h : x = 0
  · rw [h]; exact mul_nonneg (Real.rpow_nonneg (hx.trans hu) _) (Real.rpow_nonneg (hx.trans hv) _)
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    calc
      x = x^(1-θ)*x^θ := by rw [← Real.rpow_add hp]; simp
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hx hu (by linarith))
        (Real.rpow_le_rpow hx hv hθ) (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans hu) _)

private theorem patchSummableGeom (C : ℝ) {a : ℝ} (ha : a < 0) :
    Summable (fun n : ℕ => C*((2:ℝ)^a)^n) :=
  (summable_geometric_of_lt_one (by positivity) (by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha)).mul_left C

/-- Summability of the bands and a genuine modulus of translation for
their L¹ sum. The high derivative cost is explicit, with scale 2^n. -/
theorem patchTranslate_dyadic_modulus
    (u : ℕ → PatchL1) (A B c θ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hθc : θ < c)
    (hsize : ∀ n, ‖u n‖ ≤ A*((2:ℝ)^(-c))^n)
    (hdiff : ∀ h : ℝ, ∀ n, ‖patchTranslateDiff h (u n)‖ ≤ (B*|h|)*((2:ℝ)^(1-c))^n) :
    Summable u ∧ ∃ D ≥ (0:ℝ), ∀ h : ℝ,
      ‖patchTranslateDiff h (∑' n, u n)‖ ≤ D*|h|^θ := by
  have hu : Summable (fun n => ‖u n‖) := Summable.of_nonneg_of_le
    (fun n => norm_nonneg _) hsize (patchSummableGeom A (by linarith))
  have hs : Summable u := hu.of_norm
  let q := (2:ℝ)^(θ-c)
  let D := ((2*A)^(1-θ)*B^θ) * (∑' n : ℕ, q^n)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqsum : Summable (fun n : ℕ => q^n) := by
    simpa [q] using patchSummableGeom 1 (by linarith : θ-c < 0)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB _))
      (tsum_nonneg fun n => pow_nonneg hq _)
  refine ⟨hs,D,hD,?_⟩
  intro h
  let C := ((2*A)^(1-θ)*B^θ)*|h|^θ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb : ∀ n, ‖patchTranslateDiff h (u n)‖ ≤ C*q^n := by
    intro n
    let x := ‖patchTranslateDiff h (u n)‖
    have h1 : x ≤ (2*A)*((2:ℝ)^(-c))^n :=
      (patchTranslateDiff_bound h (u n)).trans (by nlinarith [hsize n])
    have h2 := hdiff h n
    have hx : 0 ≤ x := norm_nonneg _
    calc
      _ ≤ x^(1-θ)*x^θ := patchTranslate_interpolate x x x θ hx le_rfl le_rfl hθ.le hθ'
      _ ≤ ((2*A)^(1-θ)*(B*|h|)^θ)*((2:ℝ)^(θ-c))^n :=
        dyadic_interpolation_bound n (by positivity : 0 ≤ 2*A) (by positivity : 0 ≤ B*|h|)
          hx hx hθ.le hθ' h1 h2
      _ = C*q^n := by
        rw [Real.mul_rpow hB (abs_nonneg h)]
        dsimp [C,q]
        ring
  have ht : Summable (fun n => ‖patchTranslateDiff h (u n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb (hqsum.mul_left C)
  rw [(patchTranslateDiff h).map_tsum hs]
  calc
    _ ≤ ∑' n, ‖patchTranslateDiff h (u n)‖ := norm_tsum_le_tsum_norm ht
    _ ≤ ∑' n, C*q^n := ht.tsum_le_tsum hb (hqsum.mul_left C)
    _ = D*|h|^θ := by
      rw [tsum_mul_left]
      dsimp [C,D]
      ring

/-- Mathlib's exact half-period shift shows that the L¹ translation
modulus controls the ordinary Fourier transform. -/
theorem patch_fourier_translation_bound (f : ℝ → ℂ) (hf : Integrable f)
    (r : ℝ) (hr : r ≠ 0) :
    ‖𝓕 f r‖ ≤ (1/2:ℝ) *
      ∫ x, ‖f x-f (x+(1/(2*‖r‖^2):ℝ) • r)‖ := by
  rw [Real.fourierIntegral_eq, fourierIntegral_eq_half_sub_half_period_translate hr hf, norm_smul]
  have hhalf : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by norm_num
  rw [hhalf]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Circle.norm_smul] using
    (norm_integral_le_integral_norm (fun x : ℝ => (Real.fourierChar (-⟪x,r⟫_ℝ)) •
      (f x-f (x+(1/(2*‖r‖^2):ℝ) • r))))

theorem patchL1_norm (u : PatchL1) :
    ‖u‖ = ∫ x, ‖u x‖ := by
  rw [Lp.norm_def,eLpNorm_one_eq_lintegral_enorm,
    integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable u)]

theorem patchTranslateDiff_norm (h : ℝ) (u : PatchL1) :
    ‖patchTranslateDiff h u‖ = ∫ x, ‖u x-u (x+h)‖ := by
  rw [patchL1_norm]
  apply integral_congr_ae
  filter_upwards [patchTranslateDiff_coe h u] with x hx
  rw [hx,norm_sub_rev]

/-- Positive Besov translation modulus gives decay at all frequencies,
including the bounded central interval. -/
theorem patchL1_fourier_decay (u : PatchL1) (D θ : ℝ) (hD : 0 ≤ D) (hθ : 0 < θ)
    (hmod : ∀ h : ℝ, ‖patchTranslateDiff h u‖ ≤ D*|h|^θ) :
    ∃ C ≥ (0:ℝ), ∀ r : ℝ, ‖𝓕 (u : ℝ → ℂ) r‖ ≤ C*(1+|r|)^(-θ) := by
  let C := D/2 + ‖u‖*(2:ℝ)^θ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r
  have hu : Integrable (u : ℝ → ℂ) := memLp_one_iff_integrable.mp (Lp.memLp u)
  have hp : 0 < 1+|r| := by linarith [abs_nonneg r]
  by_cases hr : 1 ≤ |r|
  · have hrne : r ≠ 0 := by intro e; rw [e,abs_zero] at hr; norm_num at hr
    let h := (1/(2*‖r‖^2):ℝ) • r
    have hh : |h| = 1/(2*|r|) := by
      have hpos : 0 < |r| := abs_pos.mpr hrne
      rw [← Real.norm_eq_abs,show h = (1/(2*‖r‖^2):ℝ) • r by rfl,
        norm_smul,Real.norm_eq_abs (1/(2*‖r‖^2)),abs_of_nonneg (by positivity),
        Real.norm_eq_abs r]
      field_simp
      nlinarith [sq_abs r]
    have hh' : |h| ≤ (1+|r|)⁻¹ := by
      rw [hh,← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hpow : |h|^θ ≤ (1+|r|)^(-θ) := by
      rw [Real.rpow_neg hp.le,← Real.inv_rpow hp.le]
      exact Real.rpow_le_rpow (abs_nonneg _) hh' hθ.le
    calc
      _ ≤ (1/2:ℝ) * (∫ x, ‖u x-u (x+h)‖) := patch_fourier_translation_bound u hu r hrne
      _ ≤ (1/2:ℝ) * (D*|h|^θ) := by
        rw [← patchTranslateDiff_norm]; exact mul_le_mul_of_nonneg_left (hmod _) (by norm_num)
      _ ≤ C*(1+|r|)^(-θ) := by
        rw [← mul_assoc]
        apply mul_le_mul _ hpow (Real.rpow_nonneg (abs_nonneg _) _) hC
        dsimp [C]; nlinarith [mul_nonneg (norm_nonneg u) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) θ)]
  · have hnorm : ‖𝓕 (u : ℝ → ℂ) r‖ ≤ ‖u‖ := by
      rw [Real.fourierIntegral_eq,patchL1_norm]
      simpa only [Circle.norm_smul] using
        (norm_integral_le_integral_norm (fun x : ℝ => Real.fourierChar (-⟪x,r⟫_ℝ) • u x))
    have hh : (1+|r|)^θ ≤ (2:ℝ)^θ :=
      Real.rpow_le_rpow hp.le (by linarith) hθ.le
    have hh' : ‖u‖*(1+|r|)^θ ≤ C := by
      dsimp [C]
      exact (mul_le_mul_of_nonneg_left hh (norm_nonneg u)).trans (by linarith)
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv]
    exact hnorm.trans ((le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr hh')

end
end Falconer
