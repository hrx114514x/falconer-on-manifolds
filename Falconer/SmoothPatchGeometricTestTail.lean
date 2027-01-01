import Falconer.SmoothPatchEuclidCoords
import Falconer.SmoothPatchCutoffTest

/-! Transfer the actual compact smooth oscillatory chart test from its
max-coordinate IBP estimate to the genuine Euclidean Fourier transform
and the integrated polynomial tail. The factor 2π is explicit. -/
open Set MeasureTheory
open scoped ENNReal ContDiff FourierTransform BigOperators
namespace Falconer
noncomputable section

def patchGeometricTest {n : ℕ} (g : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ)
    (R τ : ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * ((R*(-2*Real.pi*τ*g (patchEuclidCoords n p)) : ℝ) : ℂ)) *
    A (patchEuclidCoords n p)

theorem patchGeometricTest_fourier {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ) (R τ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (patchGeometricTest g A R τ)) r =
      ∫ p : Fin n → ℝ, Complex.exp (Complex.I *
        ((R*(-2*Real.pi*τ*g p) - ∑ j, ((2*Real.pi) • patchEuclidCoords n r) j * p j : ℝ) : ℂ)) * A p := by
  rw [← (patchEuclidCoords n).symm_apply_apply r,patchEuclidCoords_fourier]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [ContinuousLinearEquiv.apply_symm_apply,patchGeometricTest,← mul_assoc,← Complex.exp_add]
  have hsum : (∑ j, ((2*Real.pi) • patchEuclidCoords n r) j * p j) =
      2*Real.pi * ∑ j, p j * patchEuclidCoords n r j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [hsum]
  congr 2
  push_cast
  ring

theorem patchGeometricTest_smooth {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ) (R τ : ℝ)
    (hg : ContDiff ℝ ∞ g) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (patchGeometricTest g A R τ) := by
  have hcoord : ContDiff ℝ ∞ (patchEuclidCoords n) := (patchEuclidCoords n).contDiff
  unfold patchGeometricTest
  apply ContDiff.mul _ (hA.comp hcoord)
  apply ContDiff.cexp
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_const.mul (hg.comp hcoord))))

theorem patchGeometricTest_compact {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ) (R τ : ℝ)
    (hA : HasCompactSupport A) : HasCompactSupport (patchGeometricTest g A R τ) := by
  have hsupport : Function.support (patchGeometricTest g A R τ) =
      (patchEuclidCoords n) ⁻¹' Function.support A := by
    ext p
    simp [patchGeometricTest,Function.mem_support,Complex.exp_ne_zero]
  unfold HasCompactSupport tsupport
  rw [hsupport]
  change IsCompact (closure ((patchEuclidCoords n).toHomeomorph ⁻¹' Function.support A))
  rw [← (patchEuclidCoords n).toHomeomorph.isOpenMap.preimage_closure_eq_closure_preimage
    (patchEuclidCoords n).toHomeomorph.continuous]
  exact (patchEuclidCoords n).toHomeomorph.isCompact_preimage.mpr hA

def patchGeometricSchwartzTest {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (A : (Fin n → ℝ) → ℂ) (R τ : ℝ)
    (hg : ContDiff ℝ ∞ g) (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A) :
    SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  compactSchwartzAmplitude _ (patchGeometricTest_smooth g A R τ hg hA)
    (patchGeometricTest_compact g A R τ hcA)

/-- Pointwise high-frequency estimate with a single threshold for all
shell frequencies and the exact Fourier convention. -/
theorem patchGeometricTest_fourier_tail {n : ℕ}
    (g : (Fin (n+1) → ℝ) → ℝ) (A : (Fin (n+1) → ℝ) → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    (L : ℝ) (hL : 0 < L)
    (hs : tsupport A ⊆ patchSliceBox (fun _ : Fin (n+1) => Ioo (-L) L))
    (m : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (0:ℝ), ∀ R τ : ℝ, 0 < R → |τ| ≤ 2 →
      ∀ r : EuclideanSpace ℝ (Fin (n+1)), D*R < ‖r‖ →
      ‖(𝓕 (patchGeometricTest g A R τ)) r‖ ≤ C/‖r‖^m := by
  obtain ⟨B,hB,C,hC,h⟩ := smoothPatch_full_coordinate_tail g A hg hgc hA hcA L hL hs m
  let H : ℝ := Real.sqrt (n+1:ℕ)
  have hH : 1 ≤ H := by
    dsimp [H]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hHp : 0 < H := zero_lt_one.trans_le hH
  let D := 2*B*H
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hH)]
  refine ⟨D,hD,C*H^m,by positivity,?_⟩
  intro R τ hR hτ r hr
  let ξ := (2*Real.pi) • patchEuclidCoords (n+1) r
  have hCnorm : ‖patchEuclidCoords (n+1) r‖ ≤ ‖ξ‖ := by
    dsimp [ξ]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.one_le_pi_div_two])
  have hnorm : ‖r‖ ≤ H*‖ξ‖ :=
    (patchEuclidCoords_norm_ge r).trans (mul_le_mul_of_nonneg_left hCnorm hHp.le)
  have hhigh : 2*B*R ≤ ‖ξ‖ := by
    apply le_of_lt
    apply lt_of_mul_lt_mul_left _ hHp.le
    calc
      H*(2*B*R) = D*R := by dsimp [D]; ring
      _ < ‖r‖ := hr
      _ ≤ H*‖ξ‖ := hnorm
  have hrp : 0 < ‖r‖ := (by positivity : 0 < D*R).trans hr
  have hξp : 0 < ‖ξ‖ := (by positivity : 0 < 2*B*R).trans_le hhigh
  have hbound : 1/‖ξ‖ ≤ H/‖r‖ := by
    apply (div_le_div_iff₀ hξp hrp).mpr
    simpa using hnorm
  rw [patchGeometricTest_fourier]
  calc
    _ ≤ C*(1/‖ξ‖)^m := h R τ hR hτ ξ hhigh
    _ ≤ C*(H/‖r‖)^m := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hbound _) hC
    _ = _ := by rw [div_pow,mul_div_assoc]

/-- Integrated tail for the actual Euclidean compact test and arbitrary
bounded Fourier factors of the original finite measures. -/
theorem patchGeometricTest_integrated_tail {n : ℕ}
    (g : (Fin (n+1) → ℝ) → ℝ) (A : (Fin (n+1) → ℝ) → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    (L : ℝ) (hL : 0 < L)
    (hs : tsupport A ⊆ patchSliceBox (fun _ : Fin (n+1) => Ioo (-L) L))
    (j : ℕ) (hj : 0 < j) :
    ∃ D ≥ (1:ℝ), ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ R τ M N : ℝ, 0 < R → |τ| ≤ 2 →
      0 ≤ M → 0 ≤ N → ∀ F G : EuclideanSpace ℝ (Fin (n+1)) → ℂ,
      (∀ r, ‖F r‖ ≤ M) → (∀ r, ‖G r‖ ≤ N) →
      (∫⁻ r in {r | D*R < ‖r‖}, ENNReal.ofReal
        ‖(𝓕 (patchGeometricTest g A R τ)) r * F r * G r‖) ≤
      C*ENNReal.ofReal (M*N/R^j) := by
  let E := EuclideanSpace ℝ (Fin (n+1))
  obtain ⟨D,hD,B,hB,h⟩ := patchGeometricTest_fourier_tail g A hg hgc hA hcA L hL hs
    (Module.finrank ℝ E+j)
  obtain ⟨C,hC,hC'⟩ := smoothPatch_frequency_tail_power (volume : Measure E) j hj
  refine ⟨D,hD,C*ENNReal.ofReal B,ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top,?_⟩
  intro R τ M N hR hτ hM hN F G hF hG
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hh := hC' (D*R) B M N (mul_pos hDp hR) hB hM hN
    (𝓕 (patchGeometricTest g A R τ)) F G (h R τ hR hτ) hF hG
  apply hh.trans
  have hd : R^j ≤ (D*R)^j := pow_le_pow_left₀ hR.le (le_mul_of_one_le_left hR.le hD) _
  have he : B*M*N/(D*R)^j ≤ B*(M*N/R^j) := by
    calc
      _ ≤ B*M*N/R^j := div_le_div_of_nonneg_left (by positivity : 0 ≤ B*M*N) (by positivity : 0 < R^j) hd
      _ = _ := by ring
  rw [mul_assoc C, ← ENNReal.ofReal_mul hB]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (by simpa [mul_assoc] using he)) _

end
end Falconer
