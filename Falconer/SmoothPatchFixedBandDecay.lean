import Falconer.SmoothPatchBandNorm
import Falconer.SmoothPatchBandTelescoping
import Falconer.SmoothPatchBandVariation

/-! Fixed dyadic bands, from actual finite positive approximants of a
compact target measure and a positive-frequency shell estimate. -/
open Set MeasureTheory
open scoped ENNReal FourierTransform
namespace Falconer
noncomputable section

def patchBandHalfBase : SchwartzMap ℝ ℂ :=
  Classical.choose (smoothPatch_exists_scaled_kernel (patchBandBase : SchwartzMap ℝ ℂ)
    (1/2:ℝ) (by norm_num))

def patchBandFixedBase : SchwartzMap ℝ ℂ :=
  patchBandBase - patchBandHalfBase

theorem patchBandHalfBase_apply (x : ℝ) :
    patchBandHalfBase x = (1/2:ℝ) • (patchBandBase : SchwartzMap ℝ ℂ) ((1/2:ℝ)*x) := by
  have h := (Classical.choose_spec (smoothPatch_exists_scaled_kernel
    (patchBandBase : SchwartzMap ℝ ℂ) (1/2:ℝ) (by norm_num))).1 x
  simpa [patchBandHalfBase,Module.finrank_self,Complex.real_smul,smul_eq_mul] using h

theorem patchBandPiece_fixed_scale (n : ℕ) (x : ℝ) :
    patchBandPiece (n+1) x = ((2:ℝ)^(n+1)) •
      patchBandFixedBase (((2:ℝ)^(n+1))*x) := by
  change (patchBandLow (n+1) : SchwartzMap ℝ ℂ) x - patchBandLow n x = _
  rw [patchBandLow_apply,patchBandLow_apply]
  simp only [Module.finrank_self,pow_one,smul_eq_mul,patchBandFixedBase,SchwartzMap.sub_apply,
    patchBandHalfBase_apply,Complex.real_smul]
  rw [show (1/2:ℝ)*((2:ℝ)^(n+1)*x) = (2:ℝ)^n*x by rw [pow_succ]; ring]
  push_cast
  rw [pow_succ]
  ring

theorem patchBandDensity_fixed_scale (μ : Measure ℝ) (n : ℕ) (x : ℝ) :
    patchBandDensity μ (patchBandPiece (n+1)) x =
      smoothPatchBandDensity μ patchBandFixedBase ((2:ℝ)^(n+1)) x := by
  simp_rw [patchBandDensity,patchBandPiece_fixed_scale,smoothPatchBandDensity]

theorem patchBandSymbol_real_norm_le (r : ℝ) :
    ‖patchBandSymbol r‖ ≤ 1 := by
  rw [patchBandSymbol,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (patchBandBump (E := ℝ)).nonneg]
  exact (patchBandBump (E := ℝ)).le_one

theorem patchBandPiece_real_norm_le (n : ℕ) (r : ℝ) :
    ‖𝓕 (patchBandPiece (n+1) : SchwartzMap ℝ ℂ) r‖ ≤ 2 := by
  rw [patchBandPiece_fourier_succ]
  exact (norm_sub_le _ _).trans (by
    linarith [patchBandSymbol_real_norm_le (((2:ℝ)^(n+1))⁻¹ • r),
      patchBandSymbol_real_norm_le (((2:ℝ)^n)⁻¹ • r)])

def patchBandAnnulus (R : ℝ) : Set ℝ := Icc (R/2) (2*R) ∪ Icc (-2*R) (-R/2)

theorem patchBandAnnulus_closed (R : ℝ) : IsClosed (patchBandAnnulus R) :=
  isClosed_Icc.union isClosed_Icc

theorem patchBandAnnulus_compact (R : ℝ) : IsCompact (patchBandAnnulus R) :=
  isCompact_Icc.union isCompact_Icc

theorem patchBandPiece_zero_off_annulus (n : ℕ) (r : ℝ)
    (hr : r ∉ patchBandAnnulus ((2:ℝ)^(n+1))) :
    𝓕 (patchBandPiece (n+1) : SchwartzMap ℝ ℂ) r = 0 := by
  by_contra h
  obtain ⟨hl,hu⟩ := patchBandPiece_fourier_support (E := ℝ) n h
  have hr' : ((2:ℝ)^(n+1))/2 ≤ |r| ∧ |r| ≤ 2*((2:ℝ)^(n+1)) := by
    rw [Real.norm_eq_abs] at hl hu
    constructor
    · rw [pow_succ]
      linarith
    · rw [show n+2 = (n+1)+1 by omega,pow_succ] at hu
      linarith
  apply hr
  simp only [patchBandAnnulus,mem_union,mem_Icc]
  by_cases hs : 0 ≤ r
  · rw [abs_of_nonneg hs] at hr'
    exact Or.inl hr'
  · rw [abs_of_neg (lt_of_not_ge hs)] at hr'
    exact Or.inr ⟨by linarith [hr'.2],by linarith [hr'.1]⟩

theorem patchBand_annulus_energy (μ : Measure ℝ) (R : ℝ) :
    (∫⁻ r in patchBandAnnulus R, ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2)) ≤
      2 * (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2)) := by
  let f := fun r : ℝ => ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2)
  let P : Set ℝ := Icc (R/2) (2*R)
  let N : Set ℝ := Icc (-2*R) (-R/2)
  have he : ∀ r, f (-r) = f r := by
    intro r
    dsimp [f]
    rw [smoothPatch_measureFourier_neg]
    simp
  have hneg : (∫⁻ r in N, f r) = ∫⁻ r in P, f r := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_neg : MeasurableEmbedding (fun x : ℝ => -x)) f N
    have hpre : (fun x : ℝ => -x) ⁻¹' N = P := by
      ext x
      simp only [N,P,mem_preimage,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [hpre] at h
    simpa only [he] using h.symm
  change (∫⁻ r in P ∪ N, f r) ≤ 2 * ∫⁻ r in P, f r
  exact (lintegral_union_le f P N).trans_eq (by rw [hneg,two_mul])

theorem patchBand_density_positive_shell
    (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    let R := (2:ℝ)^(n+1)
    (∫⁻ x, ENNReal.ofReal (‖patchBandDensity μ (patchBandPiece (n+1)) x‖^2)) ≤
      8 * (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2)) := by
  dsimp only
  let R := (2:ℝ)^(n+1)
  let S := patchBandAnnulus R
  have hS := (patchBandAnnulus_closed R).measurableSet
  have hi := patchBand_shell_energy_integrable μ S (patchBandAnnulus_compact R).measure_lt_top
  have h := patchBand_density_sq_le_shell μ (patchBandPiece (n+1)) S hS 2 (by norm_num)
    (patchBandPiece_real_norm_le n) (patchBandPiece_zero_off_annulus n) hi
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_eq_lintegral_ofReal (patchBand_density_sq_integrable μ _)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at h'
  norm_num only [ENNReal.ofReal_ofNat,show (2:ℝ)^2 = 4 by norm_num] at h'
  exact h'.trans ((mul_le_mul_left' (patchBand_annulus_energy μ R) 4).trans_eq (by ring))

/-- Actual fixed signed dyadic bands of the target have a geometric
L¹ bound. All approximants may have support outside the original compact
interval. The TV estimate is paid before the L² estimate, not inside it. -/
theorem patchBand_fixed_l1_decay
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ n, IsFiniteMeasure (ν n)]
    (a b A B e γ δ : ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδe : δ ≤ e) (hδγ : δ ≤ γ/2) (hδm : δ ≤ (m:ℝ))
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b)
    (hTV : ∀ n : ℕ, (μ.toSignedMeasure-(ν (n+1)).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hShell : ∀ n : ℕ, let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier (ν (n+1)) r‖^2)) ≤
      ENNReal.ofReal (B*R^(-γ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖patchBandL1 μ n‖ ≤ C*((2:ℝ)^n)^(-δ) := by
  let K := patchBandFixedBase
  let D := A*(∫ u : ℝ, ‖K u‖) + (max 0 (b+1-(a-1)))^(1/2:ℝ)*(8*B)^(1/2:ℝ) +
    (∫ u : ℝ, ‖u‖^m*‖K u‖)*μ.real univ
  have hK1 : 0 ≤ ∫ u : ℝ, ‖K u‖ := integral_nonneg fun _ => norm_nonneg _
  have hKm : 0 ≤ ∫ u : ℝ, ‖u‖^m*‖K u‖ := integral_nonneg fun _ => by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := D + ‖patchBandL1 μ 0‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun n => ?_⟩
  cases n with
  | zero =>
    simp only [pow_zero,Real.one_rpow,mul_one]
    dsimp [C]
    linarith
  | succ n =>
    let R := (2:ℝ)^(n+1)
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))
    have hRp : 0 < R := zero_lt_one.trans_le hR
    have hl2 : (∫⁻ x, ENNReal.ofReal (‖smoothPatchBandDensity (ν (n+1)) K R x‖^2)) ≤
        ENNReal.ofReal ((8*B)*R^(-γ)) := by
      simp_rw [show smoothPatchBandDensity (ν (n+1)) K R =
        patchBandDensity (ν (n+1)) (patchBandPiece (n+1)) from
          (funext (patchBandDensity_fixed_scale (ν (n+1)) n)).symm]
      refine (patchBand_density_positive_shell (ν (n+1)) n).trans ?_
      have hh := mul_le_mul_left' (hShell n) (8:ℝ≥0∞)
      refine hh.trans_eq ?_
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8:ℝ))]
      congr 1
      ring
    have h := smoothPatch_band_decay μ (ν (n+1)) K R hR m a b hμ A (8*B) e γ δ
      hA (by positivity) hδe hδγ hδm (hTV n) hl2
    change _ ≤ ENNReal.ofReal (D*R^(-δ)) at h
    simp_rw [show smoothPatchBandDensity μ K R = patchBandDensity μ (patchBandPiece (n+1))
      from (funext (patchBandDensity_fixed_scale μ n)).symm] at h
    rw [← ofReal_integral_eq_lintegral_ofReal
      (patchBand_density_integrable μ (patchBandPiece (n+1))).norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _), ← patchBandL1_norm] at h
    have hn := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ D*R^(-δ))).mp h
    exact hn.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; exact le_add_of_nonneg_right (norm_nonneg _)) (by positivity))

theorem patchBand_fixed_l1_geometric
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ n, IsFiniteMeasure (ν n)]
    (a b A B e γ δ : ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hδe : δ ≤ e) (hδγ : δ ≤ γ/2) (hδm : δ ≤ (m:ℝ))
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b)
    (hTV : ∀ n : ℕ, (μ.toSignedMeasure-(ν (n+1)).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hShell : ∀ n : ℕ, let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier (ν (n+1)) r‖^2)) ≤
      ENNReal.ofReal (B*R^(-γ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, ‖patchBandL1 μ n‖ ≤ C*((2:ℝ)^(-δ))^n) ∧
      Summable (fun n => ‖patchBandL1 μ n‖) ∧
      (∀ r : ℝ, 1 ≤ ‖r‖ → ‖spatialMeasureFourier μ r‖ ≤ 2*C*(‖r‖/2)^(-δ)) := by
  obtain ⟨C,hC,h⟩ := patchBand_fixed_l1_decay μ ν a b A B e γ δ m hA hB hδe hδγ hδm hμ hTV hShell
  have hb (n : ℕ) : ‖patchBandL1 μ n‖ ≤ C*((2:ℝ)^(-δ))^n := by
    convert h n using 1
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
      ← Real.rpow_natCast,← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    ring_nf
  have hs : Summable (fun n : ℕ => C*((2:ℝ)^(-δ))^n) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hδ))).mul_left C
  refine ⟨C,hC,hb,Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs,?_⟩
  exact patchBand_measure_fourier_decay μ C δ hC hδ.le (fun n => by
    rw [← patchBandL1_norm]
    exact h n)

/-- Fixed-target absolute continuity and pointwise Fourier power decay.
A compact target need not itself have any squared-shell estimate. -/
theorem patchBand_fixed_measure_endpoint
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ n, IsFiniteMeasure (ν n)]
    (a b A B e γ : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < e) (hγ : 0 < γ)
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b)
    (hTV : ∀ n : ℕ, (μ.toSignedMeasure-(ν (n+1)).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hShell : ∀ n : ℕ, let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier (ν (n+1)) r‖^2)) ≤
      ENNReal.ofReal (B*R^(-γ))) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      (∀ n : ℕ, ‖patchBandL1 μ n‖ ≤ C*((2:ℝ)^(-δ))^n) ∧
      (∃ g : ℝ → ℝ, Measurable g ∧ Integrable g ∧
        μ = volume.withDensity (fun x => ENNReal.ofReal (g x))) ∧
      (∀ r : ℝ, 1 ≤ ‖r‖ → ‖spatialMeasureFourier μ r‖ ≤ 2*C*(‖r‖/2)^(-δ)) := by
  let δ := min e (min (γ/2) 1)
  have hδ : 0 < δ := lt_min he (lt_min (by linarith) zero_lt_one)
  have hδe : δ ≤ e := min_le_left _ _
  have hδγ : δ ≤ γ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδm : δ ≤ ((1:ℕ):ℝ) := by
    rw [Nat.cast_one]
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,hC,hband,hsum,hfourier⟩ :=
    patchBand_fixed_l1_geometric μ ν a b A B e γ δ 1 hA hB hδ hδe hδγ hδm hμ hTV hShell
  obtain ⟨g,hgm,hgi,_,hg⟩ := patchBandL1_sum_measure μ hsum
  exact ⟨C,δ,hC,hδ,hband,⟨g,hgm,hgi,hg⟩,hfourier⟩

end
end Falconer
