import Falconer.SmoothPatchBandTelescoping
import Falconer.SmoothPatchBandBernstein
import Falconer.SmoothPatchBesovTranslation
import Falconer.SmoothPatchFixedBandDecay

/-! Actual dyadic bands of the original positive measure yield a
nonnegative integrable density, a positive L¹ translation modulus
(the Besov (B^\theta_{1,\infty}) condition for (0<\theta<1)), and
pointwise power Fourier decay. Only the numerical band-size estimates
remain as input, not a density or a Bernstein assumption. -/
open Set MeasureTheory Filter
open scoped ENNReal FourierTransform InnerProductSpace
namespace Falconer
noncomputable section

theorem patchBandPiece_outer (n : ℕ) (r : ℝ) (hr : 2*(2:ℝ)^n < |r|) :
    (𝓕 (patchBandPiece n : SchwartzMap ℝ ℂ)) r = 0 := by
  cases n with
  | zero =>
    change (𝓕 (patchBandLow 0 : SchwartzMap ℝ ℂ)) r = 0
    apply patchBandLow_fourier_zero
    simp only [Real.norm_eq_abs]
    norm_num at hr ⊢
    exact hr.le
  | succ n =>
    by_contra hn
    have hp := patchBandPiece_fourier_support n (E := ℝ) (show r ∈ Function.support
      (𝓕 (patchBandPiece (n+1) : SchwartzMap ℝ ℂ)) from hn)
    change (2:ℝ)^n < ‖r‖ ∧ ‖r‖ < 2^(n+2) at hp
    rw [Real.norm_eq_abs] at hp
    rw [show 2*(2:ℝ)^(n+1) = (2:ℝ)^(n+2) by rw [pow_succ]; ring] at hr
    exact (not_lt_of_ge hr.le) hp.2

theorem patchBandL1_bernstein_uniform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ B ≥ (0:ℝ), ∀ n : ℕ, ∀ h : ℝ,
      ‖patchTranslateDiff h (patchBandL1 μ n)‖ ≤
      (|h| *(2:ℝ)^n*B)*‖patchBandL1 μ n‖ := by
  obtain ⟨B,hB,H⟩ := patchBand_bernstein_uniform 2 (by norm_num)
  refine ⟨B,hB,?_⟩
  intro n h
  rw [patchBandL1_norm,patchTranslateDiff_norm]
  have hh := H ((2:ℝ)^n) (by positivity) μ (patchBandPiece n) (patchBandPiece_outer n) h
  have he : (∫ x, ‖(patchBandL1 μ n) x - (patchBandL1 μ n) (x+h)‖) =
      ∫ x, ‖patchBandDensity μ (patchBandPiece n) (x+h) -
        patchBandDensity μ (patchBandPiece n) x‖ := by
    apply integral_congr_ae
    have hshift := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq_comp
      (patchBandL1_coe μ n)
    filter_upwards [patchBandL1_coe μ n, hshift] with x hx hx'
    change (patchBandL1 μ n) (x+h) = patchBandDensity μ (patchBandPiece n) (x+h) at hx'
    rw [hx,hx',norm_sub_rev]
  rw [he]
  exact hh

theorem patchBand_actual_besov_of_size (μ : Measure ℝ) [IsFiniteMeasure μ]
    (A c θ : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hθ : 0 < θ) (hθ' : θ < 1) (hθc : θ < c)
    (hsize : ∀ n, ‖patchBandL1 μ n‖ ≤ A*((2:ℝ)^(-c))^n) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧
        (∀ h : ℝ, (∫ x, |f (x+h)-f x|) ≤ D* |h|^θ) ∧
        (∀ r : ℝ, ‖spatialMeasureFourier μ r‖ ≤ C*(1+|r|)^(-θ)) := by
  obtain ⟨B,hB,H⟩ := patchBandL1_bernstein_uniform μ
  have hd (h : ℝ) (n : ℕ) : ‖patchTranslateDiff h (patchBandL1 μ n)‖ ≤
      ((B*A)* |h|)*((2:ℝ)^(1-c))^n := by
    refine (H n h).trans ?_
    calc
      _ ≤ (|h| *(2:ℝ)^n*B)*(A*((2:ℝ)^(-c))^n) :=
        mul_le_mul_of_nonneg_left (hsize n) (by positivity)
      _ = _ := by
        rw [show 1-c = 1+(-c) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),
          Real.rpow_one,mul_pow]
        ring
  obtain ⟨_,D,hD,hmod⟩ := patchTranslate_dyadic_modulus (patchBandL1 μ) A (B*A) c θ
    hA (by positivity) hc hθ hθ'.le hθc hsize hd
  let u : PatchL1 := ∑' n, patchBandL1 μ n
  have hsum : Summable (fun n => ‖patchBandL1 μ n‖) := Summable.of_nonneg_of_le
    (fun n => norm_nonneg _) hsize
    ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left A)
  obtain ⟨g,hgm,hgi,hgae,hμ⟩ := patchBandL1_sum_measure μ hsum
  let f := fun x => max (g x) 0
  have hfm : Measurable f := hgm.max measurable_const
  have hfi : Integrable f := by
    apply hgi.norm.mono' hfm.aestronglyMeasurable
    filter_upwards [] with x
    dsimp [f]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hu : Integrable (u : ℝ → ℂ) := memLp_one_iff_integrable.mp (Lp.memLp u)
  obtain ⟨C,hC,hdec⟩ := patchL1_fourier_decay u D θ hD hθ hmod
  refine ⟨f,hfm,hfi,fun _ => le_max_right _ _,?_,D,C,hD,hC,?_,?_⟩
  · rw [hμ]
    congr 1
    funext x
    dsimp [f]
    by_cases hx : 0 ≤ g x
    · rw [max_eq_left hx]
    · rw [max_eq_right (le_of_not_ge hx),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx),
        ENNReal.ofReal_zero]
  · intro h
    have hshift := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq_comp hgae
    have hbound : ∫ x, |f (x+h)-f x| ≤ ∫ x, ‖u x-u (x+h)‖ := by
      apply integral_mono_ae (((hfi.comp_add_right h).sub hfi).abs)
        ((hu.sub (hu.comp_add_right h)).norm)
      filter_upwards [hgae,hshift] with x hx hx'
      change g (x+h) = (u (x+h)).re at hx'
      change g x = (u x).re at hx
      dsimp [f]
      rw [hx,hx']
      exact (abs_max_sub_max_le_abs _ _ _).trans (by
        rw [← Complex.sub_re,norm_sub_rev]
        exact Complex.abs_re_le_norm _)
    exact hbound.trans (by rw [← patchTranslateDiff_norm]; exact hmod h)
  · intro r
    have hφ : Continuous (fun x : ℝ => spatialFourierChar x r) := by
      unfold spatialFourierChar
      fun_prop
    have ht := patchBandL1_sum_test μ hsum (fun x => spatialFourierChar x r)
      hφ 1 (fun x => by rw [spatialFourierChar_norm])
    have hEq : (𝓕 (u : ℝ → ℂ)) r = spatialMeasureFourier μ r := by
      rw [Real.fourierIntegral_eq']
      unfold spatialMeasureFourier
      rw [← ht]
      apply integral_congr_ae
      filter_upwards [] with x
      simp [spatialFourierChar,mul_comm,u]
    rw [← hEq]
    exact hdec r


/-- Fixed compact positive target law with power-small TV errors and
positive annular squared Fourier bounds for possibly noncompact
positive approximants. This is the fixed-law BIY endpoint with some
strictly positive (possibly smaller) Besov exponent. -/
theorem patchBand_fixed_law_besov
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ n, IsFiniteMeasure (ν n)]
    (a b A B e γ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < e) (hγ : 0 < γ)
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b)
    (hTV : ∀ n : ℕ, (μ.toSignedMeasure-(ν (n+1)).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hShell : ∀ n : ℕ, let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier (ν (n+1)) r‖^2)) ≤
      ENNReal.ofReal (B*R^(-γ))) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
        μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧
          (∀ h : ℝ, (∫ x, |f (x+h)-f x|) ≤ D*|h|^θ) ∧
          (∀ r : ℝ, ‖spatialMeasureFourier μ r‖ ≤ C*(1+|r|)^(-θ)) := by
  let c := min e (min (γ/2) 1)
  have hc : 0 < c := lt_min he (lt_min (by linarith) zero_lt_one)
  have hce : c ≤ e := min_le_left _ _
  have hcγ : c ≤ γ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M,hM,hsize,_,_⟩ := patchBand_fixed_l1_geometric μ ν a b A B e γ c 1
    hA hB hc hce hcγ (by simpa using hc1) hμ hTV hShell
  refine ⟨c/2,by linarith,by linarith,?_⟩
  exact patchBand_actual_besov_of_size μ M c (c/2) hM hc (by linarith) (by linarith)
    (by linarith) hsize


/-- In the charged branch the finite original distance law itself is
the approximant, so no TV approximation is lost. -/
theorem patchBand_besov_of_positive_shell
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b B γ : ℝ)
    (hB : 0 ≤ B) (hγ : 0 < γ)
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b)
    (hShell : ∀ n : ℕ, let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2)) ≤
      ENNReal.ofReal (B*R^(-γ))) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
        μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧
          (∀ h : ℝ, (∫ x, |f (x+h)-f x|) ≤ D*|h|^θ) ∧
          (∀ r : ℝ, ‖spatialMeasureFourier μ r‖ ≤ C*(1+|r|)^(-θ)) := by
  exact patchBand_fixed_law_besov μ (fun _ => μ) a b 0 B 1 γ (by norm_num) hB
    (by norm_num) hγ hμ (by intro n; simp [SignedMeasure.totalVariation_zero]) hShell

end
end Falconer
