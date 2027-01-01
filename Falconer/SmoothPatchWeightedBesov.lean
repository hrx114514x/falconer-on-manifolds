import Falconer.SmoothPatchBesovTranslation
import Falconer.SchwartzMeasureSmoothing
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual weighted-law endpoint is stable under nonnegative bounded
Lipschitz multiplication, in particular by an extension of the reciprocal
of the original smooth strictly positive weight on the separated interval. -/
open Set MeasureTheory Filter
open scoped ENNReal FourierTransform InnerProductSpace
namespace Falconer
noncomputable section

def patchWeightedDensity (w f : ℝ → ℝ) : ℝ → ℝ := fun x => w x*f x

theorem patchWeighted_integrable (w f : ℝ → ℝ)
    (hw : Measurable w) (hf : Integrable f) (W : ℝ)
    (hwn : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W) :
    Integrable (patchWeightedDensity w f) := by
  apply (hf.norm.const_mul W).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  change ‖w x*f x‖ ≤ W*‖f x‖
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hwn x)]
  exact mul_le_mul_of_nonneg_right (hwB x) (norm_nonneg _)

theorem patchWeighted_integral_bound (w f : ℝ → ℝ)
    (hw : Measurable w) (hf : Integrable f) (W : ℝ)
    (hwn : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W)
    (hfn : ∀ x, 0 ≤ f x) :
    (∫ x, patchWeightedDensity w f x) ≤ W*(∫ x, f x) := by
  rw [← integral_const_mul]
  apply integral_mono (patchWeighted_integrable w f hw hf W hwn hwB) (hf.const_mul W)
  intro x
  exact mul_le_mul_of_nonneg_right (hwB x) (hfn x)

theorem patchWeighted_point_diff (w f : ℝ → ℝ) (W L x h : ℝ)
    (hwn : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W)
    (hwL : ∀ x y, |w x-w y| ≤ L*|x-y|)
    (hfn : ∀ x, 0 ≤ f x) :
    |patchWeightedDensity w f (x+h)-patchWeightedDensity w f x| ≤
      W*|f (x+h)-f x| + L*|h| *f x := by
  have he : patchWeightedDensity w f (x+h)-patchWeightedDensity w f x =
      w (x+h)*(f (x+h)-f x) + (w (x+h)-w x)*f x := by
    unfold patchWeightedDensity
    ring
  rw [he]
  calc
    _ ≤ |w (x+h)*(f (x+h)-f x)| + |(w (x+h)-w x)*f x| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg (hwn _),abs_of_nonneg (hfn _)]
      apply add_le_add (mul_le_mul_of_nonneg_right (hwB _) (abs_nonneg _))
      apply mul_le_mul_of_nonneg_right _ (hfn _)
      simpa using hwL (x+h) x

theorem patchWeighted_translation_modulus (w f : ℝ → ℝ)
    (hw : Measurable w) (hf : Integrable f) (W L D θ : ℝ)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hwn : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W)
    (hwL : ∀ x y, |w x-w y| ≤ L*|x-y|)
    (hfn : ∀ x, 0 ≤ f x)
    (hmod : ∀ h, (∫ x, |f (x+h)-f x|) ≤ D*|h|^θ) :
    ∀ h, (∫ x, |patchWeightedDensity w f (x+h)-patchWeightedDensity w f x|) ≤
      (W*D+(L+2*W)*(∫ x, f x))*|h|^θ := by
  let g := patchWeightedDensity w f
  let M := ∫ x, f x
  have hM : 0 ≤ M := integral_nonneg hfn
  have hgi : Integrable g := patchWeighted_integrable w f hw hf W hwn hwB
  have hgn (x : ℝ) : 0 ≤ g x := mul_nonneg (hwn _) (hfn _)
  intro h
  by_cases hh : |h| ≤ 1
  · have h1 : (∫ x, |g (x+h)-g x|) ≤ W*(∫ x, |f (x+h)-f x|) + L*|h| *M := by
      calc
        _ ≤ ∫ x, W*|f (x+h)-f x| + (L*|h|)*f x :=
          integral_mono (((hgi.comp_add_right h).sub hgi).abs)
            ((((hf.comp_add_right h).sub hf).abs.const_mul W).add (hf.const_mul (L*|h|)))
            (fun x => patchWeighted_point_diff w f W L x h hwn hwB hwL hfn)
        _ = _ := by
          have hi : Integrable (fun x => W*|f (x+h)-f x|) :=
            ((hf.comp_add_right h).sub hf).abs.const_mul W
          rw [integral_add hi (hf.const_mul (L*|h|)), integral_const_mul,
            integral_const_mul]
    have hp : |h| ≤ |h|^θ := Real.self_le_rpow_of_le_one (abs_nonneg _) hh hθ'
    calc
      _ ≤ W*(D*|h|^θ)+L*|h|^θ*M :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hmod h) hW)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hL) hM))
      _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*W) hM)
          (Real.rpow_nonneg (abs_nonneg h) θ)]
  · have h1 : (∫ x, |g (x+h)-g x|) ≤ 2*(∫ x, g x) := by
      calc
        _ ≤ ∫ x, g (x+h)+g x := by
          apply integral_mono (((hgi.comp_add_right h).sub hgi).abs) ((hgi.comp_add_right h).add hgi)
          intro x
          change |g (x+h)-g x| ≤ g (x+h)+g x
          simpa only [Real.norm_eq_abs,abs_of_nonneg (hgn _)] using (norm_sub_le (g (x+h)) (g x))
        _ = _ := by
          rw [integral_add (hgi.comp_add_right h) hgi,integral_add_right_eq_self g h]
          ring
    have hp : 1 ≤ |h|^θ := Real.one_le_rpow (le_of_not_ge hh) hθ.le
    calc
      _ ≤ 2*(W*M) := h1.trans (mul_le_mul_of_nonneg_left
        (patchWeighted_integral_bound w f hw hf W hwn hwB hfn) (by norm_num))
      _ ≤ (2*W*M)*|h|^θ := by
        rw [← mul_one (2*W*M)]
        -- the desired inequality is multiplication by a number at least one
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2*W*M)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) θ)
        nlinarith [mul_nonneg hW hD,mul_nonneg hL hM]

theorem patchWeighted_measure_eq (w f : ℝ → ℝ)
    (hw : Measurable w) (hf : Measurable f) (hwn : ∀ x, 0 ≤ w x) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).withDensity
      (fun x => ENNReal.ofReal (w x)) =
      volume.withDensity (fun x => ENNReal.ofReal (patchWeightedDensity w f x)) := by
  rw [← withDensity_mul _ hf.ennreal_ofReal hw.ennreal_ofReal]
  congr 1
  funext x
  rw [patchWeightedDensity,ENNReal.ofReal_mul (hwn x),Pi.mul_apply,mul_comm]

theorem patchRealDensity_fourier (g : ℝ → ℝ) (hgm : Measurable g) (hgn : ∀ x, 0 ≤ g x) (r : ℝ) :
    spatialMeasureFourier (volume.withDensity (fun x => ENNReal.ofReal (g x))) r =
      𝓕 (fun x => (g x : ℂ)) r := by
  unfold spatialMeasureFourier
  rw [integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (hgn x)]
  simp [spatialFourierChar,Complex.real_smul,smul_eq_mul,mul_comm,real_inner_comm]

theorem patchRealDensity_fourier_decay (g : ℝ → ℝ) (hgm : Measurable g)
    (hgi : Integrable g) (hgn : ∀ x, 0 ≤ g x)
    (D θ : ℝ) (hD : 0 ≤ D) (hθ : 0 < θ)
    (hmod : ∀ h, (∫ x, |g (x+h)-g x|) ≤ D*|h|^θ) :
    ∃ C ≥ (0:ℝ), ∀ r : ℝ,
      ‖spatialMeasureFourier (volume.withDensity (fun x => ENNReal.ofReal (g x))) r‖ ≤
        C*(1+|r|)^(-θ) := by
  let G (x : ℝ) : ℂ := g x
  have hG : Integrable G := Complex.ofRealCLM.integrable_comp hgi
  let hLp : MemLp G 1 volume := memLp_one_iff_integrable.mpr hG
  let u : PatchL1 := hLp.toLp G
  have hu : (u : ℝ → ℂ) =ᵐ[volume] G := MemLp.coeFn_toLp _
  have hmod' (h : ℝ) : ‖patchTranslateDiff h u‖ ≤ D*|h|^θ := by
    rw [patchTranslateDiff_norm]
    have hshift := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae_eq_comp hu
    have he : (∫ x, ‖u x-u (x+h)‖) = ∫ x, |g (x+h)-g x| := by
      apply integral_congr_ae
      filter_upwards [hu,hshift] with x hx hx'
      change u (x+h) = G (x+h) at hx'
      rw [hx,hx',norm_sub_rev]
      change ‖(g (x+h):ℂ)-(g x:ℂ)‖ = _
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rw [he]
    exact hmod h
  obtain ⟨C,hC,hF⟩ := patchL1_fourier_decay u D θ hD hθ hmod'
  refine ⟨C,hC,fun r => ?_⟩
  have he : 𝓕 (u : ℝ → ℂ) r = 𝓕 G r := by
    rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
  rw [patchRealDensity_fourier g hgm hgn,← he]
  exact hF r

theorem patchWeighted_besov (w f : ℝ → ℝ)
    (hw : Measurable w) (hfm : Measurable f) (hf : Integrable f)
    (W L D θ : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hwn : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W)
    (hwL : ∀ x y, |w x-w y| ≤ L*|x-y|)
    (hfn : ∀ x, 0 ≤ f x)
    (hmod : ∀ h, (∫ x, |f (x+h)-f x|) ≤ D*|h|^θ) :
    let g := patchWeightedDensity w f
    Measurable g ∧ Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (volume.withDensity (fun x => ENNReal.ofReal (f x))).withDensity
        (fun x => ENNReal.ofReal (w x)) =
          volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      ∃ D' C : ℝ, 0 ≤ D' ∧ 0 ≤ C ∧
        (∀ h, (∫ x, |g (x+h)-g x|) ≤ D'*|h|^θ) ∧
        (∀ r : ℝ, ‖spatialMeasureFourier (volume.withDensity
          (fun x => ENNReal.ofReal (g x))) r‖ ≤ C*(1+|r|)^(-θ)) := by
  dsimp only
  let g := patchWeightedDensity w f
  have hgm : Measurable g := hw.mul hfm
  have hgi := patchWeighted_integrable w f hw hf W hwn hwB
  have hgn (x : ℝ) : 0 ≤ g x := mul_nonneg (hwn _) (hfn _)
  let D' := W*D+(L+2*W)*(∫ x, f x)
  have hD' : 0 ≤ D' := by
    dsimp [D']
    have hM : 0 ≤ ∫ x : ℝ, f x := integral_nonneg hfn
    positivity
  have hmod' := patchWeighted_translation_modulus w f hw hf W L D θ hW hL hD hθ hθ'
    hwn hwB hwL hfn hmod
  obtain ⟨C,hC,hdec⟩ := patchRealDensity_fourier_decay g hgm hgi hgn D' θ hD' hθ hmod'
  exact ⟨hgm,hgi,hgn,patchWeighted_measure_eq w f hw hfm hwn,D',C,hD',hC,hmod',hdec⟩

/-- If the underlying distance law is supported on a separated interval,
the reciprocal extension is only required to agree there. No agreement
with the reciprocal outside the actual law's support is needed. -/
theorem patchWeighted_recover (μ : Measure ℝ) (S : Set ℝ)
    (hS : ∀ᵐ x ∂μ, x ∈ S) (p w : ℝ → ℝ)
    (hp : Measurable p) (hw : Measurable w)
    (hpn : ∀ x ∈ S, 0 ≤ p x)
    (hrec : ∀ x ∈ S, p x*w x = 1) :
    (μ.withDensity (fun x => ENNReal.ofReal (p x))).withDensity
      (fun x => ENNReal.ofReal (w x)) = μ := by
  rw [← withDensity_mul _ hp.ennreal_ofReal hw.ennreal_ofReal]
  calc
    _ = μ.withDensity (fun _ => 1) := by
      apply withDensity_congr_ae
      filter_upwards [hS] with x hx
      rw [Pi.mul_apply,← ENNReal.ofReal_mul (hpn x hx),hrec x hx,ENNReal.ofReal_one]
    _ = _ := withDensity_one

theorem patchWeighted_reciprocal_endpoint (μ : Measure ℝ) (a b : ℝ)
    (hS : ∀ᵐ x ∂μ, x ∈ Icc a b) (p w f : ℝ → ℝ)
    (hp : Measurable p) (hw : Measurable w)
    (hpn : ∀ x ∈ Icc a b, 0 ≤ p x)
    (hrec : ∀ x ∈ Icc a b, p x*w x = 1)
    (hfm : Measurable f) (hf : Integrable f)
    (hweighted : μ.withDensity (fun x => ENNReal.ofReal (p x)) =
        volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (W L D θ : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hwn : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W)
    (hwL : ∀ x y, |w x-w y| ≤ L*|x-y|)
    (hfn : ∀ x, 0 ≤ f x)
    (hmod : ∀ h, (∫ x, |f (x+h)-f x|) ≤ D*|h|^θ) :
    ∃ g : ℝ → ℝ, Measurable g ∧ Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      ∃ D' C : ℝ, 0 ≤ D' ∧ 0 ≤ C ∧
        (∀ h, (∫ x, |g (x+h)-g x|) ≤ D'*|h|^θ) ∧
        (∀ r : ℝ, ‖spatialMeasureFourier μ r‖ ≤ C*(1+|r|)^(-θ)) := by
  obtain ⟨hgm,hgi,hgn,hEq,D',C,hD',hC,hmod',hdec⟩ :=
    patchWeighted_besov w f hw hfm hf W L D θ hW hL hD hθ hθ' hwn hwB hwL hfn hmod
  have hμ := patchWeighted_recover μ (Icc a b) hS p w hp hw hpn hrec
  rw [hweighted,hEq] at hμ
  refine ⟨patchWeightedDensity w f,hgm,hgi,hgn,hμ.symm,D',C,hD',hC,hmod',?_⟩
  rw [← hμ]
  exact hdec

/-- A signed bounded Lipschitz extension can be made nonnegative by
taking its positive part without increasing its modulus; it retains
every value that was already nonnegative. -/
theorem patchWeighted_positive_extension (w : ℝ → ℝ)
    (hw : Measurable w) (W L : ℝ) (hW : 0 ≤ W)
    (hwB : ∀ x, |w x| ≤ W) (hwL : ∀ x y, |w x-w y| ≤ L*|x-y|) :
    ∃ v : ℝ → ℝ, Measurable v ∧ (∀ x, 0 ≤ v x) ∧ (∀ x, v x ≤ W) ∧
      (∀ x y, |v x-v y| ≤ L*|x-y|) ∧
      (∀ x, 0 ≤ w x → v x = w x) := by
  let v := fun x => max (w x) 0
  refine ⟨v,hw.max measurable_const,fun _ => le_max_right _ _,?_,?_,?_⟩
  · intro x
    exact max_le ((le_abs_self _).trans (hwB x)) hW
  · intro x y
    exact (abs_max_sub_max_le_abs _ _ _).trans (hwL x y)
  · intro x hx
    exact max_eq_left hx

end
end Falconer
