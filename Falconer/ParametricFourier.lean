import Mathlib.Analysis.InnerProductSpace.Calculus
import Falconer.CompactParametricIntegral
import Falconer.FourierSeparation

/-! Fixed compact spatial support permits angular differentiation through
the Fourier coefficient. The Fourier character does not depend on angle. -/

open Set MeasureTheory
open scoped FourierTransform RealInnerProductSpace ContDiff SchwartzMap

namespace Falconer
set_option linter.unusedSectionVars false

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem continuous_frequencyCharacter (ξ : V) :
    Continuous (fun x : V => endpointChar x (-ξ)) := by
  unfold endpointChar
  fun_prop

private theorem contDiff_frequencyCharacter (ξ : V) (n : ℕ) :
    ContDiff ℝ n (fun x : V => endpointChar x (-ξ)) := by
  have hi : ContDiff ℝ n (fun x : V => ⟪x, -ξ⟫) :=
    contDiff_id.inner ℝ contDiff_const
  have hc : ContDiff ℝ n (fun x : V => ((2 * Real.pi * ⟪x, -ξ⟫ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi)
  exact (hc.mul contDiff_const).cexp

private theorem fourier_eq_compactIntegral {f : V → ℂ} {K : Set V} (ξ : V)
    (hs : ∀ x ∉ K, f x = 0) :
    (𝓕 f) ξ = ∫ x in K, endpointChar x (-ξ) • f x := by
  have h : ∀ x ∉ K, endpointChar x (-ξ) • f x = 0 := by
    intro x hx
    rw [hs x hx, smul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h, Real.fourierIntegral_eq']
  simp only [endpointChar, inner_neg_right, mul_neg, neg_mul]

theorem contDiff_fourier_compact_family {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (n : ℕ) (hf : ContDiff ℝ n (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) (ξ : V) :
    ContDiff ℝ n (fun p => (𝓕 (f p)) ξ) := by
  simp_rw [fourier_eq_compactIntegral ξ (hs _)]
  apply contDiff_compactIntegral hK n
  have hc : ContDiff ℝ n (fun x : P × V => endpointChar x.2 (-ξ)) :=
    (contDiff_frequencyCharacter ξ n).comp contDiff_snd
  exact hc.mul hf

/-- Angular derivative in any chosen direction equals the Fourier transform
of the spatial coefficient differentiated in that direction. -/
theorem fderiv_fourier_compact_family_apply {f : P → V → ℂ}
    {df : P → V → P →L[ℝ] ℂ} {K : Set V}
    (hK : IsCompact K) (hf : Continuous (Function.uncurry f))
    (hdf : Continuous (Function.uncurry df))
    (hd : ∀ p x, HasFDerivAt (fun q => f q x) (df p x) p)
    (hs : ∀ p x, x ∉ K → f p x = 0)
    (ξ : V) (p v : P) :
    fderiv ℝ (fun q => (𝓕 (f q)) ξ) p v = (𝓕 (fun x => df p x v)) ξ := by
  let g (q : P) (x : V) := endpointChar x (-ξ) • f q x
  let dg (q : P) (x : V) := endpointChar x (-ξ) • df q x
  have hχ := (continuous_frequencyCharacter ξ).comp (continuous_snd : Continuous (Prod.snd : P × V → V))
  have hG := hasFDerivAt_compactIntegral_of_continuous_derivative (μ := volume) hK
    (f := g) (df := dg) (hχ.smul hf) (hχ.smul hdf)
    (fun q x => (hd q x).const_smul (endpointChar x (-ξ))) p
  have hd0 (x : V) (hx : x ∉ K) : df p x = 0 := by
    have hf0 : (fun q : P => f q x) = fun _ => 0 := funext fun q => hs q x hx
    have h := hd p x
    rw [hf0] at h
    exact h.unique (hasFDerivAt_const (0 : ℂ) p)
  have hi : Integrable (dg p) (volume.restrict K) :=
    ((hχ.smul hdf).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  simp_rw [fourier_eq_compactIntegral ξ (hs _)]
  rw [hG.fderiv, ContinuousLinearMap.integral_apply hi,
    fourier_eq_compactIntegral ξ (fun x hx => by simp [hd0 x hx])]
  rfl

set_option maxHeartbeats 1000000 in
/-- The full finite-order parameter jet commutes with spatial Fourier
transformation. No differentiation of the frequency character is needed. -/
theorem iteratedFDeriv_fourier_compact_family_apply {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (n : ℕ) (hf : ContDiff ℝ n (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) (ξ : V) (p : P) (m : Fin n → P) :
    iteratedFDeriv ℝ n (fun q => (𝓕 (f q)) ξ) p m =
      (𝓕 (fun x => iteratedFDeriv ℝ n (fun q => f q x) p m)) ξ := by
  let g (q : P) (x : V) := endpointChar x (-ξ) • f q x
  have hc : ContDiff ℝ n (fun x : P × V => endpointChar x.2 (-ξ)) :=
    (contDiff_frequencyCharacter ξ n).comp contDiff_snd
  have hg : ContDiff ℝ n (Function.uncurry g) := hc.mul hf
  have hslice (x : V) : ContDiff ℝ n (fun q => f q x) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  let L := ContinuousLinearMap.inl ℝ P V
  let R : (ContinuousMultilinearMap ℝ (fun _ : Fin n => P × V) ℂ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin n => P) ℂ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)
  have heq (x : V) : iteratedFDeriv ℝ n (fun q => g q x) p =
      R (iteratedFDeriv ℝ n (Function.uncurry g) (p,x)) := by
    let G (z : P × V) := Function.uncurry g ((0,x) + z)
    have hG : ContDiff ℝ n G := hg.comp (contDiff_const.add contDiff_id :
      ContDiff ℝ n (fun z : P × V => (0,x) + z))
    have h : (fun q => g q x) = G ∘ L := by funext q; simp [G, L, Function.comp_def]
    rw [h, L.iteratedFDeriv_comp_right hG p le_rfl]
    change (iteratedFDeriv ℝ n ((Function.uncurry g) ∘ (fun z : P × V => (0,x) + z)) (L p)
        ).compContinuousLinearMap (fun _ => L) = _
    dsimp only [Function.comp_def]
    rw [iteratedFDeriv_comp_add_left]
    simp only [R, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
  have hj : Integrable (fun x => iteratedFDeriv ℝ n (fun q => g q x) p) (volume.restrict K) := by
    simp_rw [heq]
    have hcont : Continuous (fun x : V =>
        R (iteratedFDeriv ℝ n (Function.uncurry g) (p,x))) :=
      (R.continuous.comp (hg.continuous_iteratedFDeriv le_rfl)).comp
      (continuous_const.prodMk (continuous_id : Continuous (id : V → V)))
    exact hcont.continuousOn.integrableOn_compact hK
  have h0 (x : V) (hx : x ∉ K) : iteratedFDeriv ℝ n (fun q => f q x) p m = 0 := by
    have he : (fun q => f q x) = fun _ => 0 := funext fun q => hs q x hx
    rw [he]
    cases n with
    | zero => exact iteratedFDeriv_zero_apply m
    | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]; rfl
  have hrep : (fun q => (𝓕 (f q)) ξ) = fun q => ∫ x in K, g q x :=
    funext fun q => fourier_eq_compactIntegral ξ (hs q)
  rw [hrep, iteratedFDeriv_compactIntegral hK n hg, ContinuousMultilinearMap.integral_apply hj,
    fourier_eq_compactIntegral ξ h0]
  apply integral_congr_ae
  filter_upwards [] with x
  change iteratedFDeriv ℝ n (fun q => endpointChar x (-ξ) • f q x) p m =
    endpointChar x (-ξ) • iteratedFDeriv ℝ n (fun q => f q x) p m
  rw [iteratedFDeriv_const_smul_apply' (hslice x).contDiffAt]
  rfl

/-- The same positive frequency weight normalizes every angular
derivative. Its independence of the parameter is essential. -/
theorem iteratedFDeriv_separatedCoefficient_apply {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (n : ℕ) (hf : ContDiff ℝ n (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) (ξ : V) (p : P) (m : Fin n → P) :
    iteratedFDeriv ℝ n (fun q => separatedCoefficient (f q) ξ) p m =
      separatedCoefficient (fun x => iteratedFDeriv ℝ n (fun q => f q x) p m) ξ := by
  have h : (fun q => separatedCoefficient (f q) ξ) =
      (fun q => (separationWeight ξ : ℂ)⁻¹ • (𝓕 (f q)) ξ) := by
    funext q
    simp [separatedCoefficient, div_eq_mul_inv, mul_comm]
  rw [h, iteratedFDeriv_const_smul_apply' (contDiff_fourier_compact_family hK n hf hs ξ).contDiffAt]
  change (separationWeight ξ : ℂ)⁻¹ * iteratedFDeriv ℝ n (fun q => (𝓕 (f q)) ξ) p m = _
  rw [iteratedFDeriv_fourier_compact_family_apply hK n hf hs]
  simp [separatedCoefficient, div_eq_mul_inv, mul_comm]

/-- A Schwartz representative of the original differentiated spatial
coefficient gives a frequency-uniform derivative budget. -/
theorem norm_iteratedFDeriv_separatedCoefficient_le {f : P → V → ℂ} {K : Set V}
    (hK : IsCompact K) (n : ℕ) (hf : ContDiff ℝ n (Function.uncurry f))
    (hs : ∀ p x, x ∉ K → f p x = 0) (p : P) (m : Fin n → P)
    (A : 𝓢(V, ℂ)) (hA : ∀ x, A x = iteratedFDeriv ℝ n (fun q => f q x) p m)
    (ξ : V) :
    let l := Module.finrank ℝ V + 1
    ‖iteratedFDeriv ℝ n (fun q => separatedCoefficient (f q) ξ) p m‖ ≤
      2 ^ l * ((∫ x : V, ‖A x‖) +
        2 ^ l * ∑ j ∈ Finset.range (l + 1), ∫ x : V, ‖iteratedFDeriv ℝ j A x‖) := by
  dsimp only
  rw [iteratedFDeriv_separatedCoefficient_apply hK n hf hs, ← funext hA]
  exact norm_separatedCoefficient_le A ξ

end Falconer
