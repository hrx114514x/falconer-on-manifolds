import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Differentiation in a parameter over a fixed compact spatial domain. -/

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff

namespace Falconer
set_option linter.unusedSectionVars false

universe u
variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Y} [IsLocallyFiniteMeasure μ] {K : Set Y}

theorem hasFDerivAt_compactIntegral_of_continuous_derivative
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : P → Y → W} {df : P → Y → P →L[ℝ] W}
    (hK : IsCompact K)
    (hf : Continuous (Function.uncurry f)) (hdf : Continuous (Function.uncurry df))
    (hd : ∀ p t, HasFDerivAt (fun q => f q t) (df p t) p) (p : P) :
    HasFDerivAt (fun q => ∫ t in K, f q t ∂μ) (∫ t in K, df p t ∂μ) p := by
  have hf' (q : P) : Continuous (f q) := hf.comp (continuous_const.prodMk continuous_id)
  have hdf' : Continuous (df p) := hdf.comp (continuous_const.prodMk continuous_id)
  have hball : IsCompact (closedBall p 1 ×ˢ K) := (isCompact_closedBall _ _).prod hK
  obtain ⟨C, hC⟩ := hball.bddAbove_image hdf.norm.continuousOn
  letI : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ε := 1) (bound := fun _ => C) zero_lt_one
  · exact Eventually.of_forall fun q => (hf' q).aestronglyMeasurable
  · exact (hf' p).continuousOn.integrableOn_compact hK
  · exact hdf'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with t ht q hq
    have hqt : (q,t) ∈ closedBall p 1 ×ˢ K := mem_prod.mpr ⟨ball_subset_closedBall hq, ht⟩
    exact hC (mem_image_of_mem (fun z : P × Y => ‖Function.uncurry df z‖) hqt)
  · exact integrable_const C
  · exact Eventually.of_forall fun t q _ => hd q t

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsLocallyFiniteMeasure ν]
  {S : Set X} {Q : Type u} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [ProperSpace Q]

/-- A jointly (C^n) integrand integrated on one fixed compact set
produces a (C^n) function of the parameter. -/
theorem contDiff_compactIntegral (hS : IsCompact S) (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {f : Q → X → W}, ContDiff ℝ n (Function.uncurry f) →
        ContDiff ℝ n (fun p => ∫ x in S, f p x ∂ν) := by
  induction n with
  | zero =>
    intro W _ _ _ f hf
    exact contDiff_zero.mpr (continuous_parametric_integral_of_continuous hf.continuous hS)
  | succ n ih =>
    intro W _ _ _ f hf
    let D : ((Q × X) →L[ℝ] W) →L[ℝ] (Q →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ Q (Q × X) W).flip (ContinuousLinearMap.inl ℝ Q X)
    let df (q : Q) (x : X) : Q →L[ℝ] W := D (fderiv ℝ (Function.uncurry f) (q,x))
    have hf' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry f) := by exact_mod_cast hf
    obtain ⟨hdiff, _, hs⟩ := contDiff_succ_iff_fderiv.mp hf'
    have hdf : ContDiff ℝ n (Function.uncurry df) := D.contDiff.comp hs
    have hd (q : Q) (x : X) : HasFDerivAt (fun r => f r x) (df q x) q := by
      have hpair : HasFDerivAt (fun r : Q => (r,x)) (ContinuousLinearMap.inl ℝ Q X) q :=
        hasFDerivAt_prodMk_left q x
      exact (hdiff (q,x)).hasFDerivAt.comp q hpair
    have h (q : Q) : HasFDerivAt (fun r => ∫ x in S, f r x ∂ν)
        (∫ x in S, df q x ∂ν) q :=
      hasFDerivAt_compactIntegral_of_continuous_derivative hS hf.continuous hdf.continuous hd q
    have heq : fderiv ℝ (fun q => ∫ x in S, f q x ∂ν) =
        (fun q => ∫ x in S, df q x ∂ν) := funext fun q => (h q).fderiv
    have hh : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun q => ∫ x in S, f q x ∂ν) := by
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun q => (h q).differentiableAt, by simp, ?_⟩
      rw [heq]
      exact ih hdf
    exact_mod_cast hh

/-- Every parameter derivative of a jointly smooth family on a fixed
compact domain can be taken under the integral. -/
theorem iteratedFDeriv_compactIntegral (hS : IsCompact S) (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {f : Q → X → W}, ContDiff ℝ n (Function.uncurry f) → ∀ q,
      iteratedFDeriv ℝ n (fun p => ∫ x in S, f p x ∂ν) q =
        ∫ x in S, iteratedFDeriv ℝ n (fun p => f p x) q ∂ν := by
  induction n with
  | zero =>
    intro W _ _ _ f _ q
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ Q W).symm.toLinearIsometry.integral_comp_comm
      (μ := ν.restrict S) (f q)).symm
  | succ n ih =>
    intro W _ _ _ f hf q
    let D : ((Q × X) →L[ℝ] W) →L[ℝ] (Q →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ Q (Q × X) W).flip (ContinuousLinearMap.inl ℝ Q X)
    let df (p : Q) (x : X) := D (fderiv ℝ (Function.uncurry f) (p,x))
    have hf' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry f) := by exact_mod_cast hf
    obtain ⟨hdiff, _, hs⟩ := contDiff_succ_iff_fderiv.mp hf'
    have hdf : ContDiff ℝ n (Function.uncurry df) := D.contDiff.comp hs
    have hd (p : Q) (x : X) : HasFDerivAt (fun r => f r x) (df p x) p := by
      have hp : HasFDerivAt (fun r : Q => (r,x)) (ContinuousLinearMap.inl ℝ Q X) p :=
        hasFDerivAt_prodMk_left p x
      exact (hdiff (p,x)).hasFDerivAt.comp p hp
    have hI : fderiv ℝ (fun p => ∫ x in S, f p x ∂ν) =
        (fun p => ∫ x in S, df p x ∂ν) :=
      funext fun p =>
        (hasFDerivAt_compactIntegral_of_continuous_derivative
          hS hf.continuous hdf.continuous hd p).fderiv
    have hslice (x : X) : (fun p => fderiv ℝ (fun r => f r x) p) = fun p => df p x :=
      funext fun p => (hd p x).fderiv
    simp_rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hI, hslice, ih hdf q]
    exact ((continuousMultilinearCurryRightEquiv' ℝ n Q W).symm.toLinearIsometry.integral_comp_comm
      (μ := ν.restrict S) (fun x => iteratedFDeriv ℝ n (fun p => df p x) q)).symm

end Falconer
