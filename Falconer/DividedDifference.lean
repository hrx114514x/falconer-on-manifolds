import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory
namespace Falconer
set_option linter.unusedSectionVars false
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]

/-- The radial divided difference, defined even at the diagonal. -/
noncomputable def radialDividedDifference (g : X → ℝ → E) (x : X) (r : ℝ) : E :=
  ∫ t in (0:ℝ)..1, g x (t*r)

theorem continuous_radialDividedDifference {g : X → ℝ → E}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun p : X × ℝ => radialDividedDifference g p.1 p.2) := by
  unfold radialDividedDifference
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
  exact hg.comp (continuous_fst.fst.prodMk (continuous_snd.mul continuous_fst.snd))

@[simp] theorem radialDividedDifference_zero (g : X → ℝ → E) (x : X) :
    radialDividedDifference g x 0 = g x 0 := by
  simp [radialDividedDifference]

/-- Exact formula for both signs of the radial parameter, including zero. -/
theorem sub_eq_smul_radialDividedDifference {f g : X → ℝ → E}
    (x : X) (r : ℝ) (hc : Continuous (g x))
    (hd : ∀ s, HasDerivAt (f x) (g x s) s) :
    f x r - f x 0 = r • radialDividedDifference g x r := by
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (z₀ := (0 : ℝ)) (z₁ := r)
    ((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn)
    (fun t _ => hd (0 + t • r))
  simpa [radialDividedDifference, smul_eq_mul] using h.symm


/-- Divide the phase increment by the length of a vector increment. The two
powers of the radial factor cancel at positive radii, leaving an expression
that extends to zero wherever the first-order denominator is nonzero. -/
theorem normalized_radial_phase_eq {f df : X → ℝ → ℝ} {v dv : X → ℝ → E}
    (x : X) {r : ℝ} (hr : 0 < r)
    (hf : Continuous (df x)) (hdf : ∀ t, HasDerivAt (f x) (df x t) t)
    (hv : Continuous (dv x)) (hdv : ∀ t, HasDerivAt (v x) (dv x t) t) :
    (f x r - f x 0) / ‖v x r - v x 0‖ =
      radialDividedDifference df x r / ‖radialDividedDifference dv x r‖ := by
  rw [sub_eq_smul_radialDividedDifference x r hf hdf,
    sub_eq_smul_radialDividedDifference x r hv hdv, norm_smul, Real.norm_of_nonneg hr.le,
    smul_eq_mul, mul_div_mul_left _ _ hr.ne']

/-- The zero-scale normalized phase is continuous at a nonzero first-order
denominator. The formula includes arbitrary continuous auxiliary parameters. -/
theorem continuousAt_normalized_radial_extension_at_zero
    {df : X → ℝ → ℝ} {dv : X → ℝ → E} {x : X}
    (hf : Continuous (Function.uncurry df)) (hv : Continuous (Function.uncurry dv))
    (hn : dv x 0 ≠ 0) :
    ContinuousAt (fun p : X × ℝ =>
      radialDividedDifference df p.1 p.2 / ‖radialDividedDifference dv p.1 p.2‖) (x, 0) := by
  refine (continuous_radialDividedDifference hf).continuousAt.div
    (continuous_radialDividedDifference hv).norm.continuousAt ?_
  simpa only [radialDividedDifference_zero] using norm_ne_zero_iff.mpr hn


open Set Metric Filter
open scoped Interval Topology

/-- Differentiate a unit interval parameter integral. A jointly continuous
derivative on the fixed closed ball times the interval supplies the domination. -/
theorem hasFDerivAt_unitInterval_of_continuous_derivative
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {f : P → ℝ → E} {df : P → ℝ → P →L[ℝ] E}
    (hf : Continuous (Function.uncurry f)) (hdf : Continuous (Function.uncurry df))
    (hd : ∀ p t, HasFDerivAt (fun q => f q t) (df p t) p)
    (p : P) :
    HasFDerivAt (fun q => ∫ t in (0 : ℝ)..1, f q t)
      (∫ t in (0 : ℝ)..1, df p t) p := by
  have hf' (q : P) : Continuous (f q) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hdf' : Continuous (df p) :=
    hdf.comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact (closedBall p 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image hdf.norm.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (ε := 1) (bound := fun _ => C) zero_lt_one
  · exact Eventually.of_forall fun q => (hf' q).aestronglyMeasurable
  · exact (hf' p).intervalIntegrable _ _
  · exact hdf'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_uIoc : MeasurableSet (Ι (0 : ℝ) 1))]
      with t ht q hq
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    have hqt : (q, t) ∈ closedBall p 1 ×ˢ Icc (0 : ℝ) 1 :=
      mem_prod.mpr ⟨ball_subset_closedBall hq, ht'⟩
    exact hC (mem_image_of_mem (fun z : P × ℝ => ‖Function.uncurry df z‖) hqt)
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall fun t q _ => hd q t


open scoped ContDiff

/-- Finite smoothness is preserved by integration in the auxiliary variable
over the fixed unit interval. The induction changes the target to a space of
continuous linear maps when passing to the derivative. -/
theorem contDiff_unitInterval {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {f : P → ℝ → W}, ContDiff ℝ n (Function.uncurry f) →
        ContDiff ℝ n (fun p => ∫ t in (0 : ℝ)..1, f p t) := by
  induction n with
  | zero =>
    intro W _ _ _ f hf
    exact contDiff_zero.mpr (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hf.continuous 0 1)
  | succ n ih =>
    intro W _ _ _ f hf
    let D : ((P × ℝ) →L[ℝ] W) →L[ℝ] (P →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ P (P × ℝ) W).flip (ContinuousLinearMap.inl ℝ P ℝ)
    let df (p : P) (t : ℝ) : P →L[ℝ] W := D (fderiv ℝ (Function.uncurry f) (p, t))
    have hf' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry f) := by
      exact_mod_cast hf
    obtain ⟨hdiff, _, hs⟩ := contDiff_succ_iff_fderiv.mp hf'
    have hdf : ContDiff ℝ n (Function.uncurry df) := D.contDiff.comp hs
    have hd (q : P) (t : ℝ) : HasFDerivAt (fun r => f r t) (df q t) q := by
      have hpair : HasFDerivAt (fun r : P => (r, t)) (ContinuousLinearMap.inl ℝ P ℝ) q :=
        hasFDerivAt_prodMk_left q t
      have hc := (hdiff (q, t)).hasFDerivAt.comp q hpair
      exact hc
    have h (p : P) : HasFDerivAt (fun q => ∫ t in (0 : ℝ)..1, f q t)
        (∫ t in (0 : ℝ)..1, df p t) p :=
      hasFDerivAt_unitInterval_of_continuous_derivative hf.continuous hdf.continuous
        hd p
    have hEq : fderiv ℝ (fun q => ∫ t in (0 : ℝ)..1, f q t) =
        (fun p => ∫ t in (0 : ℝ)..1, df p t) := funext fun p => (h p).fderiv
    have hh : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun p => ∫ t in (0 : ℝ)..1, f p t) := by
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun p => (h p).differentiableAt, by simp, ?_⟩
      rw [hEq]
      exact ih hdf
    exact_mod_cast hh


/-- A jointly smooth radial derivative yields a jointly smooth divided
difference, across positive, negative, and zero scales. -/
theorem contDiff_radialDividedDifference
    {P : Type u} {W : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {g : P → ℝ → W} (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (fun p : P × ℝ => radialDividedDifference g p.1 p.2) := by
  apply contDiff_infty.mpr
  intro n
  apply contDiff_unitInterval n
  have hm : ContDiff ℝ n (fun z : (P × ℝ) × ℝ => (z.1.1, z.2 * z.1.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
  exact (contDiff_infty.mp hg n).comp hm

/-- A nonzero first-order vector denominator gives smooth normalized phase
through the diagonal. The geometric identifying equation for distance is
separate from this calculus lemma. -/
theorem contDiffAt_normalized_radial_extension_at_zero
    {P : Type} {W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {df : P → ℝ → ℝ} {dv : P → ℝ → W} {x : P}
    (hf : ContDiff ℝ ∞ (Function.uncurry df)) (hv : ContDiff ℝ ∞ (Function.uncurry dv))
    (hn : dv x 0 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : P × ℝ =>
      radialDividedDifference df p.1 p.2 / ‖radialDividedDifference dv p.1 p.2‖) (x, 0) := by
  have hv' : radialDividedDifference dv x 0 ≠ 0 := by simpa using hn
  exact (contDiff_radialDividedDifference hf).contDiffAt.div
    ((contDiff_radialDividedDifference hv).contDiffAt.norm ℝ hv') (norm_ne_zero_iff.mpr hv')


/-- The partial radial derivative can be recovered from the joint Fréchet
derivative; if the original family is smooth, so is this partial derivative. -/
theorem contDiff_deriv_radial {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : P → ℝ → W}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun z : P × ℝ => deriv (f z.1) z.2) := by
  have hder : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry f)) :=
    (contDiff_infty_iff_fderiv.mp hf).2
  have he (z : P × ℝ) : deriv (f z.1) z.2 =
      fderiv ℝ (Function.uncurry f) z (0, 1) := by
    have hpair : HasFDerivAt (fun s : ℝ => (z.1, s)) (ContinuousLinearMap.inr ℝ P ℝ) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hcomp := ((contDiff_infty_iff_fderiv.mp hf).1 z).hasFDerivAt.comp z.2 hpair
    exact hcomp.hasDerivAt.deriv
  simpa only [he] using hder.clm_apply (contDiff_const (c := ((0 : P), (1 : ℝ))))

/-- A smooth scalar increment divided by the norm of a smooth vector
increment has a smooth extension at zero radius when the vector's radial
derivative is nonzero. This includes simultaneous dependence on parameters. -/
theorem exists_smooth_normalized_radial_extension
    {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f : P → ℝ → ℝ} {v : P → ℝ → W} {x : P}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (h₀ : deriv (v x) 0 ≠ 0) :
    ∃ a : P × ℝ → ℝ, ContDiffAt ℝ ∞ a (x, 0) ∧
      a (x, 0) = deriv (f x) 0 / ‖deriv (v x) 0‖ ∧
      ∀ y r, 0 < r → a (y, r) = (f y r - f y 0) / ‖v y r - v y 0‖ := by
  let df (y : P) := deriv (f y)
  let dv (y : P) := deriv (v y)
  have hs₁ : ContDiff ℝ ∞ (Function.uncurry df) := contDiff_deriv_radial hf
  have hs₂ : ContDiff ℝ ∞ (Function.uncurry dv) := contDiff_deriv_radial hv
  refine ⟨fun p => radialDividedDifference df p.1 p.2 / ‖radialDividedDifference dv p.1 p.2‖,
    contDiffAt_normalized_radial_extension_at_zero hs₁ hs₂ h₀, by simp [df, dv], ?_⟩
  intro y r hr
  have hp : ContDiff ℝ ∞ (fun t : ℝ => (y,t)) := contDiff_const.prodMk contDiff_id
  have hy₁ : Differentiable ℝ (f y) := (contDiff_infty_iff_fderiv.mp (hf.comp hp)).1
  have hy₂ : Differentiable ℝ (v y) := (contDiff_infty_iff_fderiv.mp (hv.comp hp)).1
  exact (normalized_radial_phase_eq y hr
    (hs₁.continuous.comp (continuous_const.prodMk continuous_id))
    (fun t => (hy₁ t).hasDerivAt)
    (hs₂.continuous.comp (continuous_const.prodMk continuous_id))
    (fun t => (hy₂ t).hasDerivAt)).symm

end Falconer
