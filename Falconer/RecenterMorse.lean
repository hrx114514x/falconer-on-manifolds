import Falconer.RieszHessian
import Falconer.DefiniteMorseLocal

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
namespace Falconer
set_option linter.unusedSectionVars false

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [CompleteSpace P] [ProperSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V] [ProperSpace V]

noncomputable def morseFiberD (h : P × V → ℝ) (x : P × V) : V →L[ℝ] ℝ :=
  (fderiv ℝ h x).comp (ContinuousLinearMap.inr ℝ P V)

noncomputable def morseFiberH (h : P × V → ℝ) (x : P × V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (fderiv ℝ (morseFiberD h) x).comp (ContinuousLinearMap.inr ℝ P V)

theorem morseFiberD_eq {h : P × V → ℝ} (hh : Differentiable ℝ h) (p : P) (v : V) :
    morseFiberD h (p,v) = fderiv ℝ (fun z => h (p,z)) v :=
  ((hh (p,v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)).fderiv.symm

theorem contDiff_morseFiberD {h : P × V → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (morseFiberD h) :=
  ((ContinuousLinearMap.compL ℝ V (P × V) ℝ).flip (ContinuousLinearMap.inr ℝ P V)).contDiff.comp
    (hh.fderiv_right (by simp))

theorem contDiff_morseFiberH {h : P × V → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (morseFiberH h) := by
  let D : ((P × V) →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (P × V) (V →L[ℝ] ℝ)).flip
      (ContinuousLinearMap.inr ℝ P V)
  change ContDiff ℝ ∞ (D ∘ fderiv ℝ (morseFiberD h))
  have hd : ContDiff ℝ ∞ (fderiv ℝ (morseFiberD h)) :=
    (contDiff_morseFiberD hh).fderiv_right (m := ∞) (by simp)
  have hD : ContDiff ℝ ∞ (⇑D) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ((P × V) →L[ℝ] V →L[ℝ] ℝ))
      (F := (V →L[ℝ] V →L[ℝ] ℝ)) D
  exact hD.comp hd

theorem morseFiberH_eq {h : P × V → ℝ} (hh : ContDiff ℝ ∞ h) (p : P) (v : V) :
    morseFiberH h (p,v) = fderiv ℝ (fderiv ℝ (fun z => h (p,z))) v := by
  have he : (fun z => morseFiberD h (p,z)) = fderiv ℝ (fun z => h (p,z)) :=
    funext (morseFiberD_eq (hh.differentiable (by simp)) p)
  rw [← he]
  exact (((contDiff_morseFiberD hh).differentiable (by simp) (p,v)).hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right p v)).fderiv.symm

theorem rieszOperator_morseFiberH_eq_fderiv_fiberGradient {h : P × V → ℝ}
    (hh : ContDiff ℝ ∞ h) (p : P) (v : V) :
    rieszOperator (morseFiberH h (p,v)) =
      fderiv ℝ (fun u => fiberGradient h (p,u)) v := by
  have hs : ContDiff ℝ ∞ (fun u => h (p,u)) :=
    hh.comp (contDiff_const.prodMk contDiff_id)
  rw [morseFiberH_eq hh,
    fderiv_fiberGradient_eq_fderiv_rieszGradient isOpen_univ hh.contDiffOn (mem_univ (p,v)),
    fderiv_rieszGradient_eq_rieszOperator
      ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) v)]

noncomputable def morseAverage (h : P × V → ℝ) (z : P × V) : V →L[ℝ] V :=
  rieszOperator (averagedSegmentHessian (fun u => morseFiberH h (z.1,u)) z.2)

theorem contDiff_morseAverage (p : P) (v : V) {h : P × V → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiffAt ℝ ∞ (morseAverage h) (p, v) := by
  have hj (n : ℕ) :
      ContDiff ℝ n (fun z : (P × V) × ℝ => morseFiberH h (z.1.1,z.2 • z.1.2)) :=
    ((contDiff_morseFiberH hh).of_le (WithTop.coe_le_coe.mpr le_top)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
  let H (z : P × V) (t : ℝ) := morseFiberH h (z.1,t • z.2)
  have hH : ContDiffAt ℝ ∞
      (fun z : P × V => ∫ t in (0:ℝ)..1, (2*(1-t)) • H z t) (p,v) := by
    rw [contDiffAt_infty]
    exact fun n => (contDiff_weightedSegmentAverage (H := H) n (hj n)).contDiffAt
  exact (contDiff_rieszOperator ∞).contDiffAt.comp (p,v) hH

theorem morseAverage_data {h : P × V → ℝ} (hh : ContDiff ℝ ∞ h) (p : P) (u : V)
    (hc : morseFiberD h (p,0) = 0) :
    (morseAverage h (p,u)).adjoint = morseAverage h (p,u) ∧
    h (p,u) = h (p,0) + 1 / 2 * ⟪morseAverage h (p,u) u,u⟫ := by
  have hC : ContinuousOn (fun t : ℝ => morseFiberH h (p,t • u)) (Icc 0 1) :=
    ((contDiff_morseFiberH hh).continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const))).continuousOn
  have hS : ContDiff ℝ ∞ (fun v => h (p,v)) :=
    hh.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨adjoint_riesz_averagedHessian _ _ hC (fun t ht => ?_), ?_⟩
  · rw [morseFiberH_eq hh]
    exact hS.contDiffAt.isSymmSndFDerivAt (by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)
  · apply riesz_averagedTaylor (D := fun w => morseFiberD h (p,w)) u _ _ hC hc
    · intro t _
      exact ((hh.differentiable (by simp) (p,t • u)).hasFDerivAt.comp _
        (hasFDerivAt_prodMk_right p (t • u)))
    · intro t _
      exact (((contDiff_morseFiberD hh).differentiable (by simp) (p,t • u)).hasFDerivAt.comp _
        (hasFDerivAt_prodMk_right p (t • u)))


/-- Once a smooth scalar family is centered at a critical branch, only the
single center Hessian is needed to construct exact local quadratic coordinates. -/
theorem exists_morse_of_centered_family :
    ∃ ε > (0 : ℝ), ∀ (h : P × V → ℝ) (p : P),
      ContDiff ℝ ∞ h →
      (∀ᶠ q in 𝓝 p, morseFiberD h (q,0) = 0) →
      ‖rieszOperator (morseFiberH h (p,0)) - 1‖ < ε →
      ∃ e : PartialHomeomorph (P × V) (P × V),
        (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧
        ContDiffAt ℝ ∞ e (p,0) ∧ ContDiffAt ℝ ∞ e.symm (p,0) ∧
        (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
        (∀ᶠ y in 𝓝 (p,(0 : V)), h (e.symm y) = h (y.1,0) + (1/2) * ‖y.2‖ ^ 2) := by
  obtain ⟨ε,hε,hm⟩ := exists_definite_morse_radius V
  refine ⟨ε,hε,fun h p hs hc hn => ?_⟩
  have hgood : ∀ᶠ z : P × V in 𝓝 (p, (0 : V)), morseFiberD h (z.1,0) = 0 :=
    (continuous_fst.continuousAt (x := (p, (0 : V)))).tendsto.eventually hc
  have hdata := hgood.mono fun z hz => morseAverage_data hs z.1 z.2 hz
  apply hm (morseAverage h) h p (1/2) (contDiff_morseAverage p 0 hs)
  · simpa [morseAverage] using hn
  · exact hdata.mono fun _ hz => hz.1
  · exact hdata.mono fun _ hz => hz.2

/-- Translation by a parameter-dependent critical point preserves criticality
in the recentered fiber; no derivatives of that branch enter this identity. -/
theorem morseFiberD_recenter_zero {f : P × V → ℝ} {c : P → V}
    (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c) (p : P)
    (hz : morseFiberD f (p,c p) = 0) :
    morseFiberD (fun z => f (z.1,c z.1 + z.2)) (p,0) = 0 := by
  have hF : ContDiff ℝ ∞ (fun z : P × V => f (z.1,c z.1 + z.2)) :=
    hf.comp (contDiff_fst.prodMk ((hc.comp contDiff_fst).add contDiff_snd))
  rw [morseFiberD_eq (hF.differentiable (by simp))]
  rw [morseFiberD_eq (hf.differentiable (by simp))] at hz
  have hd := ((hf.differentiable (by simp) (p,c p)).hasFDerivAt.comp (c p)
    (hasFDerivAt_prodMk_right p (c p)))
  have hm : fderiv ℝ (fun z => f (p,z)) (c p) =
      (fderiv ℝ f (p,c p)).comp (ContinuousLinearMap.inr ℝ P V) := hd.fderiv
  rw [hm] at hz
  -- Use the differentiation rule for the translation, expressed on the fiber.
  have hslice : HasFDerivAt (𝕜 := ℝ) (fun z => f (p,z)) 0 ((c p) + 0) := by
    rw [add_zero, ← hz]
    exact hd
  have htr := hslice.comp (0 : V) ((hasFDerivAt_id (𝕜 := ℝ) (0 : V)).const_add (c p))
  simpa [Function.comp_def] using htr.fderiv


/-- Translation of the fiber commutes with differentiation at every order
used in the Hessian, regardless of how the center varies in the parameter. -/
theorem recenter_fderiv_add {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : V → W) (hg : Differentiable ℝ g) (c u : V) :
    fderiv ℝ (fun z => g (c + z)) u = fderiv ℝ g (c + u) := by
  have hd := ((hg (c+u)).hasFDerivAt.comp u
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_add c)).fderiv
  simpa [Function.comp_def] using hd

theorem morseFiberH_recenter_zero {f : P × V → ℝ} {c : P → V}
    (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c) (p : P) :
    morseFiberH (fun z => f (z.1,c z.1 + z.2)) (p,0) =
      morseFiberH f (p,c p) := by
  have hF : ContDiff ℝ ∞ (fun z : P × V => f (z.1,c z.1 + z.2)) :=
    hf.comp (contDiff_fst.prodMk ((hc.comp contDiff_fst).add contDiff_snd))
  have hS : ContDiff ℝ ∞ (fun z => f (p,z)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  rw [morseFiberH_eq hF, morseFiberH_eq hf]
  have he : fderiv ℝ (fun z => f (p,c p + z)) =
      fun z => fderiv ℝ (fun v => f (p,v)) (c p + z) :=
    funext (recenter_fderiv_add _ (hS.differentiable (by simp)) (c p))
  rw [he]
  simpa using recenter_fderiv_add (fderiv ℝ (fun v => f (p,v)))
    ((hS.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) (c p) (0 : V)


end Falconer
