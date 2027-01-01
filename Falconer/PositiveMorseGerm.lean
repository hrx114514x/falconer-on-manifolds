import Falconer.MorseInverseCollar
import Falconer.LocalSmoothCutoff

/-! Local centered angular data suffice for the positive critical chart.
The negative of the phase enters the positive-definite construction; the
actual phase on the target is the critical value minus the square. -/
open Set Filter Metric
open scoped ContDiff Topology
namespace Falconer
set_option linter.unusedSectionVars false

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [ProperSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [ProperSpace V]

theorem morseFiberD_eventuallyEq {f g : P × V → ℝ} {z : P × V}
    (h : f =ᶠ[𝓝 z] g) : morseFiberD f =ᶠ[𝓝 z] morseFiberD g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact congrArg (fun L : P × V →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inr ℝ P V))
    (show f =ᶠ[𝓝 y] g from hy).fderiv_eq

theorem morseFiberH_eq_of_eventuallyEq {f g : P × V → ℝ} {z : P × V}
    (h : f =ᶠ[𝓝 z] g) : morseFiberH f z = morseFiberH g z := by
  exact congrArg (fun L : P × V →L[ℝ] V →L[ℝ] ℝ =>
    L.comp (ContinuousLinearMap.inr ℝ P V)) (morseFiberD_eventuallyEq h).fderiv_eq

theorem morseFiberD_neg (f : P × V → ℝ) (z : P × V) :
    morseFiberD (fun y => -f y) z = -morseFiberD f z := by
  simp [morseFiberD, fderiv_neg, ContinuousLinearMap.neg_comp]

/-- Apply the positive definite collar to the negated local centered
phase, then transfer it back by agreement of germs on both the inverse
image and its zero section. The positive critical value remains unscaled. -/
theorem exists_positiveMorse_localGermCollar [HasContDiffBump (P × V)] :
    ∃ ε > (0 : ℝ), ∀ (h : P × V → ℝ) (p : P) {U : Set (P × V)},
      IsOpen U → (p,0) ∈ U → ContDiffOn ℝ ∞ h U →
      (∀ᶠ q in 𝓝 p, morseFiberD h (q,0) = 0) →
      ‖rieszOperator (morseFiberH (fun y => -h y) (p,0)) - 1‖ < ε →
      ∃ (e : PartialHomeomorph (P × V) (P × V)) (r : ℝ), 0 < r ∧
        let D := ball p r ×ˢ ball (0 : V) (3*r)
        let K := closedBall p (r/2) ×ˢ closedBall (0 : V) (2*r)
        (p,0) ∈ e.source ∧ e.symm (p,0) = (p,0) ∧
        (∀ q : P, e (q,0) = (q,0)) ∧
        D ⊆ e.target ∧ ContDiffOn ℝ ∞ e.symm D ∧
        (∃ O : Set (P × V), IsOpen O ∧ e.symm '' D ⊆ O ∧ ContDiffOn ℝ ∞ e O) ∧
        (∀ y ∈ D, (e.symm y).1 = y.1 ∧ e.symm y ∈ U ∧
          h (e.symm y) = h (y.1,0) - (1/2) * ‖y.2‖^2) ∧
        K ⊆ D ∧ IsCompact (e.symm '' K) := by
  obtain ⟨ε,hε,hM⟩ := exists_centeredMorse_smoothProductCollar (X := P) (E := V)
  refine ⟨ε,hε,?_⟩
  intro h p U hU hp hh hz hH
  obtain ⟨g,hg,hgn⟩ := exists_contDiff_eq_near_of_contDiffOn hU hp hh.neg
  have hD := morseFiberD_eventuallyEq hgn
  have hj : Tendsto (fun q : P => (q,(0 : V))) (𝓝 p) (𝓝 (p,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hzc : ∀ᶠ q in 𝓝 p, morseFiberD g (q,0) = 0 := by
    filter_upwards [hj.eventually hD,hz] with q hq hq0
    rw [hq,morseFiberD_neg,hq0,neg_zero]
  have hH' : ‖rieszOperator (morseFiberH g (p,0)) - 1‖ < ε := by
    rw [morseFiberH_eq_of_eventuallyEq hgn]
    exact hH
  obtain ⟨e,r,hr,hs,he0,hsection,ht,hi,hfore,hquad,_,_,_⟩ := hM g p hg hzc hH'
  let D := ball p r ×ˢ ball (0 : V) (3*r)
  have hb : (p,(0 : V)) ∈ D := ⟨mem_ball_self hr,mem_ball_self (by positivity)⟩
  have htc : ContinuousAt e.symm (p,(0 : V)) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (ht hb))
  have hq : Tendsto e.symm (𝓝 (p,(0 : V))) (𝓝 (p,0)) := by
    have ht₁ := htc.tendsto
    rw [he0] at ht₁
    exact ht₁
  have hq0 : Tendsto (fun y : P × V => (y.1,(0 : V))) (𝓝 (p,0)) (𝓝 (p,0)) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  have hgood : ∀ᶠ y : P × V in 𝓝 (p,0),
      y ∈ D ∧ e.symm y ∈ U ∧ g (e.symm y) = -h (e.symm y) ∧
        g (y.1,0) = -h (y.1,0) := by
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hb,
      hq.eventually (hU.mem_nhds hp), hq.eventually hgn, hq0.eventually hgn]
      with y hy hu h₁ h₂
    exact ⟨hy,hu,h₁,h₂⟩
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.mp hgood
  let r' := ρ/4
  have hr' : 0 < r' := by dsimp [r']; positivity
  let D' := ball p r' ×ˢ ball (0 : V) (3*r')
  let K' := closedBall p (r'/2) ×ˢ closedBall (0 : V) (2*r')
  have hsmall : D' ⊆ ball (p,(0 : V)) ρ := by
    rw [← ball_prod_same]
    intro y hy
    exact ⟨ball_subset_ball (by dsimp [r']; linarith) hy.1,
      ball_subset_ball (by dsimp [r']; linarith) hy.2⟩
  have hDD : D' ⊆ D := fun y hy => (hρsub (hsmall hy)).1
  have hK : K' ⊆ D' := fun y hy => ⟨closedBall_subset_ball (by linarith) hy.1,
    closedBall_subset_ball (by linarith) hy.2⟩
  refine ⟨e,r',hr',hs,he0,hsection,hDD.trans ht,hi.mono hDD,?_,?_,hK,?_⟩
  · obtain ⟨O,hO,hDO,hsm⟩ := hfore
    exact ⟨O,hO,(Set.image_mono hDD).trans hDO,hsm⟩
  · intro y hy
    obtain ⟨hyD,hyU,h₁,h₂⟩ := hρsub (hsmall hy)
    obtain ⟨hp',hphase⟩ := hquad y hyD
    rw [h₁,h₂] at hphase
    exact ⟨hp',hyU,by linarith⟩
  · exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (e.continuousOn_symm.mono (hK.trans (hDD.trans ht)))

end Falconer
