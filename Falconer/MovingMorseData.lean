import Falconer.PositiveMorseGerm
import Falconer.StationaryBranch

/-! Translating a moving stationary branch supplies the centered data for
the positive-cap Morse collar, with no parameter derivative in the fiber
Hessian and with the correct negative-definite sign. -/
open Set Filter
open scoped ContDiff Topology
namespace Falconer
set_option linter.unusedSectionVars false

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [ProperSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [ProperSpace V]

theorem morseFiberH_neg (f : P × V → ℝ) (z : P × V) :
    morseFiberH (fun y => -f y) z = -morseFiberH f z := by
  unfold morseFiberH
  rw [show morseFiberD (fun y => -f y) = (fun y => -morseFiberD f y)
    from funext (morseFiberD_neg f)]
  rw [fderiv_neg, ContinuousLinearMap.neg_comp]

theorem rieszOperator_neg_fiberH (B : V →L[ℝ] V →L[ℝ] ℝ) :
    rieszOperator (-B) = -(rieszOperator B) := by
  ext u
  apply (InnerProductSpace.toDual ℝ V).injective
  ext v
  simp [rieszOperator]

/-- Recenter at a supplied smooth moving critical point and enter the
positive Morse collar with the *unnormalized* scalar phase. No derivative
of the moving center enters the norm budget. -/
theorem movingMorse_positive_input (h : P × V → ℝ) (c : P → V) (p : P)
    (hh : ContDiff ℝ ∞ h) (hc : ContDiff ℝ ∞ c)
    (hz : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun v => h (q,v)) (c q) = 0) :
    let H : P × V → ℝ := fun y => h (y.1,c y.1 + y.2)
    ContDiff ℝ ∞ H ∧ (∀ᶠ q in 𝓝 p, morseFiberD H (q,0) = 0) ∧
      ‖rieszOperator (morseFiberH (fun y => -H y) (p,0)) - 1‖ =
        ‖fderiv ℝ (fun v => fiberGradient h (p,v)) (c p) + 1‖ := by
  let H : P × V → ℝ := fun y => h (y.1,c y.1 + y.2)
  have hH : ContDiff ℝ ∞ H :=
    hh.comp (contDiff_fst.prodMk ((hc.comp contDiff_fst).add contDiff_snd))
  refine ⟨hH,?_,?_⟩
  · filter_upwards [hz] with q hq
    have hq' : morseFiberD h (q,c q) = 0 := by
      rwa [morseFiberD_eq (hh.differentiable (by simp))]
    exact morseFiberD_recenter_zero hh hc q hq'
  · change ‖rieszOperator (morseFiberH (fun y => -H y) (p,0)) - 1‖ = _
    rw [morseFiberH_neg,rieszOperator_neg_fiberH]
    change ‖-rieszOperator (morseFiberH (fun y => h (y.1,c y.1 + y.2)) (p,0)) - 1‖ = _
    rw [morseFiberH_recenter_zero hh hc,rieszOperator_morseFiberH_eq_fderiv_fiberGradient hh,
      show ∀ d : V →L[ℝ] V, -d - 1 = -(d + 1) from fun d => by abel, norm_neg]

theorem fiberGradient_eventuallyEq {h H : P × V → ℝ} {z : P × V}
    (he : h =ᶠ[𝓝 z] H) :
    fiberGradient h =ᶠ[𝓝 z] fiberGradient H := by
  filter_upwards [morseFiberD_eventuallyEq he] with y hy
  exact congrArg (InnerProductSpace.toDual ℝ V).symm hy

/-- Cutoff representatives preserve the critical fiber jets; the global
smoothness here is only for the representatives, never for the real phase
or for a globally selected maximizer. -/
theorem exists_movingMorse_local_input [HasContDiffBump P] [HasContDiffBump (P × V)]
    (h : P × V → ℝ) (c : P → V) (p : P) {U : Set (P × V)} {W : Set P}
    (hU : IsOpen U) (hW : IsOpen W) (hp : (p,c p) ∈ U) (hpW : p ∈ W)
    (hh : ContDiffOn ℝ ∞ h U) (hc : ContDiffOn ℝ ∞ c W)
    (hz : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun v => h (q,v)) (c q) = 0) :
    ∃ H : P × V → ℝ, ContDiff ℝ ∞ H ∧
      H =ᶠ[𝓝 (p,(0 : V))] (fun y => h (y.1,c y.1 + y.2)) ∧
      (∀ᶠ q in 𝓝 p, morseFiberD H (q,0) = 0) ∧
      ‖rieszOperator (morseFiberH (fun y => -H y) (p,0)) - 1‖ =
        ‖fderiv ℝ (fun v => fiberGradient h (p,v)) (c p) + 1‖ := by
  obtain ⟨G,hG,heG⟩ := exists_contDiff_eq_near_of_contDiffOn hU hp hh
  obtain ⟨C,hC,heC⟩ := exists_contDiff_eq_near_of_contDiffOn hW hpW hc
  have hC0 := heC.self_of_nhds
  have hgraph : Tendsto (fun q => (q,C q)) (𝓝 p) (𝓝 (p,c p)) := by
    rw [← hC0]
    exact (continuous_id.prodMk hC.continuous).continuousAt
  have hrec : Tendsto (fun y : P × V => (y.1,C y.1 + y.2)) (𝓝 (p,(0 : V))) (𝓝 (p,c p)) := by
    have h := (continuous_fst.prodMk ((hC.continuous.comp continuous_fst).add
      continuous_snd)).continuousAt (x := (p,(0 : V)))
    have ht := h.tendsto
    change Tendsto (fun y : P × V => (y.1,C y.1 + y.2)) (𝓝 (p,(0 : V)))
      (𝓝 (p,C p + 0)) at ht
    simpa only [hC0,add_zero] using ht
  have hdG := morseFiberD_eventuallyEq heG
  have hGz : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun v => G (q,v)) (C q) = 0 := by
    filter_upwards [hgraph.eventually hdG,hgraph.eventually (hU.mem_nhds hp),heC,hz]
      with q hq hqU hCq hq0
    have hh' : DifferentiableAt ℝ h (q,C q) :=
      (hh.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
    rw [← morseFiberD_eq (hG.differentiable (by simp)),hq]
    rw [show morseFiberD h (q,C q) = _ from
      (hh'.hasFDerivAt.comp (C q) (hasFDerivAt_prodMk_right q (C q))).fderiv.symm]
    simpa only [hCq] using hq0
  obtain ⟨hHs,hHz,hHn⟩ := movingMorse_positive_input G C p hG hC hGz
  have hgrad := fiberGradient_eventuallyEq heG
  have hgrad' : (fun v => fiberGradient G (p,v)) =ᶠ[𝓝 (c p)]
      (fun v => fiberGradient h (p,v)) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hgrad
  refine ⟨_,hHs,?_,hHz,?_⟩
  · filter_upwards [hrec.eventually heG,continuous_fst.continuousAt.eventually heC]
      with y hy he
    simpa only [he] using hy
  · simpa only [hC0,hgrad'.fderiv_eq] using hHn

end Falconer
