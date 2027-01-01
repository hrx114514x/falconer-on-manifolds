import Falconer.SmoothPatchDirectionKernel
import Falconer.SmoothPatchInverseLipschitz
import Falconer.CoordinateMetricCalibration
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual angular direction in the coordinate metric at the pin. -/
def smoothPatchMetricDirection (G : E → E →L[ℝ] E) (Log : E × E → E)
    (p : E × E) : E :=
  (coordinateMetricSpeed G p.1 (Log p))⁻¹ • Log p

/-- The joint logarithmic radius is smooth away from zero. -/
theorem smoothPatch_metricRadius_smooth
    {G : E → E →L[ℝ] E} {Log : E × E → E} {U : Set E} {T : Set (E × E)}
    (hG : ContDiffOn ℝ ∞ G U) (hLog : ContDiffOn ℝ ∞ Log T)
    (hbase : MapsTo Prod.fst T U)
    (hpos : ∀ p ∈ T, 0 < ⟪G p.1 (Log p), Log p⟫_ℝ) :
    ContDiffOn ℝ ∞ (fun p : E × E => coordinateMetricSpeed G p.1 (Log p)) T := by
  have hG' := hG.comp contDiff_fst.contDiffOn hbase
  exact (ContDiffOn.inner ℝ (hG'.clm_apply hLog) hLog).sqrt (fun p hp => (hpos p hp).ne')

/-- Joint smoothness of the actual normalized metric log. -/
theorem smoothPatch_metricDirection_smooth
    {G : E → E →L[ℝ] E} {Log : E × E → E} {U : Set E} {T : Set (E × E)}
    (hG : ContDiffOn ℝ ∞ G U) (hLog : ContDiffOn ℝ ∞ Log T)
    (hbase : MapsTo Prod.fst T U)
    (hpos : ∀ p ∈ T, 0 < ⟪G p.1 (Log p), Log p⟫_ℝ) :
    ContDiffOn ℝ ∞ (smoothPatchMetricDirection G Log) T := by
  have hρ := smoothPatch_metricRadius_smooth hG hLog hbase hpos
  have hρnz : ∀ p ∈ T, coordinateMetricSpeed G p.1 (Log p) ≠ 0 := by
    intro p hp
    exact (Real.sqrt_pos.2 (hpos p hp)).ne'
  exact (hρ.inv hρnz).smul hLog

omit [InnerProductSpace ℝ E] in
/-- On the open joint inverse collar, off-diagonal points have positive
metric radius by the actual inverse equation and the zero exponential. -/
theorem smoothPatch_log_nonzero_offdiag {Exp Log : E × E → E}
    (x y : E) (hxy : x ≠ y) (hRight : Exp (x,Log (x,y)) = y)
    (hzero : Exp (x,0) = x) : Log (x,y) ≠ 0 := by
  intro hz
  rw [hz,hzero] at hRight
  exact hxy hRight


/-- Off the diagonal, the collar of a positive metric with genuine
inverse and zero exponential supplies its own squared-radius
positivity. No separate nonvanishing assumption is needed. -/
theorem smoothPatch_metricDirection_smooth_offdiag
    {G : E → E →L[ℝ] E} {Exp Log : E × E → E} {T : Set (E × E)} {U : Set E}
    (hT : IsOpen T) (hG : ContDiffOn ℝ ∞ G U)
    (hLog : ContDiffOn ℝ ∞ Log T)
    (hbase : MapsTo Prod.fst T U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hRight : ∀ p ∈ T, Exp (p.1,Log p) = p.2)
    (hzero : ∀ p ∈ T, Exp (p.1,0) = p.1) :
    IsOpen (T ∩ {p : E × E | p.1 ≠ p.2}) ∧
      ContDiffOn ℝ ∞ (smoothPatchMetricDirection G Log)
        (T ∩ {p : E × E | p.1 ≠ p.2}) := by
  refine ⟨hT.inter (isClosed_eq continuous_fst continuous_snd).isOpen_compl, ?_⟩
  apply smoothPatch_metricDirection_smooth hG (hLog.mono inter_subset_left)
    (fun p hp => hbase hp.1)
  intro p hp'
  exact hp p.1 (hbase hp'.1) (Log p)
    (smoothPatch_log_nonzero_offdiag p.1 p.2 hp'.2 (hRight p hp'.1) (hzero p hp'.1))

/-- The derivative of the actual coordinate metric angular direction
has exactly the joining tangent line as its kernel. The same collar
log and exp are used; Gauss/unit and radial identities are of that
same logarithm and actual terminal ray. -/
theorem smoothPatch_metricDirection_kernel
    {G : E → E →L[ℝ] E} {Exp Log : E × E → E} {S T : Set (E × E)}
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hRight : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (x y w : E) (hxy : (x,y) ∈ T)
    (hρ : coordinateMetricSpeed G x (Log (x,y)) ≠ 0)
    (hGauss : HasFDerivAt (fun z => coordinateMetricSpeed G x (Log (x,z)))
      (innerSL ℝ (G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • w))) y)
    (hunit : ⟪G y ((coordinateMetricSpeed G x (Log (x,y)))⁻¹ • w),
      (coordinateMetricSpeed G x (Log (x,y)))⁻¹ • w⟫_ℝ = 1)
    (hrad : fderiv ℝ (fun z => Log (x,z)) y w = Log (x,y)) :
    LinearMap.ker (fderiv ℝ (fun z => smoothPatchMetricDirection G Log (x,z)) y).toLinearMap
      = ℝ ∙ w := by
  have hp : ContDiff ℝ ∞ (fun z : E => (x,z)) :=
    contDiff_const.prodMk contDiff_id
  have hdLog : DifferentiableAt ℝ (fun z => Log (x,z)) y :=
    ((hLog.contDiffAt (hT.mem_nhds hxy)).comp y hp.contDiffAt).differentiableAt (by simp)
  have hdExp : DifferentiableAt ℝ (fun z => Exp (x,z)) (Log (x,y)) :=
    ((hExp.contDiffAt (hS.mem_nhds (hRight _ hxy).1)).comp (Log (x,y)) hp.contDiffAt).differentiableAt (by simp)
  have hloc : ∀ᶠ z in 𝓝 y, Exp (x,Log (x,z)) = z := by
    have hh : ∀ᶠ z in 𝓝 y, (x,z) ∈ T := hp.continuous.continuousAt (hT.mem_nhds hxy)
    filter_upwards [hh] with z hz
    exact (hRight _ hz).2
  exact smoothPatch_direction_kernel_of_local_inverse
    (fun z => Exp (x,z)) (fun z => Log (x,z)) (fun z => coordinateMetricSpeed G x (Log (x,z)))
    (G y) y w _ _ hdExp.hasFDerivAt hdLog.hasFDerivAt hloc hρ hGauss hunit hrad


/-- The derivative in the second coordinate of a jointly smooth map is
obtained by restricting the actual joint derivative to the second
coordinate inclusion, so varies continuously on the open collar. -/
theorem smoothPatch_partial_hasFDerivAt
    {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × V → F} {x : E} {y : V}
    (hd : DifferentiableAt ℝ f (x,y)) :
    HasFDerivAt (fun z => f (x,z))
      ((fderiv ℝ f (x,y)).comp (ContinuousLinearMap.inr ℝ E V)) y := by
  have hp := (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y)
  have he : (0 : V →L[ℝ] E).prod (ContinuousLinearMap.id ℝ V) =
      ContinuousLinearMap.inr ℝ E V := by ext v <;> rfl
  rw [he] at hp
  exact hd.hasFDerivAt.comp y hp

/-- Once the actual direction kernel is the joining line, a smooth
transverse patch parameterization gives a uniform inverse-Lipschitz
bound for the genuine metric-normalized direction. -/
theorem smoothPatch_metricDirection_chart_inverse
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {G : E → E →L[ℝ] E} {Log : E × E → E} {S : Set (E × E)}
    (hS : IsOpen S) (hπ : ContDiffOn ℝ ∞ (smoothPatchMetricDirection G Log) S)
    (ψ : V → E) (x₀ : E) (u₀ : V) (R : ℝ) (hR : 0 < R)
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball u₀ R))
    (hmap : ∀ x ∈ Metric.ball x₀ R, ∀ u ∈ Metric.ball u₀ R, (x,ψ u) ∈ S)
    (w : E) (T : Submodule ℝ E) (hw : w ∉ T)
    (hker : LinearMap.ker (fderiv ℝ (fun z => smoothPatchMetricDirection G Log (x₀,z))
      (ψ u₀)).toLinearMap = ℝ ∙ w)
    (hC : Function.Injective (fderiv ℝ ψ u₀))
    (hCT : ∀ v, fderiv ℝ ψ u₀ v ∈ T) :
    ∃ δ m : ℝ, 0 < δ ∧ δ ≤ R ∧ 0 < m ∧
      ∀ x ∈ Metric.ball x₀ δ, ∀ u ∈ Metric.ball u₀ δ,
        ∀ v ∈ Metric.ball u₀ δ, m * ‖v-u‖ ≤
          ‖smoothPatchMetricDirection G Log (x,ψ v) -
            smoothPatchMetricDirection G Log (x,ψ u)‖ := by
  let B := Metric.ball x₀ R ×ˢ Metric.ball u₀ R
  let f : E × V → E := fun p => smoothPatchMetricDirection G Log (p.1,ψ p.2)
  let D : E × V → V →L[ℝ] E :=
    fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ E V)
  have hB : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB0 : (x₀,u₀) ∈ B := ⟨Metric.mem_ball_self hR, Metric.mem_ball_self hR⟩
  have hf : ContDiffOn ℝ ∞ f B := by
    apply hπ.comp (contDiff_fst.contDiffOn.prodMk (hψ.comp contDiff_snd.contDiffOn (fun p hp => hp.2)))
    intro p hp
    exact hmap p.1 hp.1 p.2 hp.2
  have hD : ContinuousAt D (x₀,u₀) :=
    ((hf.continuousOn_fderiv_of_isOpen hB (by simp)).clm_comp
      continuous_const.continuousOn).continuousAt (hB.mem_nhds hB0)
  have hder : ∀ x ∈ Metric.ball x₀ R, ∀ u ∈ Metric.ball u₀ R,
      HasFDerivAt (fun v => f (x,v)) (D (x,u)) u := by
    intro x hx u hu
    exact smoothPatch_partial_hasFDerivAt
      ((hf.contDiffAt (hB.mem_nhds ⟨hx,hu⟩)).differentiableAt (by simp))
  have hψd : DifferentiableAt ℝ ψ u₀ :=
    (hψ.contDiffAt (Metric.isOpen_ball.mem_nhds hB0.2)).differentiableAt (by simp)
  have hπd := smoothPatch_partial_hasFDerivAt
    ((hπ.contDiffAt (hS.mem_nhds (hmap x₀ hB0.1 u₀ hB0.2))).differentiableAt (by simp))
  have hident : (D (x₀,u₀)).toLinearMap =
      ((fderiv ℝ (fun z => smoothPatchMetricDirection G Log (x₀,z)) (ψ u₀)).toLinearMap).comp
        (fderiv ℝ ψ u₀).toLinearMap := by
    have hp := (hπd.differentiableAt.hasFDerivAt.comp u₀ hψd.hasFDerivAt).fderiv
    have hh := (hder x₀ hB0.1 u₀ hB0.2).fderiv
    exact congrArg ContinuousLinearMap.toLinearMap (hh.symm.trans hp)
  exact smoothPatch_transverse_chart_inverse (fun x v => f (x,v)) D x₀ u₀ R hR hD
    _ w hker T hw _ hC hCT hident hder

end
end Falconer
