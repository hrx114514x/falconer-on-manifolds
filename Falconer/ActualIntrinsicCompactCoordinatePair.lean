import Falconer.ActualIntrinsicPreparedPositive
import Falconer.ShiftedIntrinsicCollars
import Falconer.SmoothPatchTransverseOriginalAC

open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M]
  [SecondCountableTopology M]

/-- Obtain an actual compact separated coordinate pair from a strict
Hausdorff-dimensional compact source, in a chosen arbitrary small
intrinsic chart collar. Both normalized Frostman laws are literal
restrictions of one original local Frostman law. This supplies the
source for either the AC or the stronger Besov probability endpoint. -/
theorem exists_actual_intrinsic_compact_coordinate_pair
    {Q : M→E→ℝ} (hzero : ∀ p,Q p 0=0)
    (heven : ∀ p v,Q p (-v)=Q p v)
    (hhom : ∀ p v,Q p ((2:ℝ) • v)=4*Q p v)
    (hcover : ∀ x:M,∃ C : ShiftedIntrinsicMetricCollar Q,x∈C.carrier)
    (P : ShiftedIntrinsicMetricCollar Q→Prop)
    (hcoverP : ∀ x:M,∃ C : ShiftedIntrinsicMetricCollar Q,x∈C.carrier ∧ P C)
    (d : ℕ) (hd : 2≤d) (b : OrthonormalBasis (Fin d) ℝ E) :
    letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover hzero heven hhom hcover
    ∀ K : Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→
    ∃ C : ShiftedIntrinsicMetricCollar Q,P C ∧
      ∃ S T : Set E,IsCompact S ∧ IsCompact T ∧ S⊆closedBall C.center C.r ∧ T⊆closedBall C.center C.r ∧
        UniformlySeparated S T ∧ (chartAt E C.z).symm '' S⊆K ∧ (chartAt E C.z).symm '' T⊆K ∧
        ∃ s : ℝ,(d:ℝ)/2<s ∧ ∃ μ ν : Measure E,
          IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ FrostmanBound μ s ∧ FrostmanBound ν s ∧
          μ Sᶜ=0 ∧ ν Tᶜ=0 := by
  letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover hzero heven hhom hcover
  intro K hK hdim
  obtain ⟨x,hxK,hlocaldim⟩ := exists_compact_local_dimension hK hdim
  obtain ⟨C,hx,hPC⟩ := hcoverP x
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp C.isOpen_carrier x hx
  let H := K∩closedBall x (ε/2)
  obtain ⟨hH,hHdim⟩ := hlocaldim (half_pos hε)
  have hHball : H⊆closedBall x (ε/2) := inter_subset_right
  have hHC : H⊆C.carrier := fun y hy=>hball (closedBall_subset_ball (half_lt_self hε) (hHball hy))
  let e := chartAt E C.z
  let U := e '' H
  have hUs : U⊆closedBall C.center C.r := by
    rintro u ⟨y,hy,rfl⟩
    obtain ⟨v,hv,rfl⟩ := hHC hy
    rw [e.right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le (ball_subset_closedBall hv)))]
    exact ball_subset_closedBall hv
  have hHs : H⊆e.source := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := hHC hy
    exact e.map_target (C.hR (closedBall_subset_closedBall C.r_lt_R.le (ball_subset_closedBall hv)))
  have hUcomp : IsCompact U := hH.image_of_continuousOn (e.continuousOn.mono hHs)
  have hHimage : e.symm '' U=H := by
    ext y
    constructor
    · rintro ⟨u,⟨z,hz,rfl⟩,rfl⟩
      simpa only [e.left_inv (hHs hz)] using hz
    · intro hy
      exact ⟨e y,⟨y,hy,rfl⟩,e.left_inv (hHs hy)⟩
  have hUdim : (d:ℝ≥0∞)/2<dimH U := by
    have he := intrinsicMetricSpace_of_shifted_collar_cover_dimH hzero heven hhom hcover C U hUs
    change dimH (e.symm '' U)=dimH U at he
    rw [hHimage] at he
    simpa only [←he] using hHdim
  obtain ⟨s,hs,hsdim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hUdim
  have hs' : (d:ℝ)/2<(s:ℝ) := by
    have H' : (((d:ℝ≥0)/2:ℝ≥0):ℝ≥0∞)<(s:ℝ≥0∞) := by
      simpa only [ENNReal.coe_div (by norm_num : (2:ℝ≥0)≠0),ENNReal.coe_natCast,ENNReal.coe_ofNat] using hs
    have J : (d:ℝ≥0)/2<s := ENNReal.coe_lt_coe.mp H'
    have J' : (((d:ℝ≥0)/2:ℝ≥0):ℝ)<(s:ℝ) := NNReal.coe_lt_coe.mpr J
    simpa only [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_ofNat] using J'
  obtain ⟨μ,hfinite,hF,hμ⟩ := exists_frostman_metric_compact_from_chart hUcomp hsdim
    b.repr b.repr.symm b.repr.continuous.measurable b.repr.symm.continuous.measurable
    b.repr.continuous.continuousOn (fun y hy=>b.repr.symm_apply_apply y)
    1 1 zero_lt_one zero_lt_one b.repr.isometry.lipschitz.lipschitzOnWith
    b.repr.symm.isometry.lipschitz.lipschitzOnWith
  letI : IsFiniteMeasure μ := hfinite
  have hsd : (2:ℝ)≤d := by exact_mod_cast hd
  have hsp : 0<(s:ℝ) := by linarith
  letI : NoAtoms μ := hF.noAtoms hsp
  obtain ⟨S,T,hS,hT,hSU,hTU,hsep,hμS,hμT⟩ := exists_positive_separated_compact_pair hUcomp μ hμ
  let μ' := (μ S)⁻¹ • μ.restrict S
  let ν' := (μ T)⁻¹ • μ.restrict T
  obtain ⟨hμ'p,hμ's,hμ'F⟩ := smoothPatch_normalized_restrict_frostman μ S hS.measurableSet hμS hF
  obtain ⟨hν'p,hν's,hν'F⟩ := smoothPatch_normalized_restrict_frostman μ T hT.measurableSet hμT hF
  have hSK : e.symm '' S⊆K := (image_mono hSU).trans (by rw [hHimage]; exact inter_subset_left)
  have hTK : e.symm '' T⊆K := (image_mono hTU).trans (by rw [hHimage]; exact inter_subset_left)
  exact ⟨C,hPC,S,T,hS,hT,hSU.trans hUs,hTU.trans hUs,hsep,hSK,hTK,s,hs',μ',ν',hμ'p,hν'p,hμ'F,hν'F,hμ's,hν's⟩
end
end Falconer
