import Falconer.IntrinsicMetricTopology
import Falconer.ActualLocalChartPositive

open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M]
  [SecondCountableTopology M]

/-- A positive absolutely continuous image under the scaled genuine
distance forces positive Lebesgue length for the unscaled genuine
metric distance set. This pays the fixed chart scale exactly. -/
theorem positive_scaled_image_implies_unscaled (a : ℝ) (ha : 0<a) (S : Set ℝ)
    (h : 0<volume ((fun r=>a*r) '' S)) : 0<volume S := by
  by_contra hn
  have hz : volume S=0 := le_antisymm (le_of_not_gt hn) (zero_le _)
  have he : (fun r:ℝ=>a*r) '' S=(fun r:ℝ=>a⁻¹*r)⁻¹' S := by
    ext r
    constructor
    · rintro ⟨x,hx,rfl⟩
      change a⁻¹*(a*x)∈S
      rwa [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    · intro hr
      exact ⟨a⁻¹*r,hr,by change a*(a⁻¹*r)=r; rw [←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]⟩
  rw [he,Real.volume_preimage_mul_left (inv_ne_zero ha.ne'),hz,mul_zero] at h
  exact (lt_irrefl _ h)

/-- Global strict positive-distance-length reduction on the actual
constructed intrinsic manifold metric. First localize to a compact
metric collar without dimension loss, then obtain an original
coordinate Frostman measure of exponent >d/2. The only local
input is one positive prepared relation for the genuinely scaled
intrinsic metric on a separated coordinate pair. -/
theorem intrinsic_falconer_of_prepared_coordinate_relations
    {Q : M→E→ℝ} (hzero : ∀ p,Q p 0=0)
    (heven : ∀ p v,Q p (-v)=Q p v)
    (hhom : ∀ p v,Q p ((2:ℝ) • v)=4*Q p v)
    (hcover : ∀ x:M,∃ C : IntrinsicMetricCollar Q,x∈C.carrier)
    (d : ℕ) (hd : 2≤d) (b : OrthonormalBasis (Fin d) ℝ E)
    (hlocal : ∀ C : IntrinsicMetricCollar Q,
      ∀ K : Set E,IsCompact K→K⊆closedBall (0:E) C.r→
      ∀ (s:ℝ) (μ:Measure E),(d:ℝ)/2<s→IsFiniteMeasure μ→FrostmanBound μ s→0<μ K→
      ∀ S T : Set E,IsCompact S→IsCompact T→S⊆K→T⊆K→
        UniformlySeparated S T→0<μ S→0<μ T→
        ∃ Γ : Set (E×E),Γ⊆S×ˢT ∧ 0<(μ.prod μ) Γ ∧
          Measurable (fun p:E×E=>C.scale*intrinsicPathInfimum Q ((chartAt E C.z).symm p.1) ((chartAt E C.z).symm p.2)) ∧
          ((μ.prod μ).restrict Γ).map
            (fun p=>C.scale*intrinsicPathInfimum Q ((chartAt E C.z).symm p.1) ((chartAt E C.z).symm p.2))≪volume) :
    letI : MetricSpace M := intrinsicMetricSpace_of_collar_cover hzero heven hhom hcover
    ∀ K : Set M,IsCompact K→(d:ℝ≥0∞)/2<dimH K→0<volume (distanceImage K K) := by
  letI : MetricSpace M := intrinsicMetricSpace_of_collar_cover hzero heven hhom hcover
  intro K hK hdim
  refine distanceImage_volume_pos_of_local hK hdim ?_
  intro x
  obtain ⟨C,hx⟩ := hcover x
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp C.isOpen_carrier x hx
  refine ⟨ε/2,half_pos hε,?_⟩
  intro H hH hHball hHdim
  have hHC : H⊆C.carrier := fun y hy=>hball (closedBall_subset_ball (half_lt_self hε) (hHball hy))
  let e := chartAt E C.z
  let U := e '' H
  have hUs : U⊆closedBall (0:E) C.r := by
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
    have he := intrinsicMetricSpace_of_collar_cover_dimH hzero heven hhom hcover C U hUs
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
  obtain ⟨Γ,hΓ,hΓmass,hD,hΓac⟩ := hlocal C U hUcomp hUs s μ hs' hfinite hF hμ S T hS hT hSU hTU hsep hμS hμT
  let D : E×E→ℝ := fun p=>C.scale*intrinsicPathInfimum Q (e.symm p.1) (e.symm p.2)
  have hGsub : Γ⊆D⁻¹' ((fun r=>C.scale*r) '' distanceImage H H) := by
    intro p hp
    have hST := hΓ hp
    refine ⟨dist (e.symm p.1) (e.symm p.2),?_,rfl⟩
    apply mem_distanceImage.mpr
    have h₁ : e.symm p.1∈H := by rw [←hHimage]; exact mem_image_of_mem _ (hSU hST.1)
    have h₂ : e.symm p.2∈H := by rw [←hHimage]; exact mem_image_of_mem _ (hTU hST.2)
    exact ⟨_,h₁,_,h₂,rfl⟩
  exact positive_scaled_image_implies_unscaled C.scale C.hs _ (measure_pos_of_restrict_map_absolutelyContinuous hD hGsub hΓmass hΓac)

end
end Falconer
