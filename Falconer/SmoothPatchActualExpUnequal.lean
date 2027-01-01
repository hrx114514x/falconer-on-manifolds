import Falconer.SmoothPatchActualTangencyNull

namespace Falconer
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal

/-- At a true Exp/Log inverse anchor, inclusion of the pulled-back
input tangent in the pin tangent implies actual tangent equality
whenever both immersed chart dimensions agree. -/
theorem smoothPatch_exp_tangent_eq_of_log_inclusion
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B D : E →L[ℝ] E) (C K : V →L[ℝ] E)
    (hDB : ∀ x, D (B x) = x) (hBD : ∀ x, B (D x) = x)
    (hC : Function.Injective C) (hK : Function.Injective K)
    (hsub : LinearMap.range (B.comp C).toLinearMap ≤ LinearMap.range K.toLinearMap) :
    LinearMap.range C.toLinearMap = (LinearMap.range K.toLinearMap).map D.toLinearMap := by
  have hDi : Function.Injective D := fun u v he => by
    have h := congrArg B he
    simpa only [hBD] using h
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (LinearMap.range K.toLinearMap) :=
    (LinearMap.finrank_range_of_inj hK).symm
  apply Submodule.eq_of_le_of_finrank_eq _ (smoothPatch_plate_tangent_finrank C D _ hC hDi hdim)
  rintro x ⟨w,rfl⟩
  have hw : B (C w) ∈ LinearMap.range K.toLinearMap := hsub ⟨w,rfl⟩
  exact Submodule.mem_map.mpr ⟨B (C w),hw,hDB _⟩

set_option maxHeartbeats 2000000 in
/-- The actual unequal exponential tangent locus inside the original
compact chart-supported tangential relation is null. All measurable
extensions are supplied by the two charts and joint smooth Log. -/
theorem FrostmanBound.null_actual_smooth_exp_unequal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : ℕ} {μ ν : Measure E} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Exp Log : E × E → E) (T S : Set (E × E)) (hT : IsOpen T) (hS : IsOpen S)
    (hLog : ContDiffOn ℝ 2 Log T) (hExp : ContDiffOn ℝ 1 Exp S)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, Log (p.1,Exp p) = p.2)
    (ψ φ : EuclideanSpace ℝ (Fin (m+1)) → E)
    (P Q : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hP : IsOpen P) (hQ : IsOpen Q)
    (hψ : ContDiffOn ℝ 2 ψ P) (hφ : ContDiffOn ℝ 2 φ Q)
    (K L : Set (EuclideanSpace ℝ (Fin (m+1))))
    (hK : IsCompact K) (hL : IsCompact L)
    (hKP : K ⊆ P) (hLQ : L ⊆ Q)
    (hiψ : InjOn ψ K) (hiφ : InjOn φ L)
    (hcψ : ∀ u ∈ K, Function.Injective (fderiv ℝ ψ u))
    (hcφ : ∀ v ∈ L, Function.Injective (fderiv ℝ φ v)) :
    (ν.prod μ) ((fun p : EuclideanSpace ℝ (Fin (m+1)) × EuclideanSpace ℝ (Fin (m+1)) =>
      (φ p.1,ψ p.2)) '' {p ∈ L ×ˢ K | (φ p.1,ψ p.2) ∈ T ∧
        Log (φ p.1,ψ p.2) ∈ LinearMap.range (fderiv ℝ φ p.1).toLinearMap ∧
        LinearMap.range (fderiv ℝ ψ p.2).toLinearMap ≠
          (LinearMap.range (fderiv ℝ φ p.1).toLinearMap).map
            (fderiv ℝ (fun z => Exp (φ p.1,z)) (Log (φ p.1,ψ p.2))).toLinearMap}) = 0 := by
  have hn := h.null_actual_smooth_log_noninclusion (ν := ν) hm Log T hT hLog ψ φ P Q hP hQ
    hψ hφ K L hK hL hKP hLQ hiψ hiφ
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (image_subset _ ?_)).trans_eq hn
  intro p hp
  obtain ⟨hpKL,hpt,hz,hne⟩ := hp
  refine ⟨hpKL,hpt,hz,?_⟩
  intro hin
  apply hne
  let x := ψ p.2
  let y := φ p.1
  let z := Log (y,x)
  have hE := hright (y,x) hpt
  have hD : DifferentiableAt ℝ (fun w => Exp (y,w)) z :=
    (((hExp.contDiffAt (hS.mem_nhds hE.1)).comp z
      ((contDiff_const.prodMk contDiff_id).contDiffAt)).differentiableAt le_rfl)
  have hB : DifferentiableAt ℝ (fun w => Log (y,w)) x :=
    (((hLog.contDiffAt (hT.mem_nhds hpt)).comp x
      ((contDiff_const.prodMk contDiff_id).contDiffAt)).differentiableAt (by norm_num))
  have hpin : Continuous (fun w : E => (y,w)) := continuous_const.prodMk continuous_id
  have hlocR : ∀ᶠ w in 𝓝 x, Exp (y,Log (y,w)) = w := by
    filter_upwards [hpin.continuousAt.eventually_mem (hT.mem_nhds hpt)] with w hw
    exact (hright (y,w) hw).2
  have hlocL : ∀ᶠ w in 𝓝 z, Log (y,Exp (y,w)) = w := by
    filter_upwards [hpin.continuousAt.eventually_mem (hS.mem_nhds hE.1)] with w hw
    exact hleft (y,w) hw
  obtain ⟨hDB,hBD⟩ := smoothPatch_expLog_derivative_inverse (fun w => Exp (y,w))
    (fun w => Log (y,w)) x _ _ hD.hasFDerivAt hB.hasFDerivAt hE.2 hlocR hlocL
  exact smoothPatch_exp_tangent_eq_of_log_inclusion _ _ _ _ hDB hBD
    (hcψ p.2 hpKL.2) (hcφ p.1 hpKL.1) hin

end Falconer
