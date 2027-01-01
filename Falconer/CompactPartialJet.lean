import Falconer.CompactFiberJets
open Set Metric
open scoped ContDiff
namespace Falconer

/-- Uniform closeness of the spatial derivative to the identity for a jointly
smooth parameter family with identity spatial map at the flat scale. -/
theorem compact_uniform_spatial_fderiv_close_id
    {Q X : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ × (Q × X) → X} {U : Set (ℝ × (Q × X))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {K : Set (Q × X)} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hcollar : Icc (-r) r ×ˢ K ⊆ U)
    (hflat : ∀ p : Q × X, (0,p) ∈ U → F (0,p) = p.2)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ p ∈ K,
      ‖fderiv ℝ (fun x => F (e,(p.1,x))) p.2 - ContinuousLinearMap.id ℝ X‖ < η := by
  let A : ((ℝ × (Q × X)) →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ X (ℝ × (Q × X)) X).flip
      ((ContinuousLinearMap.inr ℝ ℝ (Q × X)).comp (ContinuousLinearMap.inr ℝ Q X))
  have hd : ContinuousOn (fun y => A (fderiv ℝ F y)) U :=
    A.continuous.comp_continuousOn (hF.continuousOn_fderiv_of_isOpen hU (by simp))
  have heq (e : ℝ) (p : Q × X) (hp : (e,p) ∈ U) :
      fderiv ℝ (fun x => F (e,(p.1,x))) p.2 = A (fderiv ℝ F (e,p)) := by
    have hi := (hasFDerivAt_prodMk_right (𝕜 := ℝ) e p).comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact (((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.2 hi).fderiv
  obtain ⟨δ,hδ,hδb⟩ := compact_uniform_parameter_zero_on_collar hK hr (hd.mono hcollar) hη
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro e he p hp
  have h0 : ((0 : ℝ),p) ∈ U := hcollar ⟨⟨neg_nonpos.mpr hr.le,hr.le⟩,hp⟩
  have heU : (e,p) ∈ U := hcollar ⟨abs_le.mp (he.le.trans (min_le_right _ _)),hp⟩
  have hloc : (fun x => F (0,(p.1,x))) =ᶠ[nhds p.2] id := by
    have hc : Continuous (fun x : X => ((0 : ℝ),(p.1,x))) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    filter_upwards [hc.continuousAt.eventually_mem (hU.mem_nhds h0)] with x hx
    exact hflat (p.1,x) hx
  have hz := hloc.fderiv_eq (𝕜 := ℝ)
  have hbound := hδb e (he.trans_le (min_le_left _ _)) p hp
  rwa [dist_eq_norm, ← heq e p heU, ← heq 0 p h0, hz, fderiv_id] at hbound

end Falconer
