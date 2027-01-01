import Falconer.ActualIntrinsicRay
open Set Metric MeasureTheory ChartedSpace Filter
open scoped Manifold InnerProductSpace ContDiff Topology
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
theorem intrinsic_affine_length_eq_of_zoom_segment_critical
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] {z₀ : M} {Q : M → E → ℝ} {scale : ℝ} (o:E) (Lnorm:E≃L[ℝ] E)
    {Φ : E × E → ℝ} {Ψ : ℝ × (E × E) → ℝ}
    {O B : Set E} {δ e r : ℝ}
    (hδ : 0 < δ) (he : 0 < e) (he' : e < δ) (hO : IsOpen O) (hB : IsOpen B)
    (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hΦ : ∀ q x, q ∈ O → x ∈ ball (0:E) (9*r) →
      Φ (q,x) = e * Ψ (e,(q,e⁻¹ • x)))
    (hcrit : ∀ q ∈ O, ‖q‖ = 1 → ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
      fderiv ℝ (fun u ↦ Φ (u,y)-Φ (u,x)) q = 0 →
      sInf ((fun p : IntrinsicPiecewisePath Q ((chartAt E z₀).symm (o+Lnorm x))
        ((chartAt E z₀).symm (o+Lnorm y)) ↦ scale * p.length) '' univ) =
        |Φ (q,y)-Φ (q,x)|)
    {q y v : E} {s : ℝ} (hq : q ∈ O) (hq₁ : ‖q‖ = 1) (hr : 0 < r)
    (hy : y ∈ B) (hz : y+s • v ∈ B)
    (hx' : e • y ∈ closedBall (0:E) r)
    (hy' : e • (y+s • v) ∈ closedBall (0:E) r)
    (hzero : fderiv ℝ (fun u ↦ zoomSegmentPhase Ψ (e,((u,y),(s,v)))) q = 0) :
    sInf ((fun p : IntrinsicPiecewisePath Q ((chartAt E z₀).symm (o+Lnorm (e • y)))
        ((chartAt E z₀).symm (o+Lnorm (e • (y+s • v)))) ↦ scale * p.length) '' univ) =
      e * |s| * |zoomSegmentPhase Ψ (e,((q,y),(s,v)))| := by
  obtain ⟨hV,hH,_,H⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  have hsmall : closedBall (0:E) r ⊆ ball (0:E) (9*r) :=
    closedBall_subset_ball (by linarith)
  have heI : e ∈ Ioo (-δ) δ := ⟨by linarith,he'⟩
  have hinv (x : E) : e⁻¹ • (e • x) = x := by rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul]
  have hgap (u : E) (hu : u ∈ O) :
      Φ (u,e • (y+s • v)) - Φ (u,e • y) =
        (e*s) * zoomSegmentPhase Ψ (e,((u,y),(s,v))) := by
    rw [hΦ _ _ hu (hsmall hy'), hΦ _ _ hu (hsmall hx'), hinv, hinv, ← mul_sub]
    rw [H e ((u,y),(s,v)) ⟨heI,hu,hy,hz⟩,mul_assoc]
  have heq : (fun u ↦ Φ (u,e • (y+s • v)) - Φ (u,e • y)) =ᶠ[𝓝 q]
      fun u ↦ (e*s) * zoomSegmentPhase Ψ (e,((u,y),(s,v))) := by
    filter_upwards [hO.mem_nhds hq] with u hu
    exact hgap u hu
  have hd : DifferentiableAt ℝ (fun u ↦ zoomSegmentPhase Ψ (e,((u,y),(s,v)))) q := by
    have hc : ContDiff ℝ ∞ (fun u : E ↦ (e,((u,y),(s,v)))) :=
      contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    have hm : (e,((q,y),(s,v))) ∈ Ioo (-δ) δ ×ˢ angularSegmentDomain O B :=
      ⟨heI,hq,hy,hz⟩
    exact ((hH.contDiffAt ((isOpen_Ioo.prod hV).mem_nhds hm)).comp q
      hc.contDiffAt).differentiableAt (by simp)
  have hh := heq.fderiv_eq (𝕜 := ℝ)
  change _ = fderiv ℝ (fun u ↦ (e*s) • zoomSegmentPhase Ψ (e,((u,y),(s,v)))) q at hh
  rw [(hd.hasFDerivAt.const_smul (e*s)).fderiv,hzero,smul_zero] at hh
  rw [hcrit q hq hq₁ (e • y) hx' (e • (y+s • v)) hy' hh, hgap q hq, abs_mul,
    abs_mul, abs_of_pos he]


end Falconer
