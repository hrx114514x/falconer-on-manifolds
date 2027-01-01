import Falconer.SmoothPatchLocalPhaseRank
import Falconer.SmoothPatchMixedCollar

/-! Actual local chart-coordinate mixed rank, derived from the ambient
distance phase and the chart differentials by the chain rule. -/

open Set Filter Metric
open scoped Topology ContDiff
namespace Falconer

variable {E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The radial row of the chart-composed phase is the ambient radial
row applied to the chart tangent. -/
theorem smoothPatch_chart_radial_row
    (f : E × E → ℝ) (ψ : V → E) (χ : W → E) (u : V) (v : W)
    (C : V →L[ℝ] E) (hC : HasFDerivAt ψ C u)
    (hf : DifferentiableAt ℝ f (ψ u,χ v)) (h : V) :
    fderiv ℝ (fun a => f (ψ a,χ v)) u h =
      fderiv ℝ (fun x => f (x,χ v)) (ψ u) (C h) := by
  have ha := hf.hasFDerivAt.comp (ψ u)
    ((hasFDerivAt_id (𝕜 := ℝ) (ψ u)).prodMk (hasFDerivAt_const (𝕜 := ℝ) (χ v) (ψ u)))
  change HasFDerivAt (fun x => f (x,χ v)) _ (ψ u) at ha
  have hb := ha.comp u hC
  change fderiv ℝ ((fun x => f (x,χ v)) ∘ ψ) u h = _
  rw [ha.fderiv,hb.fderiv]
  rfl

/-- For a fixed first endpoint, the chart pin covector on a coordinate
direction is the ambient pin covector on the actual tangent vector. -/
theorem smoothPatch_chart_pin_row
    (f : E × E → ℝ) (χ : W → E) (x : E) (v : W)
    (K : W →L[ℝ] E) (hK : HasFDerivAt χ K v)
    (hf : DifferentiableAt ℝ f (x,χ v)) (w : W) :
    fderiv ℝ (fun b => f (x,χ b)) v w =
      fderiv ℝ (fun y => f (x,y)) (χ v) (K w) := by
  have ha := hf.hasFDerivAt.comp (χ v)
    ((hasFDerivAt_const (𝕜 := ℝ) x (χ v)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (χ v)))
  change HasFDerivAt (fun y => f (x,y)) _ (χ v) at ha
  have hb := ha.comp v hK
  change fderiv ℝ ((fun y => f (x,y)) ∘ χ) v w = _
  rw [ha.fderiv,hb.fderiv]
  rfl

/-- The genuine mixed scalar row of the composed phase differentiates
the pin covector identity on a neighborhood, not just at one anchor.
The pin tangent K w is constant in the first endpoint derivative. -/
theorem smoothPatch_chart_spatial_row
    (f : E × E → ℝ) (T : Set (E × E)) (hT : IsOpen T)
    (hf : ContDiffOn ℝ ∞ f T)
    (ψ : V → E) (χ : W → E) (u : V) (v : W)
    (C : V →L[ℝ] E) (K : W →L[ℝ] E)
    (hC : HasFDerivAt ψ C u) (hK : HasFDerivAt χ K v)
    (huv : (ψ u,χ v) ∈ T) (h : V) (w : W) :
    fderiv ℝ (fun a => fderiv ℝ (fun b => f (ψ a,χ b)) v w) u h =
      fderiv ℝ (fun x => fderiv ℝ (fun y => f (x,y)) (χ v) (K w)) (ψ u) (C h) := by
  let g : E → ℝ := fun x => fderiv ℝ (fun y => f (x,y)) (χ v) (K w)
  have hpartial := smoothPatch_partial_right_smooth f hT hf
  have hg : ContDiffAt ℝ ∞ g (ψ u) := by
    have hmap : ContDiffAt ℝ ∞ (fun x : E => (x,χ v)) (ψ u) :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact ((hpartial.contDiffAt (hT.mem_nhds huv)).comp (ψ u) hmap).clm_apply contDiffAt_const
  have hgd : DifferentiableAt ℝ g (ψ u) := hg.differentiableAt (by simp)
  have he : (fun a => fderiv ℝ (fun b => f (ψ a,χ b)) v w) =ᶠ[𝓝 u] g ∘ ψ := by
    have hp : ContinuousAt (fun a : V => (ψ a,χ v)) u :=
      hC.continuousAt.prodMk continuousAt_const
    filter_upwards [hp.eventually_mem (hT.mem_nhds huv)] with a ha
    exact smoothPatch_chart_pin_row f χ (ψ a) v K hK
      ((hf.contDiffAt (hT.mem_nhds ha)).differentiableAt (by simp)) w
  rw [he.fderiv_eq,(hgd.hasFDerivAt.comp u hC).fderiv]
  rfl

/-- A local smooth joint ambient phase remains genuinely smooth in the
smaller product of chart parameters. -/
theorem smoothPatch_chart_phase_smooth
    (f : E × E → ℝ) (T : Set (E × E)) (hf : ContDiffOn ℝ ∞ f T)
    (ψ : V → E) (χ : W → E) (u : V) (v : W) (a : ℝ)
    (hψ : ContDiffOn ℝ ∞ ψ (ball u a)) (hχ : ContDiffOn ℝ ∞ χ (ball v a))
    (hmap : MapsTo (fun p : V × W => (ψ p.1,χ p.2)) (ball u a ×ˢ ball v a) T) :
    ContDiffOn ℝ ∞ (fun p : V × W => f (ψ p.1,χ p.2)) (ball u a ×ˢ ball v a) :=
  hf.comp ((hψ.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk
    (hχ.comp contDiff_snd.contDiffOn (fun _ hp => hp.2))) hmap

/-- Pull the radial and mixed spatial kernel test into true chart
variables. Rank of the ambient rows is only needed on the image of the
first chart tangent; the second chart derivative reaches every vector
of the actual pin tangent plane. -/
theorem smoothPatch_chart_scalar_rank
    (f : E × E → ℝ) (T : Set (E × E)) (hT : IsOpen T)
    (hf : ContDiffOn ℝ ∞ f T)
    (ψ : V → E) (χ : W → E) (u : V) (v : W)
    (C : V →L[ℝ] E) (K : W →L[ℝ] E)
    (hC : HasFDerivAt ψ C u) (hK : HasFDerivAt χ K v)
    (huv : (ψ u,χ v) ∈ T)
    (P H : Submodule ℝ E)
    (hCi : Function.Injective C) (hCP : ∀ a, C a ∈ P)
    (hKH : ∀ η ∈ H, ∃ w, K w = η)
    (hRank : ∀ z ∈ P, fderiv ℝ (fun x => f (x,χ v)) (ψ u) z = 0 →
      (∀ η ∈ H, fderiv ℝ (fun x => fderiv ℝ (fun y => f (x,y)) (χ v) η) (ψ u) z = 0) →
      z = 0) :
    ∀ a : V, fderiv ℝ (fun b => f (ψ b,χ v)) u a = 0 →
      (∀ w, fderiv ℝ (fun b => fderiv ℝ (fun c => f (ψ b,χ c)) v w) u a = 0) →
      a = 0 := by
  intro a ha hrow
  apply hCi
  rw [map_zero]
  apply hRank _ (hCP a)
  · rw [← smoothPatch_chart_radial_row f ψ χ u v C hC
        ((hf.contDiffAt (hT.mem_nhds huv)).differentiableAt (by simp)) a]
    exact ha
  · intro η hη
    obtain ⟨w,rfl⟩ := hKH η hη
    rw [← smoothPatch_chart_spatial_row f T hT hf ψ χ u v C K hC hK huv a w]
    exact hrow w

/-- Apply the ambient reverse-Gauss rank test on the actual Exp image
to the exact chart-composed distance phase. The true bundled mixed
derivative for every nonzero frequency is injective. -/
theorem smoothPatch_metric_chart_bundled_rank
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [HasContDiffBump U] [ProperSpace U] [HasContDiffBump Z] [ProperSpace Z]
    (G : M → M →L[ℝ] M) (Log : M × M → M)
    (T : Set (M × M)) (hT : IsOpen T)
    (hf : ContDiffOn ℝ ∞ (fun p : M × M => coordinateMetricSpeed G p.2 (Log (p.2,p.1))) T)
    (ψ : U → M) (χ : Z → M) (u : U) (v : Z) (a : ℝ) (ha : 0 < a)
    (C : U →L[ℝ] M) (K : Z →L[ℝ] M) (D : M →L[ℝ] M) (H : Submodule ℝ M)
    (hC : HasFDerivAt ψ C u) (hK : HasFDerivAt χ K v)
    (hCi : Function.Injective C) (hCT : ∀ t, C t ∈ H.map D.toLinearMap)
    (hKH : ∀ η ∈ H, ∃ w, K w = η)
    (hψ : ContDiffOn ℝ ∞ ψ (ball u a)) (hχ : ContDiffOn ℝ ∞ χ (ball v a))
    (hmap : MapsTo (fun p : U × Z => (ψ p.1,χ p.2)) (ball u a ×ˢ ball v a) T)
    (hRank : ∀ h₁ ∈ H.map D.toLinearMap, ∀ h₂ ∈ H.map D.toLinearMap,
      fderiv ℝ (fun x => coordinateMetricSpeed G (χ v) (Log (χ v,x))) (ψ u) h₁ =
        fderiv ℝ (fun x => coordinateMetricSpeed G (χ v) (Log (χ v,x))) (ψ u) h₂ →
      (∀ η ∈ H,
        fderiv ℝ (fun x => fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,x))) (χ v) η) (ψ u) h₁ =
        fderiv ℝ (fun x => fderiv ℝ
          (fun q => coordinateMetricSpeed G q (Log (q,x))) (χ v) η) (ψ u) h₂) →
        h₁ = h₂)
    (τ : ℝ) (hτ : τ ≠ 0) :
    Function.Injective (patchBundledMixed
      (fun p : U × Z => coordinateMetricSpeed G (χ p.2) (Log (χ p.2,ψ p.1))) u v τ) := by
  let f : M × M → ℝ := fun p => coordinateMetricSpeed G p.2 (Log (p.2,p.1))
  have hfs := smoothPatch_chart_phase_smooth f T hf ψ χ u v a hψ hχ hmap
  apply patchBundledMixed_local_rank (fun p : U × Z => f (ψ p.1,χ p.2)) u v a ha hfs _ τ hτ
  apply smoothPatch_chart_scalar_rank f T hT hf ψ χ u v C K hC hK
    (hmap (show (u,v) ∈ ball u a ×ˢ ball v a from ⟨mem_ball_self ha,mem_ball_self ha⟩)) (H.map D.toLinearMap) H hCi hCT hKH
  intro z hz hr hs
  apply hRank z hz 0 (Submodule.zero_mem _)
  · simpa only [map_zero] using hr
  · intro η hη
    simpa only [map_zero] using hs η hη

end Falconer
