import Falconer.SmoothPatchCutoffTest
import Falconer.SmoothPatchMixedCollar
import Falconer.SmoothPatchFrequencyWindows

/-! The true mixed derivative of τF is local in the unscaled
distance phase. A compactly supported extension agreeing near the
spatial anchor preserves the actual bundled derivative for every τ,
not merely pointwise values or one selected frequency. -/
open Set Metric Filter
open scoped Topology ContDiff
namespace Falconer
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def patchBundledMixed (f : E × F → ℝ) (u : E) (v : F) (τ : ℝ) :
    E →L[ℝ] ((F × ℝ) →L[ℝ] ℝ) :=
  fderiv ℝ (fun x => fderiv ℝ (fun p : F × ℝ => p.2 * f (x,p.1)) (v,τ)) u

theorem patchBundledMixed_eventuallyEq
    (f g : E × F → ℝ) (u : E) (v : F) (he : f =ᶠ[𝓝 (u,v)] g)
    (τ : ℝ) : patchBundledMixed f u v τ = patchBundledMixed g u v τ := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  unfold patchBundledMixed
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU] with x hx
  apply Filter.EventuallyEq.fderiv_eq
  have heV : ∀ᶠ p : F × ℝ in 𝓝 (v,τ), p.1 ∈ V :=
    continuous_fst.continuousAt.tendsto hV
  filter_upwards [heV] with p hp
  exact congrArg (p.2 * ·) (hUV ⟨hx,hp⟩)

theorem patchBundledMixed_local_extension
    [HasContDiffBump E] [ProperSpace E]
    [HasContDiffBump F] [ProperSpace F]
    (f : E × F → ℝ) (u : E) (v : F) (r s H : ℝ)
    (hr : 0 < r) (hrs : r < s) (hsH : s < H)
    (hf : ContDiffOn ℝ ∞ f (ball u H ×ˢ ball v H)) :
    ∃ g : E × F → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ p ∈ closedBall u r ×ˢ closedBall v r, g =ᶠ[𝓝 p] f) ∧
      ∀ τ, patchBundledMixed g u v τ = patchBundledMixed f u v τ := by
  obtain ⟨g,hg,_,hgc,hgerm⟩ := smoothPatch_extend_product_phase u v ((r+s)/2) s H
    (by linarith) (by linarith) hsH f hf
  have h : ∀ p ∈ closedBall u r ×ˢ closedBall v r, g =ᶠ[𝓝 p] f := by
    intro p hp
    exact hgerm p ⟨closedBall_subset_ball (by linarith) hp.1,
      closedBall_subset_ball (by linarith) hp.2⟩
  refine ⟨g,hg,hgc,h,?_⟩
  intro τ
  exact patchBundledMixed_eventuallyEq g f u v
    (h (u,v) ⟨mem_closedBall_self hr.le,mem_closedBall_self hr.le⟩) τ


/-- The genuine twice differentiated output covector is smooth in the
input for a C∞ joint phase. -/
theorem patchPartialCovector_smooth
    (f : E × F → ℝ) (hf : ContDiff ℝ ∞ f) (v : F) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ (fun y => f (x,y)) v) := by
  have he (x : E) : fderiv ℝ (fun y => f (x,y)) v =
      (fderiv ℝ f (x,v)).comp (ContinuousLinearMap.inr ℝ E F) := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) x v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v)
    exact (((hf.differentiable (by simp) (x,v)).hasFDerivAt).comp v h).fderiv
  simp_rw [he]
  exact (((hf.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)).clm_comp contDiff_const)

/-- The actual radial and spatial scalar rows with zero common kernel
suffice to obtain bundled rank for all nonzero shell frequencies. -/
theorem patchBundledMixed_global_rank
    (f : E × F → ℝ) (hf : ContDiff ℝ ∞ f) (u : E) (v : F)
    (hRank : ∀ h : E, fderiv ℝ (fun x => f (x,v)) u h = 0 →
      (∀ w, fderiv ℝ (fun x => fderiv ℝ (fun y => f (x,y)) v w) u h = 0) → h = 0)
    (τ : ℝ) (hτ : τ ≠ 0) : Function.Injective (patchBundledMixed f u v τ) := by
  unfold patchBundledMixed
  apply smoothPatch_scaled_bundled_rank (fun x y => f (x,y)) u v τ hτ
  · exact Eventually.of_forall fun x =>
      ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) v
  · intro w
    exact ((patchPartialCovector_smooth f hf v).clm_apply contDiff_const).differentiable (by simp) u
  · exact hRank
  · let φ : E × (F × ℝ) → ℝ := fun p => p.2.2 * f (p.1,p.2.1)
    have hφ : ContDiff ℝ ∞ φ := contDiff_snd.snd.mul
      (hf.comp (contDiff_fst.prodMk contDiff_snd.fst))
    exact (patchPartialCovector_smooth φ hφ (v,τ)).differentiable (by simp) u


theorem patchScalarRows_eventuallyEq
    (f g : E × F → ℝ) (u : E) (v : F) (he : f =ᶠ[𝓝 (u,v)] g) :
    (fderiv ℝ (fun x => f (x,v)) u = fderiv ℝ (fun x => g (x,v)) u) ∧
      ∀ w : F, fderiv ℝ (fun x => fderiv ℝ (fun y => f (x,y)) v w) u =
        fderiv ℝ (fun x => fderiv ℝ (fun y => g (x,y)) v w) u := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp he
  refine ⟨?_,fun w => ?_⟩
  · apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU] with x hx
    exact hUV ⟨hx,mem_of_mem_nhds hV⟩
  · apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hU] with x hx
    have h : (fun y => f (x,y)) =ᶠ[𝓝 v] fun y => g (x,y) := by
      filter_upwards [hV] with y hy
      exact hUV ⟨hx,hy⟩
    rw [h.fderiv_eq]

/-- For a genuinely local distance phase, both scalar rows and the
bundled row are preserved by the same cutoff extension. -/
theorem patchBundledMixed_local_rank
    [HasContDiffBump E] [ProperSpace E]
    [HasContDiffBump F] [ProperSpace F]
    (f : E × F → ℝ) (u : E) (v : F) (H : ℝ) (hH : 0 < H)
    (hf : ContDiffOn ℝ ∞ f (ball u H ×ˢ ball v H))
    (hRank : ∀ h : E, fderiv ℝ (fun x => f (x,v)) u h = 0 →
      (∀ w, fderiv ℝ (fun x => fderiv ℝ (fun y => f (x,y)) v w) u h = 0) → h = 0)
    (τ : ℝ) (hτ : τ ≠ 0) : Function.Injective (patchBundledMixed f u v τ) := by
  obtain ⟨g,hg,_,hgc,hgerm⟩ := smoothPatch_extend_product_phase u v (H/4) (H/2) H
    (by linarith) (by linarith) (by linarith) f hf
  have he := hgerm (u,v) ⟨mem_ball_self (by linarith),mem_ball_self (by linarith)⟩
  obtain ⟨h1,h2⟩ := patchScalarRows_eventuallyEq g f u v he
  rw [← patchBundledMixed_eventuallyEq g f u v he τ]
  apply patchBundledMixed_global_rank g hg u v _ τ hτ
  intro h hr hs
  apply hRank h
  · rwa [← h1]
  · intro w
    rw [← h2]
    exact hs w

end Falconer
