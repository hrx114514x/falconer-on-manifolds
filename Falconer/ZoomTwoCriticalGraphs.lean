import Falconer.TwoCriticalGraphs
import Falconer.AngularStationarityBridge
import Falconer.TangentChordGap
import Falconer.NormalizedSegmentOdd

open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

noncomputable def zoomSegmentAngular (Ψ : ℝ × (E × E) → ℝ)
    (ε : ℝ) (y : E) (s : ℝ) (θ : E) (w : E) : ℝ :=
  zoomSegmentPhase Ψ (ε,((w,y),(s,θ)))

/-- All angular critical points of the actual blown-up segment phase are
the two chart points when a supplied fixed chart admits the positive cap
and its unique root, and the flat derivative error holds on the unit sphere.
The exact same statement covers the diagonal parameter s = 0. -/
theorem zoomSegmentAngular_twoCritical_of_fixedCap
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ ε s : ℝ} {y θ e : E}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (ε,(q₁,x)) = Ψ (ε,(q₂,x)))
    (hodd : ∀ q ∈ O, -q ∈ O → ∀ x ∈ R, Ψ (ε,(-q,x)) = -Ψ (ε,(q,x)))
    (hε : ε ∈ Ioo (-δ) δ) (hy : y ∈ R) (hy' : y + s • θ ∈ R)
    (he : ‖e‖ = 1) (hθ : ‖θ‖ = 1)
    (T : V →ₗᵢ[ℝ] E) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    {b : V} {r ρ : ℝ} (hρ : 0 < ρ)
    (hb : b ∈ ball (0 : V) r)
    (hρe : ρ + ‖θ-e‖ ≤ 1/2) (hsmall : (8/7 : ℝ) * (ρ + ‖θ-e‖) < r)
    (herror : ∀ w, ‖w‖ = 1 →
      ‖zoomAngularGradient Ψ ε ((w,y),(s,θ)) - (θ - ⟪θ,w⟫_ℝ • w)‖ ≤ ρ/4)
    (huniq : ∀ u ∈ ball (0 : V) r,
      fderiv ℝ (zoomSegmentAngular Ψ ε y s θ ∘ gnomonicChart e T) u = 0 ↔ u = b) :
    ∀ w, ‖w‖ = 1 →
      (zoomAngularGradient Ψ ε ((w,y),(s,θ)) = 0 ↔
      w = gnomonicChart e T b ∨ w = -gnomonicChart e T b) := by
  let f := zoomSegmentAngular Ψ ε y s θ
  let G := fun w => zoomAngularGradient Ψ ε ((w,y),(s,θ))
  obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  have hd (w : E) (hw : w ∈ O) : DifferentiableAt ℝ f w := by
    have hm : MapsTo (fun w : E => (ε,((w,y),(s,θ)))) O
        (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) := fun q hq => ⟨hε,hq,hy,hy'⟩
    have hs : ContDiff ℝ ∞ (fun w : E => (ε,((w,y),(s,θ)))) :=
      contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    exact ((hZ.comp hs.contDiffOn hm).contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y + (t*s) • θ ∈ R := by
    have hc := hcR hy hy' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hc
    simpa only [mul_smul] using hc
  have hGeq (w : E) : G w = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f w) := rfl
  apply angularCritical_exact_two_of_fixedCap G e θ T he ho honto
    (f ∘ gnomonicChart e T) hb hρe hsmall _ _ _ huniq
  · intro w hw hzero
    by_contra! hs
    have hρ' : ρ ≤ 1 := by linarith [norm_nonneg (θ-e)]
    have hDf : fderiv ℝ f w = 0 := by
      apply (InnerProductSpace.toDual ℝ E).symm.injective
      simpa only [map_zero, ← hGeq] using hzero
    have hg := tangentChordGap_positive hθ hw hρ hρ' hs.1.le hs.2.le
      (η := ρ/4) le_rfl (fderiv ℝ f w) (by
        intro v hv
        have hn : ‖θ - ⟪θ,w⟫_ℝ • w‖ ≤ ρ/4 := by
          have he := herror w hw
          change ‖G w - (θ - ⟪θ,w⟫_ℝ • w)‖ ≤ ρ/4 at he
          simpa only [hzero,zero_sub,norm_neg] using he
        have he : ⟪θ - ⟪θ,w⟫_ℝ • w,v⟫_ℝ = ⟪θ,v⟫_ℝ := by
          rw [inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]
        rw [hDf,ContinuousLinearMap.zero_apply,zero_sub,abs_neg,← he]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
    rw [hDf,ContinuousLinearMap.zero_apply] at hg
    nlinarith [sq_pos_of_ne_zero hρ.ne']
  · intro w hw
    have hwO := hSphere w hw
    have hmO := hSphere (-w) (by simpa only [norm_neg] using hw)
    have hneg : (fun v => f (-v)) =ᶠ[𝓝 w] (fun v => -f v) := by
      filter_upwards [hO.mem_nhds hwO, (continuous_neg.continuousAt (x := w)).eventually_mem
        (hO.mem_nhds hmO)] with z hz hzn
      exact zoomSegmentPhase_neg_pole hO hR hΨ (hodd z hz hzn) hε hz hzn hseg
    rw [hGeq,hGeq,angular_fderiv_even_of_locally_odd (hd w hwO) (hd (-w) hmO) hneg]
  · intro u _
    let w := gnomonicChart e T u
    have hw := norm_gnomonicChart e T he ho u
    have ht := zoomAngularGradient_tangent hδ hO hR hcR hΨ hflat hinv hε
      (hSphere w hw) hy hy'
    exact zoomAngularGradient_eq_zero_iff_gnomonic_stationary Ψ ε s y θ e T he ho honto u
      (hd w (hSphere w hw)) ht

end Falconer
