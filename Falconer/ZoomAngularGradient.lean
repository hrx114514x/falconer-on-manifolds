import Falconer.ZoomSegmentJets
import Falconer.AngularFlatSeparation

/-! The normalized zoom-segment phase has a uniformly nonzero ambient
angular gradient away from the two flat poles. No sphere derivative or
distance denominator is required. -/
open Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

noncomputable def zoomAngularGradient (Ψ : ℝ × (E × E) → ℝ)
    (e : ℝ) (p : AngularSegmentInput E) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    (fderiv ℝ (fun q : E ↦ zoomSegmentPhase Ψ (e,((q,p.1.2),p.2))) p.1.1)

theorem zoomAngularGradient_uniform_flat {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    {K : Set (AngularSegmentInput E)} (hK : IsCompact K)
    (hKV : K ⊆ angularSegmentDomain O B) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ p ∈ K, ‖p.1.1‖ = 1 →
      ‖zoomAngularGradient Ψ e p -
        (p.2.2 - ⟪p.2.2,p.1.1⟫_ℝ • p.1.1)‖ < η := by
  obtain ⟨hV,hH,hf,_⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  let A := Ioo (-δ) δ ×ˢ angularSegmentDomain O B
  let H := zoomSegmentPhase Ψ
  let J : E →L[ℝ] ℝ × AngularSegmentInput E :=
    (ContinuousLinearMap.inr ℝ ℝ _).comp
      ((ContinuousLinearMap.inl ℝ (E × E) _).comp (ContinuousLinearMap.inl ℝ E E))
  let D : ((ℝ × AngularSegmentInput E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × AngularSegmentInput E) ℝ).flip J
  let g : ℝ × AngularSegmentInput E → E := fun w ↦
    (InnerProductSpace.toDual ℝ E).symm (D (fderiv ℝ H w))
  have hA : IsOpen A := isOpen_Ioo.prod hV
  have hg : ContinuousOn g A :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (D.continuous.comp_continuousOn (hH.continuousOn_fderiv_of_isOpen hA (by simp)))
  have heq (e : ℝ) (p : AngularSegmentInput E) (hw : (e,p) ∈ A) :
      g (e,p) = zoomAngularGradient Ψ e p := by
    let C : E → ℝ × AngularSegmentInput E := fun q ↦ (e,((q,p.1.2),p.2))
    have hc : HasFDerivAt C J p.1.1 := by
      have ha := hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1.1 p.1.2
      have hb := hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2
      have hc' := hasFDerivAt_prodMk_right (𝕜 := ℝ) e p
      exact hc'.comp p.1.1 (hb.comp p.1.1 ha)
    have hh := ((hH.contDiffAt (hA.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hd := (hh.comp p.1.1 hc).fderiv
    change fderiv ℝ (H ∘ C) p.1.1 = D (fderiv ℝ H (e,p)) at hd
    simp only [g,zoomAngularGradient,← hd]
    rfl
  have hcollar : Icc (-(δ/2)) (δ/2) ×ˢ K ⊆ A := by
    intro w hw
    have hi : w.1 ∈ Icc (-(δ/2)) (δ/2) := hw.1
    exact ⟨⟨by linarith [hi.1],by linarith [hi.2]⟩,hKV hw.2⟩
  obtain ⟨ε,hε,hg'⟩ := compact_uniform_parameter_zero_on_collar hK (half_pos hδ)
    (hg.mono hcollar) hη
  refine ⟨min ε (δ/2),lt_min hε (half_pos hδ),?_⟩
  intro e he p hp hq
  have heA : (e,p) ∈ A := hcollar
    ⟨abs_le.mp (he.le.trans (min_le_right _ _)),hp⟩
  have h0A : ((0:ℝ),p) ∈ A := hcollar
    ⟨⟨by linarith,by linarith⟩,hp⟩
  have hloc : (fun q : E ↦ H (0,((q,p.1.2),p.2))) =ᶠ[𝓝 p.1.1]
      (fun q ↦ ⟪p.2.2,radialNormalize q⟫_ℝ) := by
    have hpV := hKV hp
    have hc : Continuous (fun q : E ↦ ((q,p.1.2),p.2)) :=
      (continuous_id.prodMk continuous_const).prodMk continuous_const
    filter_upwards [hc.continuousAt.eventually_mem (hV.mem_nhds hpV)] with q hqp
    exact hf _ hqp
  have hcomp : zoomAngularGradient Ψ 0 p = p.2.2 - ⟪p.2.2,p.1.1⟫_ℝ • p.1.1 := by
    unfold zoomAngularGradient
    rw [show fderiv ℝ (fun q ↦ H (0,((q,p.1.2),p.2))) p.1.1 =
      fderiv ℝ (fun q ↦ ⟪p.2.2,radialNormalize q⟫_ℝ) p.1.1 from hloc.fderiv_eq]
    exact flat_radial_phase_gradient hq p.2.2
  have hb := hg' e (he.trans_le (min_le_left _ _)) p hp
  rwa [dist_eq_norm,heq e p heA,heq 0 p h0A,hcomp] at hb

/-- Compact-uniform angular exclusion outside a chosen pair of chordal
caps about the signed displacement directions. This applies at zero
displacement as well, using the direction parameter of the blow-up. -/
theorem zoomAngularGradient_off_flat_caps {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    {K : Set (AngularSegmentInput E)} (hK : IsCompact K)
    (hKV : K ⊆ angularSegmentDomain O B) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ p ∈ K, ‖p.1.1‖ = 1 → ‖p.2.2‖ = 1 →
      ρ < ‖p.1.1 - p.2.2‖ → ρ < ‖p.1.1 + p.2.2‖ →
      ρ/4 < ‖zoomAngularGradient Ψ e p‖ := by
  obtain ⟨ε,hε,H⟩ := zoomAngularGradient_uniform_flat hδ hO hB hcB hΨ hflat hK hKV
    (show 0 < ρ/4 by positivity)
  refine ⟨ε,hε,?_⟩
  intro e he p hp hq hv hneg hpos
  by_contra! hs
  rcases angular_two_flat_caps_of_gradient_error hv hq (H e he p hp hq).le hs with h | h
  · linarith
  · linarith

end Falconer
