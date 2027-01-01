import Falconer.ZoomSegmentJets
import Falconer.GnomonicFlatHessian
import Falconer.FiberGradientJets

/-! Uniform transverse Hessians of the normalized zoomed phase on a
compact family of unit poles and transverse frames. Frame variables live
in the continuous linear map space; the differentiation is only in the
last, transverse variable. -/
open Set Metric
open scoped InnerProductSpace ContDiff
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

abbrev GnomonicZoomParams (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (E × (V →L[ℝ] E)) × (E × ℝ)

noncomputable def zoomGnomonicInput
    (w : ℝ × GnomonicZoomParams E V × V) : ℝ × AngularSegmentInput E :=
  let a := w.2.1.1.1
  let T := w.2.1.1.2
  let y := w.2.1.2.1
  let r := w.2.1.2.2
  let u := w.2.2
  (w.1,((gnomonicFlatScalar u • (a + T u),y),(r,a)))

omit [FiniteDimensional ℝ E] [CompleteSpace V] in
theorem contDiff_zoomGnomonicInput :
    ContDiff ℝ ∞ (zoomGnomonicInput : ℝ × GnomonicZoomParams E V × V → _) := by
  let a : ℝ × GnomonicZoomParams E V × V → E := fun w ↦ w.2.1.1.1
  let T : ℝ × GnomonicZoomParams E V × V → V →L[ℝ] E := fun w ↦ w.2.1.1.2
  let y : ℝ × GnomonicZoomParams E V × V → E := fun w ↦ w.2.1.2.1
  let r : ℝ × GnomonicZoomParams E V × V → ℝ := fun w ↦ w.2.1.2.2
  let u : ℝ × GnomonicZoomParams E V × V → V := fun w ↦ w.2.2
  have hp : ContDiff ℝ ∞ (fun w : ℝ × GnomonicZoomParams E V × V ↦ w.2.1) :=
    contDiff_fst.comp contDiff_snd
  have ha : ContDiff ℝ ∞ a := (contDiff_fst.comp contDiff_fst).comp hp
  have hT : ContDiff ℝ ∞ T := (contDiff_snd.comp contDiff_fst).comp hp
  have hy : ContDiff ℝ ∞ y := (contDiff_fst.comp contDiff_snd).comp hp
  have hr : ContDiff ℝ ∞ r := (contDiff_snd.comp contDiff_snd).comp hp
  have hu : ContDiff ℝ ∞ u := contDiff_snd.comp contDiff_snd
  change ContDiff ℝ ∞ (fun w : ℝ × GnomonicZoomParams E V × V ↦
    (w.1,((gnomonicFlatScalar (u w) • (a w + (T w) (u w)),y w),(r w,a w))))
  exact contDiff_fst.prodMk
    ((((gnomonicFlatScalar_contDiff.comp hu).smul (ha.add (hT.clm_apply hu))).prodMk hy).prodMk
      (hr.prodMk ha))

noncomputable def zoomGnomonicGradient (Ψ : ℝ × (E × E) → ℝ)
    (e : ℝ) (p : GnomonicZoomParams E V) (u : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    (fderiv ℝ (fun v ↦ zoomSegmentPhase Ψ (zoomGnomonicInput (e,p,v))) u)

/-- An arbitrary tolerance is needed to enter the local square-root chart. -/
theorem exists_zoomGnomonic_hessian_cap_of_tolerance {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hSphere : ∀ q : E, ‖q‖ = 1 → q ∈ O)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0:ℝ), ∀ (K : Set (GnomonicZoomParams E V × V)), IsCompact K →
      (∀ w ∈ K, w.2 ∈ closedBall (0:V) ρ ∧ ‖w.1.1.1‖ = 1 ∧
        (∃ T : V →ₗᵢ[ℝ] E, T.toContinuousLinearMap = w.1.1.2 ∧
          ∀ u, ⟪w.1.1.1,T u⟫_ℝ = 0) ∧
        w.1.2.1 ∈ B ∧ w.1.2.1 + w.1.2.2 • w.1.1.1 ∈ B) →
      ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ w ∈ K,
        ‖fderiv ℝ (zoomGnomonicGradient Ψ e w.1) w.2 + ContinuousLinearMap.id ℝ V‖ < η := by
  obtain ⟨ρ,hρ,hHflat⟩ := exists_gnomonicFlatGradient_hessian_cap (E := V)
    (η := η / 2) (half_pos hη)
  refine ⟨ρ,hρ,?_⟩
  intro K hK hKdata
  obtain ⟨hV,hS,h0,_⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  let A := (zoomGnomonicInput : ℝ × GnomonicZoomParams E V × V → _) ⁻¹'
    (Ioo (-δ) δ ×ˢ angularSegmentDomain O B)
  let F := zoomSegmentPhase Ψ ∘ (zoomGnomonicInput : ℝ × GnomonicZoomParams E V × V → _)
  have hA : IsOpen A := (isOpen_Ioo.prod hV).preimage
    contDiff_zoomGnomonicInput.continuous
  have hF : ContDiffOn ℝ ∞ F A :=
    hS.comp contDiff_zoomGnomonicInput.contDiffOn (fun _ h ↦ h)
  have hgeom (w : GnomonicZoomParams E V × V) (hw : w ∈ K) (u : V) (e : ℝ) :
      zoomGnomonicInput (e,w.1,u) ∈ Ioo (-δ) δ ×ˢ angularSegmentDomain O B
        ↔ e ∈ Ioo (-δ) δ := by
    obtain ⟨_,ha,⟨T,hT,hort⟩,hy,hz⟩ := hKdata w hw
    have he : gnomonicFlatScalar u • (w.1.1.1 + w.1.1.2 u) =
        gnomonicChart w.1.1.1 T u := by rw [← hT]; rfl
    constructor
    · exact fun h ↦ h.1
    · intro h
      have hunit : ‖gnomonicFlatScalar u • (w.1.1.1 + w.1.1.2 u)‖ = 1 := by
        rw [he]
        exact norm_gnomonicChart _ _ ha hort u
      exact ⟨h, hSphere _ hunit,hy,hz⟩
  have hcollar : Icc (-(δ/2)) (δ/2) ×ˢ K ⊆ A := by
    rintro ⟨e,w⟩ hw
    have hi : e ∈ Icc (-(δ/2)) (δ/2) := hw.1
    exact (hgeom w hw.2 w.2 e).mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
  obtain ⟨ε,hε,H⟩ := compact_uniform_fiber_hessian hA hF hK (half_pos hδ) hcollar
    (η := η / 2) (half_pos hη)
  refine ⟨ε,hε,?_⟩
  intro e he w hw
  have hfl : zoomGnomonicGradient Ψ 0 w.1 = gnomonicFlatGradient := by
    obtain ⟨_,ha,⟨T,hT,hort⟩,_,_⟩ := hKdata w hw
    have hfun : (fun v ↦ zoomSegmentPhase Ψ (zoomGnomonicInput (0,w.1,v))) =
        fun v ↦ ⟪w.1.1.1,gnomonicChart w.1.1.1 T v⟫_ℝ := by
      funext v
      have hm := (hgeom w hw v 0).mpr ⟨neg_lt_zero.mpr hδ,hδ⟩
      have H := h0 _ hm.2
      have he' : gnomonicFlatScalar v • (w.1.1.1 + w.1.1.2 v) =
          gnomonicChart w.1.1.1 T v := by rw [← hT]; rfl
      change _ = ⟪w.1.1.1,radialNormalize (gnomonicFlatScalar v • (w.1.1.1 + w.1.1.2 v))⟫_ℝ at H
      rw [he'] at H
      simpa [radialNormalize,norm_gnomonicChart _ _ ha hort v] using H
    funext u
    unfold zoomGnomonicGradient
    rw [hfun]
    exact gnomonicPole_inner_gradient _ _ ha hort _
  have hclose : ‖fderiv ℝ (zoomGnomonicGradient Ψ e w.1) w.2 -
      fderiv ℝ (zoomGnomonicGradient Ψ 0 w.1) w.2‖ < η / 2 := H e he w hw
  rw [hfl] at hclose
  have hf := hHflat w.2 (hKdata w hw).1
  have ht := norm_add_le
    (fderiv ℝ (zoomGnomonicGradient Ψ e w.1) w.2 - fderiv ℝ gnomonicFlatGradient w.2)
    (fderiv ℝ gnomonicFlatGradient w.2 + ContinuousLinearMap.id ℝ V)
  rw [← add_assoc,sub_add_cancel] at ht
  linarith

theorem exists_zoomGnomonic_hessian_cap {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hSphere : ∀ q : E, ‖q‖ = 1 → q ∈ O)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ) :
    ∃ ρ > (0:ℝ), ∀ (K : Set (GnomonicZoomParams E V × V)), IsCompact K →
      (∀ w ∈ K, w.2 ∈ closedBall (0:V) ρ ∧ ‖w.1.1.1‖ = 1 ∧
        (∃ T : V →ₗᵢ[ℝ] E, T.toContinuousLinearMap = w.1.1.2 ∧
          ∀ u, ⟪w.1.1.1,T u⟫_ℝ = 0) ∧
        w.1.2.1 ∈ B ∧ w.1.2.1 + w.1.2.2 • w.1.1.1 ∈ B) →
      ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ w ∈ K,
        ‖fderiv ℝ (zoomGnomonicGradient Ψ e w.1) w.2 + ContinuousLinearMap.id ℝ V‖ < 1/2 :=
  exists_zoomGnomonic_hessian_cap_of_tolerance hδ hO hB hcB hSphere hΨ hflat
    (η := 1/2) (by norm_num)

end Falconer
