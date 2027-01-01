import Falconer.FixedFrameHessian
import Falconer.ZoomTwoCriticalGraphs
import Falconer.GnomonicCriticalWitness

/-! Uniform curvature on a single fixed frame with independently varying
spatial displacement direction. One may use finitely many such frames. -/
open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

abbrev FixedFrameSegment (E : Type) := E × ℝ × E

noncomputable def fixedFrameZoomScalar (Ψ : ℝ × (E × E) → ℝ) (e : E)
    (T : V →ₗᵢ[ℝ] E) (w : ℝ × FixedFrameSegment E × V) : ℝ :=
  zoomSegmentAngular Ψ w.1 w.2.1.1 w.2.1.2.1 w.2.1.2.2 (gnomonicChart e T w.2.2)

noncomputable def fixedFrameZoomGradient (Ψ : ℝ × (E × E) → ℝ) (e : E)
    (T : V →ₗᵢ[ℝ] E) (a : ℝ) (p : FixedFrameSegment E) (v : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    (fderiv ℝ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) v)

/-- On the actual quotient, a fixed frame compares uniformly to the flat
Hessian of the varying displacement direction, including at s = 0. -/
theorem fixedFrameZoom_hessian_uniform_flat
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    {K : Set (FixedFrameSegment E × V)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1.1 ∈ R ∧ p.1.1 + p.1.2.1 • p.1.2.2 ∈ R)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ a, |a| < ε → ∀ p ∈ K,
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T a p.1) p.2 -
        fderiv ℝ (fixedFrameGradient e T p.1.2.2) p.2‖ < η := by
  obtain ⟨hDom,hZ,h0,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  let M : (ℝ × FixedFrameSegment E × V) → ℝ × AngularSegmentInput E :=
    fun w => (w.1,((gnomonicChart e T w.2.2,w.2.1.1),(w.2.1.2.1,w.2.1.2.2)))
  have hM : ContDiff ℝ ∞ M := by
    change ContDiff ℝ ∞ (fun w : ℝ × FixedFrameSegment E × V =>
      (w.1,((gnomonicChart e T w.2.2,w.2.1.1),(w.2.1.2.1,w.2.1.2.2))))
    have he₁ : ContDiff ℝ ∞ (fun w : ℝ × FixedFrameSegment E × V => gnomonicChart e T w.2.2) :=
      (gnomonicChart_contDiff e T).comp (contDiff_snd.comp contDiff_snd)
    exact contDiff_fst.prodMk ((he₁.prodMk (contDiff_fst.comp (contDiff_fst.comp contDiff_snd))).prodMk
      (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)))
  let S := M ⁻¹' (Ioo (-δ) δ ×ˢ angularSegmentDomain O R)
  have hS : IsOpen S := (isOpen_Ioo.prod hDom).preimage hM.continuous
  have hF : ContDiffOn ℝ ∞ (fixedFrameZoomScalar Ψ e T) S :=
    hZ.comp hM.contDiffOn (fun _ h => h)
  have hall (q : FixedFrameSegment E) (hq : q.1 ∈ R ∧ q.1 + q.2.1 • q.2.2 ∈ R)
      (a : ℝ) (ha : a ∈ Ioo (-δ) δ) (v : V) :
      M (a,q,v) ∈ Ioo (-δ) δ ×ˢ angularSegmentDomain O R :=
    ⟨ha,hSphere _ (norm_gnomonicChart e T he ho v),hq.1,hq.2⟩
  have hcollar : Icc (-(δ/2)) (δ/2) ×ˢ K ⊆ S := by
    rintro ⟨a,p⟩ hp
    have hl : -(δ/2) ≤ a ∧ a ≤ δ/2 := hp.1
    exact hall p.1 (hends p hp.2) a ⟨by linarith [hl.1],by linarith [hl.2]⟩ p.2
  obtain ⟨ε,hε,H⟩ := compact_uniform_fiber_hessian hS hF hK (half_pos hδ) hcollar hη
  refine ⟨ε,hε,fun a ha p hp => ?_⟩
  have hflat' : (fun u => fixedFrameZoomScalar Ψ e T (0,p.1,u)) =
      fun u => ⟪p.1.2.2,gnomonicChart e T u⟫_ℝ := by
    funext u
    have hz := h0 _ (hall p.1 (hends p hp) 0 ⟨by linarith, hδ⟩ u).2
    have hu := norm_gnomonicChart e T he ho u
    have hn : radialNormalize (gnomonicChart e T u) = gnomonicChart e T u := by
      change ‖gnomonicChart e T u‖⁻¹ • gnomonicChart e T u = _
      rw [hu,inv_one,one_smul]
    rw [show (M (0,p.1,u)).2.1.1 = gnomonicChart e T u from rfl,hn] at hz
    exact hz
  have h := H a ha p hp
  change ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T a p.1) p.2 -
    fderiv ℝ (fixedFrameZoomGradient Ψ e T 0 p.1) p.2‖ < η at h
  have hG0 : fixedFrameZoomGradient Ψ e T 0 p.1 = fixedFrameGradient e T p.1.2.2 := by
    funext u
    unfold fixedFrameZoomGradient fixedFrameGradient
    rw [hflat']
  simpa only [hG0] using h

/-- A genuine positive root in a fixed frame whose pole need not coincide
with the moving displacement direction. -/
theorem exists_fixedFrameZoom_positive_root
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (p : FixedFrameSegment E)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1) (ht : ‖p.2.2‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    {r ρ η : ℝ} (hρ : 0 < ρ) (hη : η < 1) (hηρ : 4*η < ρ^2)
    (hsize : ρ + ‖p.2.2-e‖ ≤ 1/2) (hmargin : (8/7 : ℝ)*(ρ + ‖p.2.2-e‖) < r)
    (hC : ContinuousOn (zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2) (sphere (0 : E) 1))
    (hflat : ∀ w : E, ‖w‖ = 1 →
      |zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w - ⟪w,p.2.2⟫_ℝ| ≤ η) :
    ∃ z ∈ ball (0 : V) r, 0 < fixedFrameZoomScalar Ψ e T (a,p,z) ∧
      fderiv ℝ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) z = 0 := by
  let f := zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2
  have hn (w : E) : w ∈ sphere (0 : E) 1 ↔ ‖w‖ = 1 := by rw [mem_sphere,dist_zero_right]
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨p.2.2,(hn _).mpr ht⟩ hC
  have hprefer : f p.2.2 ≤ f w := hm ((hn _).mpr ht)
  have hww := norm_sub_lt_of_linear_preferred ((hn _).mp hw) ht hρ hηρ hflat hprefer
  obtain ⟨z,hz,hzw⟩ := fixedFrame_coord_of_moving_chord e T he ho honto ((hn _).mp hw)
    (le_refl ‖p.2.2-e‖) hww.le (by rw [add_comm]; exact hsize) (by rw [add_comm]; exact hmargin)
  have hp : 0 < f w := by
    have h := (abs_le.mp (hflat p.2.2 ht)).1
    rw [real_inner_self_eq_norm_sq,ht,one_pow] at h
    change -η ≤ f p.2.2 - 1 at h
    linarith
  refine ⟨z,hz,?_,?_⟩
  · change 0 < f (gnomonicChart e T z)
    rwa [hzw]
  · apply gnomonic_fderiv_zero_of_unit_max f e T he ho z
    intro q hq
    rw [hzw]
    exact hm ((hn _).mpr hq)

/-- Uniform flat C⁰ comparison on all unit angles over a compact set of
segment parameters. The set of auxiliary inputs is a compact product;
no chosen frame enters the proof. -/
theorem zoomSegmentAngular_uniform_flat_value
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hS : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1 + p.2.1 • p.2.2 ∈ R)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ a, |a| < ε → ∀ p ∈ K, ∀ w : E, ‖w‖ = 1 →
      |zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w - ⟪w,p.2.2⟫_ℝ| < η := by
  let J : E × FixedFrameSegment E → AngularSegmentInput E :=
    fun z => ((z.1,z.2.1),z.2.2)
  have hJ : Continuous J := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)
  let K' := J '' (sphere (0 : E) 1 ×ˢ K)
  have hK' : IsCompact K' := ((isCompact_sphere _ _).prod hK).image hJ
  have hD : K' ⊆ angularSegmentDomain O R := by
    rintro _ ⟨⟨w,p⟩,hp,rfl⟩
    have hw : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hp.1
    exact ⟨hS w hw,(hends p hp.2).1,(hends p hp.2).2⟩
  obtain ⟨_,hZ,hZ0,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  have hcollar : Icc (-(δ/2)) (δ/2) ×ˢ K' ⊆ Ioo (-δ) δ ×ˢ angularSegmentDomain O R := by
    intro z hz
    have ht : z.1 ∈ Icc (-(δ/2)) (δ/2) := hz.1
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,hD hz.2⟩
  obtain ⟨ε,hε,H⟩ := compact_uniform_parameter_zero_on_collar hK' (half_pos hδ)
    (hZ.continuousOn.mono hcollar) hη
  refine ⟨ε,hε,fun a ha p hp w hw => ?_⟩
  have hwK : J (w,p) ∈ K' := ⟨(w,p),⟨by rwa [mem_sphere,dist_zero_right],hp⟩,rfl⟩
  have hh := H a ha (J (w,p)) hwK
  rw [Real.dist_eq,hZ0 _ (hD hwK)] at hh
  have hw' : radialNormalize w = w := by
    change ‖w‖⁻¹ • w = w
    rw [hw,inv_one,one_smul]
  change |zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w -
    ⟪p.2.2,radialNormalize w⟫_ℝ| < η at hh
  rwa [hw',real_inner_comm] at hh

/-- The actual ambient angular differential has the same uniform flat
comparison over the compact product of segments and all unit angles. -/
theorem zoomSegmentAngular_uniform_flat_gradient
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hS : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1 + p.2.1 • p.2.2 ∈ R)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ a, |a| < ε → ∀ p ∈ K, ∀ w : E, ‖w‖ = 1 →
      ‖zoomAngularGradient Ψ a ((w,p.1),(p.2.1,p.2.2)) -
        (p.2.2 - ⟪p.2.2,w⟫_ℝ • w)‖ < η := by
  let J : E × FixedFrameSegment E → AngularSegmentInput E :=
    fun z => ((z.1,z.2.1),z.2.2)
  have hJ : Continuous J := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)
  let K' := J '' (sphere (0 : E) 1 ×ˢ K)
  have hK' : IsCompact K' := ((isCompact_sphere _ _).prod hK).image hJ
  have hD : K' ⊆ angularSegmentDomain O R := by
    rintro _ ⟨⟨w,p⟩,hp,rfl⟩
    have hw : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hp.1
    exact ⟨hS w hw,(hends p hp.2).1,(hends p hp.2).2⟩
  obtain ⟨ε,hε,H⟩ := zoomAngularGradient_uniform_flat hδ hO hR hcR hΨ hflat hK' hD hη
  refine ⟨ε,hε,fun a ha p hp w hw => ?_⟩
  have hwK : J (w,p) ∈ K' := ⟨(w,p),⟨by rwa [mem_sphere,dist_zero_right],hp⟩,rfl⟩
  exact H a ha (J (w,p)) hwK hw

end Falconer
