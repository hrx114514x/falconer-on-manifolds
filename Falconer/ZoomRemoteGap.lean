import Falconer.FixedFrameZoom
import Falconer.MorseRemoteGap

/-! Compact remote support separated from the two actual critical graphs. -/
open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff
namespace Falconer
set_option maxHeartbeats 400000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Joint continuity of the actual ambient angular gradient on the open
segment domain, including at the collision parameter. -/
theorem continuousOn_zoomAngularGradient
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ) :
    ContinuousOn (fun w : ℝ × AngularSegmentInput E => zoomAngularGradient Ψ w.1 w.2)
      (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) := by
  obtain ⟨hV,hH,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  let A := Ioo (-δ) δ ×ˢ angularSegmentDomain O R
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
  apply hg.congr
  rintro ⟨a,p⟩ hw
  let C : E → ℝ × AngularSegmentInput E := fun q ↦ (a,((q,p.1.2),p.2))
  have hc : HasFDerivAt C J p.1.1 := by
    have ha := hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1.1 p.1.2
    have hb := hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2
    have hc' := hasFDerivAt_prodMk_right (𝕜 := ℝ) a p
    exact hc'.comp p.1.1 (hb.comp p.1.1 ha)
  have hh := ((hH.contDiffAt (hA.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hd := (hh.comp p.1.1 hc).fderiv
  change fderiv ℝ (H ∘ C) p.1.1 = D (fderiv ℝ H (a,p)) at hd
  simp only [g,zoomAngularGradient,← hd]
  rfl

abbrev ZoomRemoteParameter (E : Type) := ℝ × FixedFrameSegment E

noncomputable def zoomRemoteGradient (Ψ : ℝ × (E × E) → ℝ)
    (z : ZoomRemoteParameter E × E) : E :=
  zoomAngularGradient Ψ z.1.1 ((z.2,z.1.2.1),z.1.2.2)

/-- The actual derivative remains uniformly separated from zero on the closed
remote support. Hypotheses on the two critical graphs are imposed only on the
compact parameter set; neighborhoods of the plateaux are joint in parameters
and angle, not merely fiberwise. -/
theorem zoomRemote_gradient_floor
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {K : Set (ZoomRemoteParameter E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧
      p.2.1 + p.2.2.1 • p.2.2.2 ∈ R)
    (e : E) (T : V →ₗᵢ[ℝ] E) (b : ZoomRemoteParameter E → V)
    (hcrit : ∀ p ∈ K, ∀ w : E, ‖w‖ = 1 →
      (zoomRemoteGradient Ψ (p,w) = 0 ↔
        w = gnomonicChart e T (b p) ∨ w = -gnomonicChart e T (b p)))
    (plus minus : ZoomRemoteParameter E × E → ℝ)
    (hp : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,gnomonicChart e T (b p)), plus z = 1 ∧ minus z = 0)
    (hm : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,-gnomonicChart e T (b p)), plus z = 0 ∧ minus z = 1) :
    ∃ c > (0 : ℝ), ∀ z ∈ morseRemoteSupport (K ×ˢ sphere (0 : E) 1) plus minus,
      c ≤ ‖zoomRemoteGradient Ψ z‖ := by
  let M : ZoomRemoteParameter E × E → ℝ × AngularSegmentInput E :=
    fun z => (z.1.1,((z.2,z.1.2.1),z.1.2.2))
  have hM : Continuous M := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hmaps : MapsTo M (K ×ˢ sphere (0 : E) 1) (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) := by
    rintro ⟨p,w⟩ hw
    have hw' : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hw.2
    exact ⟨(hends p hw.1).1,hSphere w hw',(hends p hw.1).2.1,(hends p hw.1).2.2⟩
  have hc : ContinuousOn (zoomRemoteGradient Ψ) (K ×ˢ sphere (0 : E) 1) := by
    let G : ℝ × AngularSegmentInput E → E := fun w => zoomAngularGradient Ψ w.1 w.2
    have hG : ContinuousOn G (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) :=
      continuousOn_zoomAngularGradient hδ hO hR hcR hΨ hflat
    have hGM : ContinuousOn (G ∘ M) (K ×ˢ sphere (0 : E) 1) :=
      hG.comp hM.continuousOn hmaps
    exact hGM
  refine morseRemoteSupport_gradient_floor (X := ZoomRemoteParameter E × E) (Y := E)
    (K := K ×ˢ sphere (0 : E) 1) (hK.prod (isCompact_sphere _ _)) plus minus
    (zoomRemoteGradient Ψ) hc ?_
  rintro ⟨p,w⟩ hw hz
  have hw' : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hw.2
  rcases (hcrit p hw.1 w hw').mp hz with h | h
  · subst w
    exact Or.inl (hp p hw.1)
  · subst w
    exact Or.inr (hm p hw.1)

/-- Concrete two-root criterion: a chart root, cap fit, radial invariance,
oddness and the compact uniform derivative approximation suffice to exclude
all stationary points from the remote support. -/
theorem zoomRemote_gradient_floor_of_fixedCap
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {K : Set (ZoomRemoteParameter E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧
      p.2.1 + p.2.2.1 • p.2.2.2 ∈ R)
    (hinv : ∀ p ∈ K, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (p.1,(q₁,x)) = Ψ (p.1,(q₂,x)))
    (hodd : ∀ p ∈ K, ∀ q ∈ O, -q ∈ O → ∀ x ∈ R,
      Ψ (p.1,(-q,x)) = -Ψ (p.1,(q,x)))
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    (b : ZoomRemoteParameter E → V) {r ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ p ∈ K, b p ∈ ball (0 : V) r)
    (hθ : ∀ p ∈ K, ‖p.2.2.2‖ = 1)
    (hsize : ∀ p ∈ K, ρ + ‖p.2.2.2-e‖ ≤ 1/2)
    (hsmall : ∀ p ∈ K, (8/7 : ℝ)*(ρ + ‖p.2.2.2-e‖) < r)
    (herror : ∀ p ∈ K, ∀ w : E, ‖w‖ = 1 →
      ‖zoomRemoteGradient Ψ (p,w) - (p.2.2.2 - ⟪p.2.2.2,w⟫_ℝ • w)‖ ≤ ρ/4)
    (huniq : ∀ p ∈ K, ∀ u ∈ ball (0 : V) r,
      fderiv ℝ (fun v => fixedFrameZoomScalar Ψ e T (p.1,p.2,v)) u = 0 ↔ u = b p)
    (plus minus : ZoomRemoteParameter E × E → ℝ)
    (hp : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,gnomonicChart e T (b p)), plus z = 1 ∧ minus z = 0)
    (hm : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,-gnomonicChart e T (b p)), plus z = 0 ∧ minus z = 1) :
    ∃ c > (0 : ℝ), ∀ z ∈ morseRemoteSupport (K ×ˢ sphere (0 : E) 1) plus minus,
      c ≤ ‖zoomRemoteGradient Ψ z‖ := by
  refine zoomRemote_gradient_floor hδ hO hR hcR hΨ hflat hSphere hK hends e T b ?_ plus minus hp hm
  intro p hp w hw
  exact zoomSegmentAngular_twoCritical_of_fixedCap hδ hO hR hcR hΨ hflat hSphere
    (hinv p hp) (hodd p hp) (hends p hp).1 (hends p hp).2.1 (hends p hp).2.2
    he (hθ p hp) T ho honto hρ (hb p hp) (hsize p hp) (hsmall p hp)
    (herror p hp) (huniq p hp) w hw

/-- A nonzero tangent actual angular gradient gives a unit gnomonic direction
whose scalar derivative equals its norm, not just an unspecified nonzero
number. Thus the remote norm floor transfers to a genuine slice slope. -/
theorem zoomRemote_unit_axis_derivative (Ψ : ℝ × (E × E) → ℝ)
    (p : ZoomRemoteParameter E) (w : E) (T : V →ₗᵢ[ℝ] E)
    (honto : ∀ v, ⟪w,v⟫_ℝ = 0 → ∃ u, T u = v)
    (hf : DifferentiableAt ℝ (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) w)
    (ht : ⟪w,zoomRemoteGradient Ψ (p,w)⟫_ℝ = 0)
    (hn : zoomRemoteGradient Ψ (p,w) ≠ 0) :
    ∃ u : V, ‖u‖ = 1 ∧ HasDerivAt
      (fun t : ℝ => zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2
        (gnomonicChart w T (t • u))) (‖zoomRemoteGradient Ψ (p,w)‖) 0 := by
  let G := zoomRemoteGradient Ψ (p,w)
  have hG : 0 < ‖G‖ := norm_pos_iff.mpr hn
  obtain ⟨u,hu⟩ := honto (‖G‖⁻¹ • G) (by rw [real_inner_smul_right]; change ‖G‖⁻¹ * ⟪w,G⟫_ℝ = 0; rw [ht,mul_zero])
  refine ⟨u,?_ ,?_⟩
  · calc
      ‖u‖ = ‖T u‖ := (T.norm_map u).symm
      _ = ‖‖G‖⁻¹ • G‖ := congrArg norm hu
      _ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hG),inv_mul_cancel₀ hG.ne']
  · have h := hasDerivAt_phase_gnomonic_axis_gradient w T u hf
    change HasDerivAt _ ⟪G,T u⟫_ℝ 0 at h
    rw [hu,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
    have heq : ‖G‖⁻¹ * ‖G‖ ^ 2 = ‖G‖ := by field_simp <;> ring
    rwa [heq] at h

end Falconer
