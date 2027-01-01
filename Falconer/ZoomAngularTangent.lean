import Falconer.AngularFootprintBounds
import Falconer.ZoomAngularGradient
import Falconer.OffCapAxisCover

/-! Radial invariance descends to the normalized zoom segment, so the
actual angular gradient is exactly tangent, not merely close to tangent. -/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalizedSegmentPhase_eq_of_spatial_eq
    {φ : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (q q' y v : E) (r : ℝ)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (q, y + (t*r) • v) ∈ U)
    (hns : ∀ t ∈ Icc (0 : ℝ) 1, (q', y + (t*r) • v) ∈ U)
    (heq : ∀ x, (q,x) ∈ U → (q',x) ∈ U → φ (q',x) = φ (q,x)) :
    normalizedSegmentPhase (spatialPhaseDifferential φ) q' y r v =
      normalizedSegmentPhase (spatialPhaseDifferential φ) q y r v := by
  unfold normalizedSegmentPhase
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let x := y + (t*r) • v
  have hd (a : E) (ha : (a,x) ∈ U) :
      HasFDerivAt (fun z ↦ φ (a,z)) (spatialPhaseDifferential φ (a,x)) x := by
    exact ((hφ.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right a x)
  have hloc : (fun z ↦ φ (q',z)) =ᶠ[𝓝 x] (fun z ↦ φ (q,z)) := by
    have hp : Continuous (fun z : E ↦ (q,z)) := continuous_const.prodMk continuous_id
    have hn : Continuous (fun z : E ↦ (q',z)) := continuous_const.prodMk continuous_id
    filter_upwards [(hU.preimage hp).mem_nhds (hs t ht),
      (hU.preimage hn).mem_nhds (hns t ht)] with z hz hnz
    exact heq z hz hnz
  have he := hloc.fderiv_eq (𝕜 := ℝ)
  rw [(hd q' (hns t ht)).fderiv, (hd q (hs t ht)).fderiv] at he
  change spatialPhaseDifferential φ (q',x) v = spatialPhaseDifferential φ (q,x) v
  rw [he]

/-- Equal angle representatives remain equal after spatial differencing, including at collision. -/
theorem zoomSegmentPhase_eq_of_spatial_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ e s : ℝ} {q q' : E}
    (hO : IsOpen O) (hB : IsOpen B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (ho : ∀ x ∈ B, Ψ (e,(q',x)) = Ψ (e,(q,x)))
    (he : e ∈ Ioo (-δ) δ) (hq : q ∈ O) (hnq : q' ∈ O)
    {y v : E} (hs : ∀ t ∈ Icc (0 : ℝ) 1, y+(t*s) • v ∈ B) :
    zoomSegmentPhase Ψ (e,((q',y),(s,v))) =
      zoomSegmentPhase Ψ (e,((q,y),(s,v))) := by
  let L : (ℝ × E) × (ℝ × E) → ℝ × (E × E) := fun p ↦ (p.1.1,p.1.2,p.2.2)
  have hL : ContDiff ℝ ∞ L := (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
  unfold zoomSegmentPhase
  apply normalizedSegmentPhase_eq_of_spatial_eq
    ((((isOpen_Ioo (a := -δ) (b := δ)).prod (hO.prod hB)).preimage hL.continuous))
    (hΨ.comp hL.contDiffOn (fun _ h ↦ h)) (e,q) (e,q') (0,y) (0,v) s
  · intro t ht
    exact ⟨he,hq,hs t ht⟩
  · intro t ht
    exact ⟨he,hnq,hs t ht⟩
  · intro x hx _
    exact ho x.2 hx.2.2


theorem linear_radial_slice_derivative_zero {f : E → ℝ} {q : E}
    {L : E →L[ℝ] ℝ} (hf : HasFDerivAt f L q)
    (hc : (fun t : ℝ => f (t • q)) =ᶠ[𝓝 1] (fun _ => f q)) : L q = 0 := by
  have ht : HasDerivAt (fun t : ℝ => t • q) q 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const q
  have hf' : HasFDerivAt f L ((1 : ℝ) • q) := by simpa using hf
  have hd := hf'.comp_hasDerivAt 1 ht
  have hzero := (hasDerivAt_const (1 : ℝ) (f q)).congr_of_eventuallyEq hc
  exact hd.unique hzero

theorem zoomAngularGradient_tangent {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {Ψ : ℝ × (V × V) → ℝ} {O B : Set V} {δ e s : ℝ} {q y v : V}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫)
    (hinv : ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ B,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (e,(q₁,x)) = Ψ (e,(q₂,x)))
    (he : e ∈ Ioo (-δ) δ) (hq : q ∈ O) (hy : y ∈ B) (hys : y + s • v ∈ B) :
    ⟪q, zoomAngularGradient Ψ e ((q,y),(s,v))⟫ = 0 := by
  obtain ⟨hV,hH,_,_⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  let A := Ioo (-δ) δ ×ˢ angularSegmentDomain O B
  let F (z : V) := zoomSegmentPhase Ψ (e,((z,y),(s,v)))
  have hA : IsOpen A := isOpen_Ioo.prod hV
  have hp : (e,((q,y),(s,v))) ∈ A := ⟨he,hq,hy,hys⟩
  have hf : DifferentiableAt ℝ F q := by
    let G (z : V) := (e,((z,y),(s,v)))
    have hG : DifferentiableAt ℝ G q := by unfold G; fun_prop
    exact ((hH.contDiffAt (hA.mem_nhds hp)).differentiableAt (by simp)).comp q hG
  have hloc : (fun t : ℝ => F (t • q)) =ᶠ[𝓝 1] (fun _ => F q) := by
    have hT : Continuous (fun t : ℝ => t • q) := continuous_id.smul continuous_const
    have hq' : (1 : ℝ) • q ∈ O := by simpa using hq
    filter_upwards [hT.continuousAt.eventually_mem (hO.mem_nhds hq'),
      Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)] with t ht hpos
    apply zoomSegmentPhase_eq_of_spatial_eq hO hB hΨ (fun x hx =>
      hinv (t • q) ht q hq x hx (radialNormalize_pos_smul_eq hpos q)) he hq ht
    intro z hz
    have hb := hcB hy hys (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel 1 z)
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hb
    simpa only [mul_smul] using hb
  rw [real_inner_comm, zoomAngularGradient, InnerProductSpace.toDual_symm_apply]
  exact linear_radial_slice_derivative_zero hf.hasFDerivAt hloc

/-- Feed the actual normalized angular gradient gap to a gnomonic axis.
Tangency is exact, so a nonzero ambient gradient cannot merely be radial. -/
theorem exists_zoom_offCap_gnomonic_axis {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {W I : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Ψ : ℝ × (V × V) → ℝ) (e s : ℝ) (q y v : V) (hq : ‖q‖ = 1)
    (T : W →ₗᵢ[ℝ] V) (honto : ∀ z, ⟪q,z⟫ = 0 → ∃ u, T u = z)
    (b : Basis I ℝ W)
    (hf : DifferentiableAt ℝ (fun z => zoomSegmentPhase Ψ (e,((z,y),(s,v)))) q)
    (ht : ⟪q,zoomAngularGradient Ψ e ((q,y),(s,v))⟫ = 0)
    (hn : zoomAngularGradient Ψ e ((q,y),(s,v)) ≠ 0) :
    ∃ i d, d ≠ 0 ∧ HasDerivAt
      (fun t : ℝ => zoomSegmentPhase Ψ (e,((gnomonicChart q T (t • b i),y),(s,v)))) d 0 := by
  apply exists_offCap_gnomonic_derivative q hq T honto b hf
  · rw [real_inner_comm, zoomAngularGradient, InnerProductSpace.toDual_symm_apply] at ht
    exact ht
  · intro h
    apply hn
    simp [zoomAngularGradient, h]

end Falconer
