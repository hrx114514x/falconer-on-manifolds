import Falconer.FixedFrameZoom
import Falconer.ZoomStationaryValue

/-! Transfer the stationary value in a fixed angular frame, independent of the
spatial direction, to the coordinate competitor length. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]

theorem coordinate_distance_eq_of_fixedFrame_stationary
    {G : E → E →L[ℝ] E} {Φ : E × E → ℝ} {Ψ : ℝ × (E × E) → ℝ}
    {O B : Set E} {δ a r : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (ha' : a < δ) (hO : IsOpen O) (hB : IsOpen B)
    (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hinv : ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ B,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hΦ : ∀ q x, q ∈ O → x ∈ ball (0:E) (9*r) →
      Φ (q,x) = a * Ψ (a,(q,a⁻¹ • x)))
    (hcrit : ∀ q ∈ O, ‖q‖ = 1 → ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
      fderiv ℝ (fun u ↦ Φ (u,y)-Φ (u,x)) q = 0 →
      sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G x y))) =
        |Φ (q,y)-Φ (q,x)|)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    (p : FixedFrameSegment E) (z : V) (hr : 0 < r)
    (hy : p.1 ∈ B) (hy' : p.1 + p.2.1 • p.2.2 ∈ B)
    (hx' : a • p.1 ∈ closedBall (0:E) r)
    (hz' : a • (p.1 + p.2.1 • p.2.2) ∈ closedBall (0:E) r)
    (hzero : fderiv ℝ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) z = 0)
    (hpos : 0 < fixedFrameZoomScalar Ψ e T (a,p,z)) :
    sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G
      (a • p.1) (a • (p.1 + p.2.1 • p.2.2))))) =
      a * |p.2.1| * fixedFrameZoomScalar Ψ e T (a,p,z) := by
  let w := gnomonicChart e T z
  have hw : ‖w‖ = 1 := norm_gnomonicChart e T he ho z
  have hwO := hSphere w hw
  have haI : a ∈ Ioo (-δ) δ := ⟨by linarith,ha'⟩
  obtain ⟨hDom,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  have hd : DifferentiableAt ℝ (fun u : E => zoomSegmentPhase Ψ (a,((u,p.1),p.2))) w := by
    have hc : ContDiff ℝ ∞ (fun u : E => (a,((u,p.1),p.2))) :=
      contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    exact ((hZ.contDiffAt ((isOpen_Ioo.prod hDom).mem_nhds ⟨haI,hwO,hy,hy'⟩)).comp w
      hc.contDiffAt).differentiableAt (by simp)
  have ht := zoomAngularGradient_tangent hδ hO hB hcB hΨ hflat hinv haI hwO hy hy'
  have hG := (zoomAngularGradient_eq_zero_iff_gnomonic_stationary Ψ a p.2.1 p.1 p.2.2
    e T he ho honto z hd ht).2 hzero
  have hD : fderiv ℝ (fun u : E => zoomSegmentPhase Ψ (a,((u,p.1),p.2))) w = 0 := by
    apply (InnerProductSpace.toDual ℝ E).symm.injective
    simpa only [map_zero] using hG
  have H := coordinate_distance_eq_of_zoom_segment_critical hδ ha ha' hO hB hcB hΨ hflat
    hΦ hcrit hwO hw hr hy hy' hx' hz' hD
  change _ = a * |p.2.1| * |fixedFrameZoomScalar Ψ e T (a,p,z)| at H
  rwa [abs_of_pos hpos] at H

/-- A maximizing positive angular chart value has the same two-sided
normalization as the flat phase, without dividing by the displacement. -/
theorem fixedFrame_max_value_bounds
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (p : FixedFrameSegment E)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (ht : ‖p.2.2‖ = 1)
    (z : V) {η : ℝ}
    (hflat : ∀ w : E, ‖w‖ = 1 →
      |zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w - ⟪w,p.2.2⟫_ℝ| ≤ η)
    (hmax : ∀ w : E, ‖w‖ = 1 →
      zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w ≤ fixedFrameZoomScalar Ψ e T (a,p,z)) :
    1 - η ≤ fixedFrameZoomScalar Ψ e T (a,p,z) ∧
      fixedFrameZoomScalar Ψ e T (a,p,z) ≤ 1 + η := by
  have hlo := (abs_le.mp (hflat p.2.2 ht)).1
  rw [real_inner_self_eq_norm_sq,ht,one_pow] at hlo
  have hw := norm_gnomonicChart e T he ho z
  have hup := (abs_le.mp (hflat (gnomonicChart e T z) hw)).2
  have hi : ⟪gnomonicChart e T z,p.2.2⟫_ℝ ≤ 1 := by
    calc
      _ ≤ |⟪gnomonicChart e T z,p.2.2⟫_ℝ| := le_abs_self _
      _ ≤ ‖gnomonicChart e T z‖ * ‖p.2.2‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [hw,ht,mul_one]
  change fixedFrameZoomScalar Ψ e T (a,p,z) - ⟪gnomonicChart e T z,p.2.2⟫_ℝ ≤ η at hup
  exact ⟨by linarith [hmax p.2.2 ht], by linarith⟩

/-- The corresponding physical normalized length stays comparable to the
scaled chord, including zero or negative segment parameter. -/
theorem scaled_fixedFrame_max_value_bounds
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (p : FixedFrameSegment E)
    (e : E) (T : V →ₗᵢ[ℝ] E) (z : V) {η d : ℝ}
    (ha : 0 ≤ a)
    (hvalue : 1 - η ≤ fixedFrameZoomScalar Ψ e T (a,p,z) ∧
      fixedFrameZoomScalar Ψ e T (a,p,z) ≤ 1 + η)
    (hd : d = a * |p.2.1| * fixedFrameZoomScalar Ψ e T (a,p,z)) :
    a * |p.2.1| * (1 - η) ≤ d ∧ d ≤ a * |p.2.1| * (1 + η) := by
  rw [hd]
  exact ⟨mul_le_mul_of_nonneg_left hvalue.1 (mul_nonneg ha (abs_nonneg _)),
    mul_le_mul_of_nonneg_left hvalue.2 (mul_nonneg ha (abs_nonneg _))⟩

/-- A maximum exists on the real sphere and lies in the fixed frame's
convex cap. In particular this is the same stationary point whose value
is needed for the coordinate-distance normalization. -/
theorem exists_fixedFrameZoom_max_stationary
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (p : FixedFrameSegment E)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1) (ht : ‖p.2.2‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    {r ρ η : ℝ} (hρ : 0 < ρ) (hη : η < 1) (hηρ : 4*η < ρ^2)
    (hsize : ρ + ‖p.2.2-e‖ ≤ 1/2) (hmargin : (8/7 : ℝ)*(ρ + ‖p.2.2-e‖) < r)
    (hC : ContinuousOn (zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2) (sphere (0 : E) 1))
    (hflat : ∀ w : E, ‖w‖ = 1 →
      |zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w - ⟪w,p.2.2⟫_ℝ| ≤ η) :
    ∃ z ∈ ball (0 : V) r,
      (∀ w : E, ‖w‖ = 1 → zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w ≤
        fixedFrameZoomScalar Ψ e T (a,p,z)) ∧
      0 < fixedFrameZoomScalar Ψ e T (a,p,z) ∧
      fderiv ℝ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) z = 0 ∧
      1 - η ≤ fixedFrameZoomScalar Ψ e T (a,p,z) ∧
      fixedFrameZoomScalar Ψ e T (a,p,z) ≤ 1 + η := by
  let f := zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2
  have hn (w : E) : w ∈ sphere (0 : E) 1 ↔ ‖w‖ = 1 := by rw [mem_sphere,dist_zero_right]
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨p.2.2,(hn _).mpr ht⟩ hC
  have hprefer : f p.2.2 ≤ f w := hm ((hn _).mpr ht)
  have hww := norm_sub_lt_of_linear_preferred ((hn _).mp hw) ht hρ hηρ hflat hprefer
  obtain ⟨z,hz,hzw⟩ := fixedFrame_coord_of_moving_chord e T he ho honto ((hn _).mp hw)
    (le_refl ‖p.2.2-e‖) hww.le (by rw [add_comm]; exact hsize) (by rw [add_comm]; exact hmargin)
  have hmax (v : E) (hv : ‖v‖ = 1) : f v ≤ fixedFrameZoomScalar Ψ e T (a,p,z) := by
    change f v ≤ f (gnomonicChart e T z)
    rw [hzw]
    exact hm ((hn _).mpr hv)
  have hb := fixedFrame_max_value_bounds Ψ a p e T he ho ht z hflat hmax
  have hzero : fderiv ℝ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) z = 0 := by
    apply gnomonic_fderiv_zero_of_unit_max f e T he ho z
    exact hmax
  exact ⟨z,hz,hmax,by linarith [hb.1],hzero,hb.1,hb.2⟩

/-- The same actual maximum on a fixed cap gives the positive coordinate
length phase and the chord-comparison bounds. The chart may be different
from the displacement frame. The intrinsic calibration premise is explicit. -/
theorem exists_fixedFrame_coordinate_distance_value
    {G : E → E →L[ℝ] E} {Φ : E × E → ℝ} {Ψ : ℝ × (E × E) → ℝ}
    {O B : Set E} {δ a r : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (ha' : a < δ) (hO : IsOpen O) (hB : IsOpen B)
    (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hinv : ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ B,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hΦ : ∀ q x, q ∈ O → x ∈ ball (0:E) (9*r) →
      Φ (q,x) = a * Ψ (a,(q,a⁻¹ • x)))
    (hcrit : ∀ q ∈ O, ‖q‖ = 1 → ∀ x ∈ closedBall (0:E) r, ∀ y ∈ closedBall (0:E) r,
      fderiv ℝ (fun u ↦ Φ (u,y)-Φ (u,x)) q = 0 →
      sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G x y))) =
        |Φ (q,y)-Φ (q,x)|)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    (p : FixedFrameSegment E) (ht : ‖p.2.2‖ = 1) (hr : 0 < r)
    (hy : p.1 ∈ B) (hy' : p.1 + p.2.1 • p.2.2 ∈ B)
    (hx' : a • p.1 ∈ closedBall (0:E) r)
    (hz' : a • (p.1 + p.2.1 • p.2.2) ∈ closedBall (0:E) r)
    {b ρ η : ℝ} (hρ : 0 < ρ) (hη : η < 1) (hηρ : 4*η < ρ^2)
    (hsize : ρ + ‖p.2.2-e‖ ≤ 1/2) (hmargin : (8/7 : ℝ)*(ρ + ‖p.2.2-e‖) < b)
    (hC : ContinuousOn (zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2) (sphere (0 : E) 1))
    (hclose : ∀ w : E, ‖w‖ = 1 →
      |zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w - ⟪w,p.2.2⟫_ℝ| ≤ η) :
    let d := sInf (coordinateCompetitorCost '' (univ : Set (CoordinateCompetitor G
      (a • p.1) (a • (p.1 + p.2.1 • p.2.2)))))
    ∃ z ∈ ball (0 : V) b,
      (∀ w : E, ‖w‖ = 1 → zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w ≤
        fixedFrameZoomScalar Ψ e T (a,p,z)) ∧
      0 < fixedFrameZoomScalar Ψ e T (a,p,z) ∧
      fderiv ℝ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) z = 0 ∧
      d = a * |p.2.1| * fixedFrameZoomScalar Ψ e T (a,p,z) ∧
      a * |p.2.1| * (1-η) ≤ d ∧ d ≤ a * |p.2.1| * (1+η) := by
  dsimp only
  obtain ⟨z,hz,hm,hp,hzero,hlo,hhi⟩ := exists_fixedFrameZoom_max_stationary
    Ψ a p e T he ht ho honto hρ hη hηρ hsize hmargin hC hclose
  have hd := coordinate_distance_eq_of_fixedFrame_stationary hδ ha ha' hO hB hcB
    hΨ hflat hinv hSphere hΦ hcrit e T he ho honto p z hr hy hy' hx' hz' hzero hp
  obtain ⟨hl,hu⟩ := scaled_fixedFrame_max_value_bounds Ψ a p e T z ha.le ⟨hlo,hhi⟩ hd
  exact ⟨z,hz,hm,hp,hzero,hd,hl,hu⟩

end Falconer
