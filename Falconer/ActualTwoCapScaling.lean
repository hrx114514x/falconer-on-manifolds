import Falconer.ActualRetainedGeometry
import Falconer.ZoomTwoCriticalGraphs

/-! Differentiate the exact divided segment identity in its angular
parameter. The physical angular difference scales by the actual chord,
without dividing by the displacement in the diagonal identity. -/
open Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem retainedAngular_sub_eq_signed_zoomSegmentGradient
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ a s : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (ha : a ∈ Ioo (-δ) δ) {w y θ : E} (hw : w ∈ O) (hy : y ∈ B) (hz : y+s • θ ∈ B) :
    retainedAngular Ψ (a,(w,y+s • θ)) - retainedAngular Ψ (a,(w,y)) =
      s • zoomAngularGradient Ψ a ((w,y),(s,θ)) := by
  obtain ⟨hD,hZ,_,H⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  let F := fun u : E => Ψ (a,(u,y+s • θ))
  let L := fun u : E => Ψ (a,(u,y))
  let Z := fun u : E => zoomSegmentPhase Ψ (a,((u,y),(s,θ)))
  have h₁ := (hΨ.contDiffAt ((isOpen_Ioo.prod (hO.prod hB)).mem_nhds
    (show (a,(w,y+s • θ)) ∈ Ioo (-δ) δ ×ˢ (O ×ˢ B) from ⟨ha,hw,hz⟩))).differentiableAt (by simp)
  have h₂ := (hΨ.contDiffAt ((isOpen_Ioo.prod (hO.prod hB)).mem_nhds
    (show (a,(w,y)) ∈ Ioo (-δ) δ ×ˢ (O ×ˢ B) from ⟨ha,hw,hy⟩))).differentiableAt (by simp)
  have hin (x : E) : ContDiff ℝ ∞ (fun u : E => (a,(u,x))) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hF : DifferentiableAt ℝ F w := h₁.comp w ((hin _).differentiable (by simp) w)
  have hL : DifferentiableAt ℝ L w := h₂.comp w ((hin _).differentiable (by simp) w)
  have hJ : ContDiff ℝ ∞ (fun u : E => (a,((u,y),(s,θ)))) :=
    contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
  have hZAt : ContDiffAt ℝ ∞ (zoomSegmentPhase Ψ) (a,((w,y),(s,θ))) :=
    hZ.contDiffAt ((isOpen_Ioo.prod hD).mem_nhds
      (show (a,((w,y),(s,θ))) ∈ Ioo (-δ) δ ×ˢ angularSegmentDomain O B from ⟨ha,hw,hy,hz⟩))
  have hZ' : DifferentiableAt ℝ Z w := by
    exact (hZAt.comp w hJ.contDiffAt).differentiableAt (by simp)
  have he : (fun u => F u - L u) =ᶠ[𝓝 w] (fun u => s • Z u) := by
    filter_upwards [hO.mem_nhds hw] with u hu
    exact H a ((u,y),(s,θ)) ⟨ha,hu,hy,hz⟩
  have hEq := he.fderiv_eq (𝕜 := ℝ)
  rw [(hF.hasFDerivAt.sub hL.hasFDerivAt).fderiv, (hZ'.hasFDerivAt.const_smul s).fderiv] at hEq
  rw [retainedAngular_eq_slice h₁, retainedAngular_eq_slice h₂]
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ F w) -
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ L w) = _
  rw [← map_sub, hEq, map_smul]
  rfl

/-- Both physical gradient entries are scaled by the same zoom; their
exact difference has absolute magnitude equal to the physical chord times
normalized angular gradient when the direction has unit norm. -/
theorem norm_physical_retainedAngular_sub_eq_chord_gradient
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ a s : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (ha : a ∈ Ioo (-δ) δ) {w y θ : E} (hw : w ∈ O) (hy : y ∈ B) (hz : y+s • θ ∈ B)
    (hθ : ‖θ‖ = 1) :
    ‖a • retainedAngular Ψ (a,(w,y+s • θ)) - a • retainedAngular Ψ (a,(w,y))‖ =
      dist (a • (y+s • θ)) (a • y) * ‖zoomAngularGradient Ψ a ((w,y),(s,θ))‖ := by
  rw [← smul_sub, retainedAngular_sub_eq_signed_zoomSegmentGradient hδ hO hB hcB hΨ hflat ha hw hy hz,
    smul_smul, norm_smul, Real.norm_eq_abs, dist_eq_norm, ← smul_sub]
  rw [show y+s • θ-y = s • θ by abel, smul_smul, norm_smul, Real.norm_eq_abs,hθ,mul_one]

/-- A normalized global lower bound becomes the physical B-coordinate
pair incidence estimate, with division only at strictly separated points. -/
theorem twoCap_of_physical_retainedAngular_small
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ a s : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (ha : a ∈ Ioo (-δ) δ) {w y θ q : E} (hw : w ∈ O) (hy : y ∈ B) (hz : y+s • θ ∈ B)
    (hθ : ‖θ‖ = 1) {c τ : ℝ} (hc : 0 < c)
    (hsep : 0 < dist (a • (y+s • θ)) (a • y))
    (hG : c * min (dist w q) (dist w (-q)) ≤ ‖zoomAngularGradient Ψ a ((w,y),(s,θ))‖)
    (hBsmall : ‖a • retainedAngular Ψ (a,(w,y+s • θ)) - a • retainedAngular Ψ (a,(w,y))‖ ≤ τ) :
    dist w q ≤ τ / (c * dist (a • (y+s • θ)) (a • y)) ∨
      dist w (-q) ≤ τ / (c * dist (a • (y+s • θ)) (a • y)) := by
  rw [norm_physical_retainedAngular_sub_eq_chord_gradient hδ hO hB hcB hΨ hflat ha hw hy hz hθ] at hBsmall
  have H := (mul_le_mul_of_nonneg_left hG hsep.le).trans hBsmall
  have HH : min (dist w q) (dist w (-q)) * (c * dist (a • (y+s • θ)) (a • y)) ≤ τ := by
    convert H using 1 <;> ring
  have hmin := (le_div_iff₀ (mul_pos hc hsep)).2 HH
  exact min_le_iff.mp hmin

end Falconer
