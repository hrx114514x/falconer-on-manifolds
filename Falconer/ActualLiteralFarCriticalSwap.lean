import Falconer.ActualFarGraphPhysicalParam
import Falconer.ActualIntrinsicSamePhaseFarPolynomial

open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The stationary set of either physical orientation of a nonzero
pair is exactly the same signed critical set. The inverse segment
gradient is a nonzero scalar multiple of the derivative of the same
physical phase gap, not an independent directional field. -/
theorem actualFar_physical_critical_iff
    {Ψ : ℝ×(E×E)→ℝ} {O R : Set E} {δ e : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O×ˢR)))
    (hflat : ∀ q∈O,∀ x∈R,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (he : 0<e) (heI : e∈Ioo (-δ) δ)
    (x y:E) (hx : x∈R) (hy : y∈R) (hne : x≠y) {w:E} (hw : w∈O) :
    let p := smoothPatchPhysicalMorseParameter e (e • y,e • x)
    zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0 ↔
      fderiv ℝ (fun q=>actualGraphPhysicalScalar Ψ e q x-actualGraphPhysicalScalar Ψ e q y) w=0 := by
  let p := smoothPatchPhysicalMorseParameter e (e • y,e • x)
  obtain ⟨h₀,h₁,h₂,hℓ,hunit⟩ := farGraphPhysicalParameter_endpoints e he x y hne
  have heq : (fun q=>actualGraphPhysicalScalar Ψ e q x-actualGraphPhysicalScalar Ψ e q y)
    =ᶠ[𝓝 w] fun q=>(p.1*p.2.2.1) • zoomInversePhase Ψ p q := by
    filter_upwards [hO.mem_nhds hw] with q hq
    have H := actualGraphPhysicalScalar_inverseSegment_eq hδ hO hR hcR hΨ hflat p
      (h₀.symm ▸ heI) hq (h₁.symm ▸ hy) (h₂.symm ▸ hx)
    rw [h₂,h₁,h₀] at H
    change _ = (p.1*p.2.2.1)*zoomInversePhase Ψ p q
    rw [h₀]
    exact H
  obtain ⟨hdom,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  have hd : DifferentiableAt ℝ (zoomInversePhase Ψ p) w := by
    have hh : ContDiff ℝ ∞ (fun q:E=>(p.1,((q,p.2.1),p.2.2))) :=
      contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    have hm : (p.1,((w,p.2.1),p.2.2))∈Ioo (-δ) δ×ˢangularSegmentDomain O R :=
      ⟨h₀.symm ▸ heI,hw,h₁.symm ▸ hy,h₂.symm ▸ hx⟩
    exact ((hZ.contDiffAt ((isOpen_Ioo.prod hdom).mem_nhds hm)).comp w hh.contDiffAt).differentiableAt (by simp)
  have hscale : p.1*p.2.2.1≠0 := (mul_pos (h₀.symm ▸ he) hℓ).ne'
  change zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0 ↔ _
  rw [heq.fderiv_eq,fderiv_const_smul hd,smul_eq_zero]
  unfold zoomAngularGradient zoomInversePhase zoomSegmentAngular
  constructor
  · intro h
    right
    apply (InnerProductSpace.toDual ℝ E).symm.injective
    simpa only [map_zero] using h
  · rintro (h|h)
    · exact (hscale h).elim
    · rw [h,map_zero]

theorem actualFar_physical_critical_swap
    {Ψ : ℝ×(E×E)→ℝ} {O R : Set E} {δ e : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O×ˢR)))
    (hflat : ∀ q∈O,∀ x∈R,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (he : 0<e) (heI : e∈Ioo (-δ) δ)
    (x y:E) (hx : x∈R) (hy : y∈R) (hne : x≠y) {w:E} (hw : w∈O) :
    let p := smoothPatchPhysicalMorseParameter e (e • y,e • x)
    let p' := smoothPatchPhysicalMorseParameter e (e • x,e • y)
    zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0 ↔
      zoomAngularGradient Ψ p'.1 ((w,p'.2.1),p'.2.2)=0 := by
  have H₁ := actualFar_physical_critical_iff hδ hO hR hcR hΨ hflat he heI x y hx hy hne hw
  have H₂ := actualFar_physical_critical_iff hδ hO hR hcR hΨ hflat he heI y x hy hx hne.symm hw
  dsimp only at H₁ H₂ ⊢
  rw [H₁,H₂]
  have heq : (fun q=>actualGraphPhysicalScalar Ψ e q y-actualGraphPhysicalScalar Ψ e q x)=
    fun q=>-(actualGraphPhysicalScalar Ψ e q x-actualGraphPhysicalScalar Ψ e q y) := by funext q; ring
  rw [heq,fderiv_neg,neg_eq_zero]

end
end Falconer
