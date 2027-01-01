import Falconer.ActualFarAngularInternalPairs
import Falconer.ActualIntrinsicFarShellPolynomial

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The retained physical graph uses exactly the same genuine
blown-up segment phase as the intrinsic stationary polynomial.
The internal start point is the second spatial endpoint. -/
theorem actualGraphPhysicalScalar_inverseSegment_eq
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (p : FixedFrameMorseParameter E) {w : E} (hp : p.1 ∈ Ioo (-δ) δ)
    (hw : w∈O) (hy : p.2.1∈B) (hx : p.2.1+p.2.2.1 • p.2.2.2 ∈ B) :
    actualGraphPhysicalScalar Ψ p.1 w (p.2.1+p.2.2.1 • p.2.2.2) -
      actualGraphPhysicalScalar Ψ p.1 w p.2.1 =
        (p.1*p.2.2.1)*zoomInversePhase Ψ p w := by
  obtain ⟨_,_,_,H⟩ := zoomSegmentPhase_data hδ hO hB hcB hΨ hflat
  have h := H p.1 ((w,p.2.1),p.2.2) ⟨hp,hw,hy,hx⟩
  dsimp only at h
  unfold actualGraphPhysicalScalar zoomInversePhase zoomSegmentAngular
  rw [← mul_sub,h]
  ring

theorem actualGraphAngularPair_inverseSegment
    {Ψ : ℝ × (E × E) → ℝ} {O B S : Set E} {δ : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (p : FixedFrameMorseParameter E) {x y : S}
    (hxy : (x:E) = p.2.1+p.2.2.1 • p.2.2.2 ∧ (y:E)=p.2.1)
    (hp : p.1∈Ioo (-δ) δ) (hx : (x:E)∈B) (hy : (y:E)∈B)
    (R t : ℝ) (β : DirectionSphere E → ℂ) (b c : DirectionSphere E → S → ℂ)
    (q : DirectionSphere E) (hq : (q:E)∈O) :
    actualGraphAngularPair Ψ p.1 R t β b c x y q =
      realPhaseExp (R*t*(p.1*p.2.2.1)) (zoomInversePhase Ψ p q) *
        β q*b q x*conj (c q y) := by
  have he := actualGraphPhysicalScalar_inverseSegment_eq hδ hO hB hcB hΨ hflat p hp hq
    (hxy.2 ▸ hy) (hxy.1 ▸ hx)
  unfold actualGraphAngularPair
  rw [show actualGraphPhysicalScalar Ψ p.1 q x - actualGraphPhysicalScalar Ψ p.1 q y =
      (p.1*p.2.2.1)*zoomInversePhase Ψ p q by rw [hxy.1,hxy.2]; exact he]
  unfold realPhaseExp
  congr 4
  ring

/-- Ambient smooth endpoint symbol restricted to the actual sphere
is precisely the product in the original four-transform integral. -/
theorem actualGraphAngularIntegral_inverseSegment
    {Ψ : ℝ × (E × E) → ℝ} {O B S : Set E} {δ : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (p : FixedFrameMorseParameter E) {x y : S}
    (hxy : (x:E) = p.2.1+p.2.2.1 • p.2.2.2 ∧ (y:E)=p.2.1)
    (hp : p.1∈Ioo (-δ) δ) (hx : (x:E)∈B) (hy : (y:E)∈B)
    (R t : ℝ) (β : DirectionSphere E → ℂ) (b c : DirectionSphere E → S → ℂ)
    (a : E → ℂ) (ha : ∀ q : DirectionSphere E, a q = β q*b q x*conj (c q y))
    (hq : ∀ q : DirectionSphere E, (q:E)∈O) :
    (∫ q, actualGraphAngularPair Ψ p.1 R t β b c x y q ∂(volume : Measure E).toSphere) =
    ∫ w : DirectionSphere E, realPhaseExp (R*t*(p.1*p.2.2.1)) (zoomInversePhase Ψ p (w:E)) *
        a w ∂(volume : Measure E).toSphere := by
  apply integral_congr_ae
  filter_upwards [] with q
  rw [actualGraphAngularPair_inverseSegment hδ hO hB hcB hΨ hflat p hxy hp hx hy R t β b c q (hq q),ha]
  ring
end
end Falconer
