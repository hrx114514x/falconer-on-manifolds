import Falconer.SmoothPatchPhysicalMorseParameter
import Falconer.ActualFarGraphPhase

open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace ComplexConjugate Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For the actual graph ordering x−y, the canonical segment is the
physical ordered pair (a•y,a•x). Its normalized endpoints are y,x,
and its fixed positive distance frequency is the genuine path
infimum from those two original physical points. -/
theorem farGraphPhysicalParameter_endpoints (a : ℝ) (ha : 0<a) (x y : E) (hne : x≠y) :
    let p := smoothPatchPhysicalMorseParameter a (a • y,a • x)
    p.1 = a ∧ p.2.1 = y ∧ p.2.1+p.2.2.1 • p.2.2.2=x ∧
      0<p.2.2.1 ∧ ‖p.2.2.2‖=1 := by
  have hne' : a • y ≠ a • x := by
    intro h
    have H := congrArg (fun w : E => a⁻¹ • w) h
    simp only [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at H
    exact hne H.symm
  obtain ⟨h₀,hℓ,hunit,h₁,h₂⟩ := smoothPatchPhysicalMorseParameter_endpoints a ha (a•y) (a•x) hne'
  refine ⟨h₀,?_,?_,hℓ,hunit⟩
  · have H := congrArg (fun w : E => a⁻¹ • w) h₁
    simpa [smul_smul,inv_mul_cancel₀ ha.ne'] using H
  · have H := congrArg (fun w : E => a⁻¹ • w) h₂
    simpa [smul_smul,← mul_assoc,inv_mul_cancel₀ ha.ne'] using H

theorem farGraphPhysicalParameter_mem (a : ℝ) (ha : 0<a) (r : ℝ) (x y : E)
    (hx : x∈closedBall (0:E) r) (hy : y∈closedBall (0:E) r) (hne : x≠y) :
    (smoothPatchPhysicalMorseParameter a (a • y,a • x)).2 ∈
      retainedCompactSegments (closedBall (0:E) r) (2*r) := by
  have hs (z : E) (hz : z∈closedBall (0:E) r) : a • z ∈ closedBall (0:E) (a*r) := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    rw [mem_closedBall,dist_zero_right] at hz
    exact mul_le_mul_of_nonneg_left hz ha.le
  have hne' : a • y ≠ a • x := by
    intro h
    have H := congrArg (fun w : E => a⁻¹ • w) h
    simp only [smul_smul,inv_mul_cancel₀ ha.ne',one_smul] at H
    exact hne H.symm
  exact smoothPatchPhysicalMorseParameter_mem a ha r (a•y) (a•x) (hs y hy) (hs x hx) hne'

theorem farGraphPhysicalParameter_angularIntegral
    {Ψ : ℝ × (E × E) → ℝ} {O B S : Set E} {δ : ℝ}
    (hδ : 0<δ) (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    {x y : S} {a : ℝ} (ha : 0<a) (haI : a∈Ioo (-δ) δ)
    (hne : (x:E)≠y) (hx : (x:E)∈B) (hy : (y:E)∈B)
    (R t : ℝ) (β : DirectionSphere E → ℂ) (b c : DirectionSphere E → S → ℂ)
    (A : E → ℂ) (hA : ∀ q : DirectionSphere E, A q = β q*b q x*conj (c q y))
    (hq : ∀ q : DirectionSphere E, (q:E)∈O) :
    let p := smoothPatchPhysicalMorseParameter a (a • (y:E),a • (x:E))
    (∫ q, actualGraphAngularPair Ψ a R t β b c x y q ∂(volume : Measure E).toSphere) =
    ∫ w : DirectionSphere E, realPhaseExp (R*t*(p.1*p.2.2.1)) (zoomInversePhase Ψ p (w:E)) *
      A w ∂(volume : Measure E).toSphere := by
  let p := smoothPatchPhysicalMorseParameter a (a • (y:E),a • (x:E))
  obtain ⟨h₀,h₁,h₂,hℓ,hunit⟩ := farGraphPhysicalParameter_endpoints a ha (x:E) (y:E) hne
  have H := actualGraphAngularIntegral_inverseSegment hδ hO hB hcB hΨ hflat p
    ⟨h₂.symm,h₁.symm⟩ (h₀.symm ▸ haI) hx hy R t β b c A hA hq
  rw [h₀] at H
  exact H

end
end Falconer
