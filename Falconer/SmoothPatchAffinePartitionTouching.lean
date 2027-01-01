import Falconer.SmoothPatchPhysicalMorseParameter
import Falconer.ActualAffineIntrinsicInversePartition
import Falconer.ActualShellCellKernel
import Falconer.RadialEuclideanTwoCap

open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace Manifold
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem smoothPatch_affine_partition_touching
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M]
    (Q : M → E → ℝ) (scale : ℝ) (z : M) (o : E) (Lnorm : E≃L[ℝ] E)
    (D Φ : E × E → ℝ) (w₀ : FixedFrameMorseParameter E → E)
    (ε a : ℝ) (ha : 0 < a) (haε : a ≤ ε/2)
    (hW : ∀ p ∈ Icc (-(ε/2)) (ε/2) ×ˢ
      retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      p.1 = a → 0 < p.2.2.1 →
      ‖w₀ p‖ = 1 ∧ Φ (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2)) - Φ (w₀ p,a • p.2.1) =
        actualAffineIntrinsicZoomDistance Q scale z o Lnorm p)
    (hD : ∀ x ∈ closedBall (0:E) (a/80), ∀ y ∈ closedBall (0:E) (a/80),
      D (x,y) = sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
        ((chartAt E z).symm (o+Lnorm y)) => scale*path.length) '' univ)) :
    ∀ x ∈ closedBall (0:E) (a/80), ∀ y ∈ closedBall (0:E) (a/80), x ≠ y →
      let w := w₀ (smoothPatchPhysicalMorseParameter a (x,y))
      ‖w‖ = 1 ∧ D (x,y) = Φ (w,y)-Φ (w,x) := by
  intro x hx y hy hne
  have hx' : x ∈ closedBall (0:E) (a*(1/80:ℝ)) := by convert hx using 1 <;> ring
  have hy' : y ∈ closedBall (0:E) (a*(1/80:ℝ)) := by convert hy using 1 <;> ring
  let p := smoothPatchPhysicalMorseParameter a (x,y)
  obtain ⟨hpa,hℓ,_,he₁,he₂⟩ := smoothPatchPhysicalMorseParameter_endpoints a ha x y hne
  have hp : p ∈ Icc (-(ε/2)) (ε/2) ×ˢ retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)) :=
    ⟨by rw [hpa]; exact ⟨by linarith,haε⟩,
      smoothPatchPhysicalMorseParameter_mem a ha (1/80) x y hx' hy' hne⟩
  obtain ⟨hw,hval⟩ := hW p hp hpa hℓ
  change ‖w₀ p‖ = 1 ∧ D (x,y)=Φ (w₀ p,y)-Φ (w₀ p,x)
  unfold actualAffineIntrinsicZoomDistance at hval
  rw [hpa,he₁,he₂,← hD x hx y hy] at hval
  exact ⟨hw,hval.symm⟩

end Falconer
