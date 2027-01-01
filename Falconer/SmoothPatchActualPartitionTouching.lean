import Falconer.SmoothPatchPhysicalMorseParameter
import Falconer.ActualShellCellKernel
import Falconer.RadialEuclideanTwoCap

open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace Manifold
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual shell-cell rescaling uses exactly the canonical physical
pair parameter used by the prepared angular law. Positive scale carries
both chord orientation and length, including the zero chord. -/
theorem smoothPatch_shellCellFrame_eq_physical
    (p : ℝ×ℝ×E×E) (u v : E) (ha : 0 < p.1) (hb : 0 < p.2.1) :
    shellCellFrame p (u,v) = smoothPatchPhysicalMorseParameter p.1
      (p.1 • (p.2.2.1+p.2.1 • u),p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))) := by
  unfold shellCellFrame
  rw [shellPairInput_embedding]
  let l := p.2.2.2+v-u
  have he : p.1⁻¹ • (p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v)) -
      p.1 • (p.2.2.1+p.2.1 • u)) = p.2.1 • l := by
    rw [←smul_sub,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    dsimp [l]
    rw [smul_sub]
    abel
  unfold smoothPatchPhysicalMorseParameter shellRescaledFrame
  change (p.1,(p.2.2.1+p.2.1 • u,p.2.1*‖l‖,radialNormalize l)) =
    (p.1,(p.1⁻¹ • (p.1 • (p.2.2.1+p.2.1 • u)),‖p.1⁻¹ •
      (p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))-p.1 • (p.2.2.1+p.2.1 • u))‖,
      radialNormalize (p.1⁻¹ • (p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))-p.1 • (p.2.2.1+p.2.1 • u)))))
  rw [he,smul_smul,inv_mul_cancel₀ ha.ne',one_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  change _ = (p.1,(p.2.2.1+p.2.1 • u,p.2.1*‖l‖,radialEuclidNorm (p.2.1 • l)))
  rw [radialEuclidNorm_pos_smul l hb]
  rfl

/-- The actual inverse partition's returned w₀, evaluated at canonical
physical endpoints, touches exactly their original intrinsic distance
and uses the same Φraw. -/
theorem smoothPatch_actual_partition_touching
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M]
    (Q : M → E → ℝ) (scale : ℝ) (z : M)
    (D Φ : E × E → ℝ) (w₀ : FixedFrameMorseParameter E → E)
    (ε a : ℝ) (ha : 0 < a) (haε : a ≤ ε/2)
    (hW : ∀ p ∈ Icc (-(ε/2)) (ε/2) ×ˢ
      retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      p.1 = a → 0 < p.2.2.1 →
      ‖w₀ p‖ = 1 ∧ Φ (w₀ p,a • (p.2.1+p.2.2.1 • p.2.2.2)) - Φ (w₀ p,a • p.2.1) =
        actualIntrinsicZoomDistance Q scale z p)
    (hD : ∀ x ∈ closedBall (0:E) (a/80), ∀ y ∈ closedBall (0:E) (a/80),
      D (x,y) = sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm x)
        ((chartAt E z).symm y) => scale*path.length) '' univ)) :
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
  rw [he₁,he₂,smoothPatchPhysicalMorseParameter_distance Q scale z a ha x y hne,← hD x hx y hy] at hval
  exact ⟨hw,hval.symm⟩

end Falconer
