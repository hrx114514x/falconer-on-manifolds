import Falconer.ActualSuffixGeometricCost
import Falconer.ActualSuffixEmbeddedLaw

open Set Metric MeasureTheory
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
open TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Direct local distance law payment from the full original projection
test at the cell centre, in the actual same phase. An arbitrary original
embedded parent domain preserves all actual source masses exactly. -/
theorem actual_suffix_local_from_test
    (Φ : E×E → ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U) (hcZ : Convex ℝ Z)
    (hunit : ∀ w : E, ‖w‖=1 → w∈O) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU))
    (zoom sep cell L : ℝ) (hz : 0<zoom) (hsep : 0<sep) (hcell : 0<cell) (hL : 0≤L)
    (C : Set (FixedFrameMorseParameter E)) (w₀ : FixedFrameMorseParameter E → E)
    (D : E×E → ℝ) (hD : Measurable D)
    (hparams : ∀ x∈Z, ∀ y∈Z, x≠y → smoothPatchPhysicalMorseParameter zoom (x,y)∈C)
    (hLip : ∀ p∈C, ∀ p'∈C, dist (w₀ p) (w₀ p') ≤ L*dist p p')
    (hmax : ∀ x∈Z, ∀ y∈Z, ∀ w:E, ‖w‖=1 → Φ (w,y)-Φ (w,x)≤D (x,y))
    (htouch : ∀ x∈Z, ∀ y∈Z, x≠y →
      let w := w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))
      ‖w‖=1 ∧ Φ (w,y)-Φ (w,x)=D (x,y)) :
    ∃ K>0, ∀ a p t : ℕ, a+t≤2*p →
      ∀ X Y : Set E, MeasurableSet X → MeasurableSet Y → X⊆Z → Y⊆Z →
      ∀ (x₀ y₀ z : E), x₀∈Z → y₀∈Z → z∈Z →
      sep*(2:ℝ)^(-(a:ℝ))≤dist y₀ x₀ →
      (∀ x∈X, ∀ y∈Y, x≠y) → (∀ x∈X, x≠z) →
      (∀ x∈X, ∀ y∈Y, dist x x₀+dist y y₀≤cell*(2:ℝ)^(-(p:ℝ))) →
      (∀ x∈X, dist x x₀+dist z y₀≤cell*(2:ℝ)^(-(p:ℝ))) →
      (∀ y∈Y, dist z y≤cell*(2:ℝ)^(-(p:ℝ))) →
      ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ Q W : ℝ, 0≤Q → (2:ℝ)^(-(t:ℝ))≤W →
      let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
      let B := fderiv ℝ (fun u => Φ (wstar,u)) z
      (ν.prod ν) {xy∈Y×ˢY | |B (xy.1-xy.2)|≤W} ≤
        ENNReal.ofReal (Q*(ν Y).toReal^2) →
      let law := ((μ.restrict X).prod (ν.restrict Y)).map D
      ((law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) 1 0)).toReal ≤
        K*Q*(law univ).toReal^2 := by
  obtain ⟨K,hK,HK⟩ := actual_suffix_geometric_cost Φ O U Z hO hU hZ hZU hcZ hunit hΦ
    zoom sep cell L hz hsep hcell hL C w₀ D hD hparams hLip hmax htouch
  refine ⟨K,hK,?_⟩
  intro a p t hapt X Y hX hY hXZ hYZ x₀ y₀ z hx₀ hy₀ hz' hsy hxy hxz hclosey hclosez hzy μ ν instμ instν Q W hQ hW
  dsimp only
  intro hgood
  let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
  let B := fderiv ℝ (fun u => Φ (wstar,u)) z
  have H := suffix_projection_test_cost ν Y hY B z ((2:ℝ)^(-(t:ℝ))) W hW Q hQ hgood
  exact HK a p t hapt X Y hX hY hXZ hYZ x₀ y₀ z hx₀ hy₀ hz' hsy hxy hxz hclosey hclosez hzy μ ν Q hQ H

end
end Falconer
