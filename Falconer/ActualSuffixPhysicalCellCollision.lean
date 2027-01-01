import Falconer.ActualSuffixPhysicalCellTaylor
import Falconer.SuffixMeasuredCollision

open Set Metric MeasureTheory
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On one actual depth-p source product the genuine same-phase
Taylor estimate reduces the true distance collision to a single
fixed conditional projection law. The arbitrary translation is
paid by the original line-bin Cauchy--Schwarz estimate; the two
first-endpoint measures stay original. -/
theorem actual_suffix_physicalCell_collision
    (Φ : E×E → ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U) (hcZ : Convex ℝ Z)
    (hunit : ∀ w : E, ‖w‖=1 → w∈O)
    (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU))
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
      ∀ X Y : Set E, X⊆Z → Y⊆Z →
      ∀ (x₀ y₀ z : E), x₀∈Z → y₀∈Z → z∈Z →
      sep*(2:ℝ)^(-(a:ℝ))≤dist y₀ x₀ →
      (∀ x∈X, ∀ y∈Y, x≠y) → (∀ x∈X, x≠z) →
      (∀ x∈X, ∀ y∈Y, dist x x₀+dist y y₀≤cell*(2:ℝ)^(-(p:ℝ))) →
      (∀ x∈X, dist x x₀+dist z y₀≤cell*(2:ℝ)^(-(p:ℝ))) →
      (∀ y∈Y, dist z y≤cell*(2:ℝ)^(-(p:ℝ))) →
      ∀ (μ : Measure X) (ν : Measure Y), IsFiniteMeasure μ → IsFiniteMeasure ν →
      ∀ {C₀ : ℝ}, 0≤C₀ →
      let e := (2:ℝ)^(-(t:ℝ))
      let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
      let proj := fun y : Y => -(fderiv ℝ (fun u => Φ (wstar,u)) z ((y:E)-z))
      ((μ.prod μ).prod (ν.prod ν))
        {q : (X×X)×(Y×Y) | |D (q.1.1,q.2.1)-D (q.1.2,q.2.2)|≤C₀*e} ≤
      ((2*⌈C₀+2*K⌉+3).toNat:ℝ≥0∞)*(μ Set.univ)^2 *
        (ν.prod ν) (Prod.map proj proj ⁻¹' TranslatedBinCollision.collision e 1 0) := by
  obtain ⟨K,hK,HK⟩ := actual_suffix_physicalCell_taylor Φ O U Z hO hU hZ hZU hcZ hunit hΦ
    zoom sep cell L hz hsep hcell hL C w₀ D hparams hLip hmax htouch
  refine ⟨K,hK,?_⟩
  intro a p t hapt X Y hXZ hYZ x₀ y₀ z hx₀ hy₀ hz' hsy hxy hxz hclosey hclosez hzy μ ν hμ hν C₀ hC₀
  letI : IsFiniteMeasure μ := hμ
  letI : IsFiniteMeasure ν := hν
  let e := (2:ℝ)^(-(t:ℝ))
  let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
  let proj := fun y : Y => -(fderiv ℝ (fun u => Φ (wstar,u)) z ((y:E)-z))
  let a₀ := fun x : X => D ((x:E),z)
  let D' := fun q : X×Y => D ((q.1:E),(q.2:E))
  have hD' : Measurable D' := hD.comp (measurable_subtype_coe.prodMap measurable_subtype_coe)
  have hp : Measurable proj := by
    dsimp [proj]
    exact ((fderiv ℝ (fun u => Φ (wstar,u)) z).continuous.measurable.comp
      (measurable_subtype_coe.sub measurable_const)).neg
  have he : 0<e := by dsimp [e]; positivity
  have hl (x : X) (y : Y) : |D' (x,y)-(a₀ x-proj y)|≤K*e := by
    have H := HK a p x (hXZ x.2) y (hYZ y.2) z hz' x₀ hx₀ y₀ hy₀ hsy
      (hxy x x.2 y y.2) (hxz x x.2)
      (hclosey x x.2 y y.2) (hclosez x x.2) (hzy y y.2)
    change |D ((x:E),(y:E))-(D ((x:E),z)+fderiv ℝ (fun u=>Φ (wstar,u)) z ((y:E)-z))|≤_ at H
    rw [show D' (x,y)-(a₀ x-proj y) =
       D ((x:E),(y:E))-(D ((x:E),z)+fderiv ℝ (fun u=>Φ (wstar,u)) z ((y:E)-z)) by
       dsimp [D',a₀,proj]; ring]
    exact H.trans (mul_le_mul_of_nonneg_left (suffix_depth_taylor_error_le a p t hapt) hK.le)
  exact suffix_full_product_collision μ ν D' hD' a₀ proj hp he hC₀ hK.le hl

end
end Falconer
