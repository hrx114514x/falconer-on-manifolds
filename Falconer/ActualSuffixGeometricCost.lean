import Falconer.ActualSuffixCellCost
import Falconer.ActualSuffixPhysicalCellCollision

open Set Metric MeasureTheory
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual same-phase local suffix cost: the only counting premise
is the projected original second-cell law at the actual frozen witness. -/
theorem actual_suffix_geometric_cost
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
      ∀ X Y : Set E, MeasurableSet X → MeasurableSet Y → X⊆Z → Y⊆Z →
      ∀ (x₀ y₀ z : E), x₀∈Z → y₀∈Z → z∈Z →
      sep*(2:ℝ)^(-(a:ℝ))≤dist y₀ x₀ →
      (∀ x∈X, ∀ y∈Y, x≠y) → (∀ x∈X, x≠z) →
      (∀ x∈X, ∀ y∈Y, dist x x₀+dist y y₀≤cell*(2:ℝ)^(-(p:ℝ))) →
      (∀ x∈X, dist x x₀+dist z y₀≤cell*(2:ℝ)^(-(p:ℝ))) →
      (∀ y∈Y, dist z y≤cell*(2:ℝ)^(-(p:ℝ))) →
      ∀ (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ Q : ℝ, 0≤Q →
      let e := (2:ℝ)^(-(t:ℝ))
      let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
      let proj := fun y : Y => -(fderiv ℝ (fun u => Φ (wstar,u)) z ((y:E)-z))
      let ν' := ν.comap ((↑):Y→E)
      ((ν'.prod ν') (Prod.map proj proj ⁻¹' TranslatedBinCollision.collision e 1 0)).toReal ≤
        Q*((ν' univ).toReal)^2 →
      let law := ((μ.restrict X).prod (ν.restrict Y)).map D
      ((law.prod law) (TranslatedBinCollision.collision e 1 0)).toReal ≤
        K*Q*(law univ).toReal^2 := by
  obtain ⟨K,hK,HK⟩ := actual_suffix_physicalCell_collision Φ O U Z hO hU hZ hZU hcZ hunit hΦ
    zoom sep cell L hz hsep hcell hL C w₀ D hD hparams hLip hmax htouch
  let K' := (2*⌈1+2*K⌉+3).toNat
  have hK' : 0<(K':ℝ) := by
    have hceil : (1+2*K)≤(⌈1+2*K⌉:ℝ) := Int.le_ceil _
    have hpos : 0<(2*⌈1+2*K⌉+3 : ℤ) := by exact_mod_cast (show (0:ℝ)<2*(⌈1+2*K⌉:ℝ)+3 by linarith)
    have hn : 0<K' := by dsimp [K']; omega
    exact_mod_cast hn
  refine ⟨(K':ℝ),hK',?_⟩
  intro a p t hapt X Y hX hY hXZ hYZ x₀ y₀ z hx₀ hy₀ hz' hsy hxy hxz hclosey hclosez hzy μ ν instμ instν Q hQ
  dsimp only
  intro hprojcount
  let μ' := μ.comap ((↑):X→E)
  let ν' := ν.comap ((↑):Y→E)
  let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
  let proj := fun y : Y => -(fderiv ℝ (fun u => Φ (wstar,u)) z ((y:E)-z))
  have hm : Measurable proj := by
    dsimp [proj]
    exact ((fderiv ℝ (fun u => Φ (wstar,u)) z).continuous.measurable.comp
      (measurable_subtype_coe.sub measurable_const)).neg
  have H := HK a p t hapt X Y hXZ hYZ x₀ y₀ z hx₀ hy₀ hz' hsy hxy hxz
    hclosey hclosez hzy μ' ν' inferInstance inferInstance (C₀:=1) zero_le_one
  exact suffix_cell_law_cost μ ν X Y hX hY D hD _ 1 K' Q hQ proj hm H hprojcount

end
end Falconer
