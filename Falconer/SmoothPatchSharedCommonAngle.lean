import Falconer.SmoothPatchCommonAngleTransfer
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]
set_option maxHeartbeats 1500000 in
/-- Same genuine shared log collar and maximal angular phase. The
unit touching conditions on every endpoint are derived from the
actual critical values of the same jointly smooth Φ. -/
theorem smoothPatch_common_angle_from_shared_collar
    (G : E → E →L[ℝ] E) (Log W : E × E → E)
    (D Φ : E × E → ℝ) (O U : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ U)) (hSphere : ∀ q : E, ‖q‖ = 1 → q ∈ O)
    (Z : Set E) (hZU : Z ⊆ U)
    (hAll : ∀ x ∈ Z, ∀ y ∈ Z, ∀ q : E, ‖q‖ = 1 → Φ (q,y)-Φ (q,x) ≤ D (x,y))
    (V : Set (E × E)) (hV : IsOpen V) (hSwap : MapsTo Prod.swap V V)
    (hLaw : ∀ p ∈ V, D p = coordinateMetricSpeed G p.2 (Log (p.2,p.1)))
    (hpos : ∀ p ∈ V, 0 < coordinateMetricSpeed G p.1 (Log p))
    (hRev : ∀ p ∈ V, Log (p.2,p.1) = -W p)
    (hGauss : ∀ p ∈ V, HasFDerivAt
      (fun z => coordinateMetricSpeed G p.1 (Log (p.1,z)))
      (innerSL ℝ (G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p))) p.2)
    (hUnit : ∀ p ∈ V, ⟪G p.2 ((coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p),
      (coordinateMetricSpeed G p.1 (Log p))⁻¹ • W p⟫_ℝ = 1)
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hAZ : A ⊆ interior Z) (hBZ : B ⊆ interior Z) (hABV : A ×ˢ B ⊆ V)
    (w : E → E → E)
    (hW : ∀ x y, (x,y) ∈ A ×ˢ B ∪ B ×ˢ A →
      ‖w x y‖ = 1 ∧ D (x,y) = Φ (w x y,y)-Φ (w x y,x))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : ℝ) (hS : 0 ≤ S)
    (havail : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν
      (radialLogDirection Log) (radialLogDirection Log)) (A ×ˢ B) S) :
    radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν w w) (A ×ˢ B) S := by
  have hAB : A ×ˢ B ∪ B ×ˢ A ⊆ V := by
    intro p hp
    rcases hp with hp|hp
    · exact hABV hp
    · have he : Prod.swap p ∈ A ×ˢ B := ⟨hp.2,hp.1⟩
      simpa using hSwap (hABV he)
  have hABZ : A ×ˢ B ∪ B ×ˢ A ⊆ interior Z ×ˢ interior Z := by
    intro p hp
    rcases hp with hp|hp
    · exact ⟨hAZ hp.1,hBZ hp.2⟩
    · exact ⟨hBZ hp.1,hAZ hp.2⟩
  apply smoothPatch_actual_common_angle_available G Log D Φ O U hO hU hG hp hΦ hSphere A B hA hB
    (hAZ.trans (interior_subset.trans hZU)) (hBZ.trans (interior_subset.trans hZU)) w
    (fun x y hxy => (smoothPatch_distance_initial_row G Log W D V hV hSwap hLaw hpos hRev hGauss hUnit x y (hAB hxy)).1)
    (fun x y hxy => hpos _ (hAB hxy)) _ μ ν S hS havail
  intro x y hxy
  have ⟨hw,he⟩ := hW x y hxy
  refine ⟨hw,he,?_⟩
  have hxi := (hABZ hxy).1
  have hyi := (hABZ hxy).2
  filter_upwards [isOpen_interior.mem_nhds hxi] with u hu
  exact hAll u (interior_subset hu) y (interior_subset hyi) (w x y) hw

end Falconer
