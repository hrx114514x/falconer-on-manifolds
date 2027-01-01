import Falconer.PlateActualEventGap
import Falconer.PlateActualDirectionPayment

/-! The true pair-gap estimate and the actual greedy row trace yield
the per-orientation late payment. The reverse radial residual and
the earlier rank-k cap mass are the remaining geometric inputs. -/
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem plateActualLatePayment
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hLog : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ A ≥ (0:ℝ), ∀ (Y : Set E) (M c R r α s L : ℝ) (k : ℕ) (η : Measure E)
      [IsProbabilityMeasure η],
      Convex ℝ Y → (∀ y ∈ D.carrier, coord.symm y ∈ Y) →
      (∀ x ∈ C.carrier, ∀ y ∈ Y, (coord.symm x,y) ∈ K) →
      Y ⊆ closedBall 0 R →
      1 ≤ k → 0 < M → 0 < c → max 1 M*(A*c) ≤ 1/(4*(2*M+2)) →
      0 ≤ R → 0 < r → r ≤ 1 → 0 ≤ α → 0 ≤ L → s ≤ (Module.finrank ℝ E:ℝ) →
      (∀ y ρ, 0 ≤ ρ → η (closedBall y ρ) ≤ ENNReal.ofReal (L*ρ^s)) →
      ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
      (n : ℕ) (G F : Finset (PlateAddr d × PlateAddr d)),
      plateDepth n G →
      ∀ (ev : PlateAddr d → List (ActualRankLabel E k × Finset (PlateAddr d)))
      (M₀ L₀ τ : ℝ), 0 ≤ L₀ →
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
          L₀*max (dist x x') (dist y y')) →
      (∀ a, PlateRowTrace (D.plateCellWeight (η.map coord))
        (D.plateHitPattern n (fun H : ActualRankLabel E k =>
          plateGridRepBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ n a H.1))
        τ (plateRow G a) (ev a) (plateRow F a)) →
      (M₀+L₀*C.side+L₀*D.side)/2^n ≤ r →
      ∀ (V : PlateEventLabel d d (ActualRankLabel E k) → (Fin d → ℝ) → ActualRankLabel E k),
      (∀ i, Measurable (fun y => plateAmbientProj (V i y).1)) →
      (∀ i y, y ∈ D.carrier →
        ∃ T : E ≃L[ℝ] E,
          T.toContinuousLinearMap = plateActualSpatialD Log
            (coord.symm (C.descend i.1).origin,coord.symm y) ∧
          ‖T.symm.toContinuousLinearMap‖ ≤ M ∧
          plateAmbientProj (V i y).1 = plateOrthProj (plateActualTangent i.2.1.1 T)) →
      ∀ (Rrad : ℝ) (J : ℕ) (Mcap : ℝ≥0∞), Mcap ≠ ⊤ →
      (∀ a, (ev a).length ≤ J) →
      ∀ (Earlier : Set ((Fin d → ℝ) × (Fin d → ℝ))),
      plateTableSet C D (G \ F) ⊆ Earlier → Earlier ⊆ C.carrier ×ˢ D.carrier →
      (∀ y ∈ D.carrier, ∀ H : ActualRankLabel E k,
        μ ({x | (x,y) ∈ Earlier} ∩ plateGridDirectionBand
          (fun p => Log (coord.symm p.1,coord.symm p.2)) y H.1 (Rrad+r^α)) ≤ Mcap) →
      (∀ i ∈ plateEventLabels G ev, ∀ y x, (y,x) ∈ plateEventRelation C D i →
        ‖plateGridUnitLog (fun p => Log (coord.symm p.1,coord.symm p.2)) y x -
          plateAmbientProj (V i y).1
            (plateGridUnitLog (fun p => Log (coord.symm p.1,coord.symm p.2)) y x)‖ ≤ Rrad) →
      ((η.map coord).prod μ) ((Prod.swap : (Fin d → ℝ) × (Fin d → ℝ) → _) ⁻¹'
        plateTableSet C D (G \ F)) ≤
      Mcap + ((J:ℝ≥0∞)*J*
        ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
          L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α)))^(1/(2:ℝ)) := by
  obtain ⟨A,hA,hcost⟩ := plateActualEventGap_cost C D coord Log hU hLog hK hcK hsub
  refine ⟨A,hA,?_⟩
  intro Y M c R r α s L k η hη hY hYD hdom hball hk hM hc hsmall hR hr hr1 hα hL0 hs hfrost
    μ hμ n G F hG ev M₀ L₀ τ hLip0 hLip htrace hwidth V hl hInv
    Rrad J Mcap hMcap hJ Earlier hEarlier hbox hcap hres
  let ν := η.map coord
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  let logCoord := fun p : (Fin d → ℝ) × (Fin d → ℝ) => Log (coord.symm p.1,coord.symm p.2)
  let B := ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
          L*(8*(max 1 M)*(2*M+2))^s)*r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α))
  apply plateTrace_actual_direction_payment C D μ ν G F hG
    (D.plateCellWeight ν) (fun a => D.plateHitPattern n (fun H : ActualRankLabel E k =>
      plateGridRepBand C logCoord M₀ L₀ n a H.1)) τ ev htrace
    logCoord k V hl (r^α) Rrad (by positivity) J hJ B Mcap hMcap
  · intro x x' i hi j hj
    have hi' := (Finset.mem_filter.mp hi)
    have hj' := (Finset.mem_filter.mp hj)
    exact hcost Y M c R r α s L k η hY hYD hdom hball hk hM hc hsmall
      hR hr hr1 hα hL0 hs hfrost _ hl i j
      (fun y hy => plateActualEventBand_of_trace C D coord Log ν k n hLip0 hLip G F ev htrace hwidth i hi'.1 y hy)
      (fun y hy => plateActualEventBand_of_trace C D coord Log ν k n hLip0 hLip G F ev htrace hwidth j hj'.1 y hy)
      hInv x x'
  · exact hEarlier
  · exact hbox
  · exact hcap
  · exact hres

end
end FrostmanCube
end Falconer
