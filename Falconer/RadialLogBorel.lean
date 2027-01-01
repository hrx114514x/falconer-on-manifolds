import Falconer.RadialMiddleActualDerivative
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The Euclidean-normalized actual direction need only be defined on a
smooth off-diagonal collar. Its Borel zero extension agrees on the
support products and provides the actual measurable score used in the
radial one-scale deletion. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

def radialLogBorel (Log : E × E → E) (O : Set (E × E)) : E × E → E := by
  classical
  exact O.piecewise (fun p => radialLogDirection Log p.1 p.2) (fun _ => 0)

theorem radialLogBorel_eq (Log : E × E → E) (O : Set (E × E)) (p : E × E)
    (hp : p ∈ O) : radialLogBorel Log O p = radialLogDirection Log p.1 p.2 := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hp

theorem radialLogBorel_measurable (Log : E × E → E) (O : Set (E × E))
    (hO : IsOpen O) (hLog : ContDiffOn ℝ ∞ Log O) (hn : ∀ p ∈ O, Log p ≠ 0) :
    Measurable (radialLogBorel Log O) := by
  classical
  exact (radialLogDirection_smooth Log hLog hn).continuousOn.measurable_piecewise
    continuous_const.continuousOn hO.measurableSet

/-- Both original-law cap tests agree exactly on any relation whose
forward/reverse pairs lie in the true open collars. -/
theorem radialLogBorel_pinTest_eq
    (μ ν : Measure E) (Log : E × E → E) (O O' Γ : Set (E × E))
    (hΓ : Γ ⊆ O) (hΓ' : ∀ p ∈ Γ, (p.2,p.1) ∈ O')
    (p : (E × E) ⊕ (E × E)) (r : ℝ) :
    radialOriginalPinTest μ ν (fun x y => radialLogBorel Log O (x,y))
      (fun x y => radialLogBorel Log O' (x,y)) Γ p r =
        radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) Γ p r := by
  cases p with
  | inl p =>
    obtain ⟨x,w⟩ := p
    change ν _ = ν _
    apply congrArg (fun A : Set E => ν A)
    ext y
    constructor <;> intro h
    · exact ⟨h.1,by simpa [radialLogBorel_eq Log O (x,y) (hΓ h.1)] using h.2⟩
    · exact ⟨h.1,by simpa [radialLogBorel_eq Log O (x,y) (hΓ h.1)] using h.2⟩
  | inr p =>
    obtain ⟨y,w⟩ := p
    change μ _ = μ _
    apply congrArg (fun A : Set E => μ A)
    ext x
    constructor <;> intro h
    · exact ⟨h.1,by simpa [radialLogBorel_eq Log O' (y,x) (hΓ' (x,y) h.1)] using h.2⟩
    · exact ⟨h.1,by simpa [radialLogBorel_eq Log O' (y,x) (hΓ' (x,y) h.1)] using h.2⟩

/-- Actual globally measurable binary direction caps coincide on every
retained subrelation, so the Borel extension changes no cap estimate. -/
theorem radialLogBorel_capEstimate_eq
    (μ ν : Measure E) (Log : E × E → E) (O O' Γ G : Set (E × E))
    (hΓ : Γ ⊆ O) (hΓ' : ∀ p ∈ Γ, (p.2,p.1) ∈ O') (hG : G ⊆ Γ)
    (q e : ℝ) (N : ℕ) :
    radialCapEstimate (radialOriginalPinTest μ ν
      (fun x y => radialLogBorel Log O (x,y)) (fun x y => radialLogBorel Log O' (x,y))) G q e N ↔
    radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)) G q e N := by
  unfold radialCapEstimate
  simp_rw [radialLogBorel_pinTest_eq μ ν Log O O' G (hG.trans hΓ) (fun p hp => hΓ' p (hG hp))]

end
end Falconer
