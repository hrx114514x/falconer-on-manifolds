import Falconer.ActualAffineLocalChosenShiftedACRadiusSmall
import Falconer.IntrinsicChargedTinyFromVariable
import Falconer.ActualOddRootMaskFromVariable
import Falconer.ActualSharedSprayCompactPairLaw
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal
namespace Falconer
open FrostmanCube
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
/-- A single actual flexible named phase family and a single true
tiny-supported variable shell estimate. The analytic construction may
select its physical scale and radius after the strict Frostman exponent.
No arbitrary phase witness or arbitrary shared spray is quantified. -/
def ActualAffineChosenTinyVariableAnalyticInput
    (d:ℕ) (Q:M→E→ℝ) (scale:ℝ) (z:M) (o:E) (L:E≃L[ℝ] E) (D:E×E→ℝ) : Prop :=
  ∀ s:ℝ,(d:ℝ)/2<s→s<(d:ℝ)/2+1/2 →
    ∃ (ε:ℝ) (O:Set E) (Ψ:ℝ×(E×E)→ℝ) (w₀:FixedFrameMorseParameter E→E) (Φ:ℝ→E×E→ℝ),
      ActualAffineOuterPhaseFamily Q scale z o L ε O Ψ w₀ Φ ∧
    ∃ a>0,a≤ε/2 ∧ ∃ rVar>0,rVar≤a/80 ∧ ∃ σ'>0,∃ rectBudget>0,
      let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
      IntrinsicTinyVariableLocalShellShifted D w rVar s ((d:ℝ)/2) σ' rectBudget (d-1)

/-- This is the precise provider adapter: both parity branches use the
same variable shell estimate, with a strict spare cap exponent and a
smaller actual physical collar. The ordinary compact-pair law is
deduced from the actual shared spray rather than posited anew. -/
theorem actual_affine_chosenShiftedMaskedAnalyticInputSmall_of_tiny_variable
    {d:ℕ} (hd:2≤d) (coord:E≃L[ℝ] (Fin d→ℝ))
    (Gorig:E→E→L[ℝ] E) (U:Set E) (Q:M→E→ℝ) (scale:ℝ)
    (z:M) (o:E) (L:E≃L[ℝ] E) (D:E×E→ℝ)
    (hG:ContinuousOn (actualMetricAffinePullback Gorig o L) U)
    (hD:Measurable D)
    (hProvide:ActualAffineChosenTinyVariableAnalyticInput d Q scale z o L D) :
    ActualAffineChosenShiftedMaskedAnalyticInputSmall coord Gorig U Q scale z o L D := by
  intro δ Exp Log S T Ray hδ hCert hS hT hExp hLog hr hl hV s hs hsUpper
  obtain ⟨ε,O,Ψ,w₀,Φ,hFamily,a,ha,haε,rVar,hrVar,hrVarA,σ',hσ',rectBudget,hrect,hTiny⟩ :=
    hProvide s hs hsUpper
  let w := fun x y:E=>w₀ (smoothPatchPhysicalMorseParameter a (x,y))
  let σ := σ'/2
  have hσ : 0<σ := half_pos hσ'
  have hσgap : σ<σ' := half_lt_self hσ'
  let rShell := min (rVar/2) (δ/2)
  have hrShell : 0<rShell := lt_min (half_pos hrVar) (half_pos hδ)
  have hrShellVar : rShell<rVar := (min_le_left _ _).trans_lt (half_lt_self hrVar)
  have hrShellδ : rShell<δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hθ : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by simpa using (Nat.cast_sub (R:=ℝ) (by omega : 1≤d))
  have hChargedTiny := intrinsic_chargedTinyLocalShellShifted_of_variable D w rVar s ((d:ℝ)/2) σ' rectBudget (d-1) hrect.le hTiny
  have hCharged := intrinsic_chargedLocalShellShifted_of_tiny D hD w rVar s ((d:ℝ)/2) σ σ' (d-1:ℕ)
    hσgap hChargedTiny
  have hChargedSmall : IntrinsicChargedLocalShellShifted D w rShell s ((d:ℝ)/2) σ ((d:ℝ)-1) := by
    rw [←hθ]
    exact intrinsicChargedLocalShellShifted_mono _ _ hrShellVar.le hCharged
  have hVariable := intrinsic_variableLocalShellShifted_of_tiny D hD w rVar s ((d:ℝ)/2) σ σ' rectBudget (d-1) hσgap hTiny
  refine ⟨ε,O,Ψ,w₀,Φ,hFamily,a,ha,haε,rShell,hrShell,hrShellVar.le.trans hrVarA,σ,hσ,rectBudget,hrect,hChargedSmall,?_⟩
  intro hn μ ν iμ iν hFμ hFν hdμ hdν rel hrel hrelsub hrelpos
  apply actualOddNormalizedRootMaskInput_of_variable coord μ ν Log rel ((d+1)/2) (min δ rShell) rVar
    rectBudget s ((d:ℝ)/2) σ (d-1) D w ((min_le_right _ _).trans_lt hrShellVar) _ hVariable
  intro P Z hP hZ hdis hPr hZr
  exact actual_shared_spray_compact_pair_law hCert hG hLog.continuousOn hV P Z
    (hPr.trans (closedBall_subset_ball ((min_le_right _ _).trans_lt hrShellδ)))
    (hZr.trans (closedBall_subset_ball ((min_le_right _ _).trans_lt hrShellδ))) hdis
end
end Falconer
