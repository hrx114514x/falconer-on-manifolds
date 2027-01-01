import Falconer.IntrinsicAffineCommonPositiveActualShiftedRelation
import Falconer.ActualAffineChosenTinyVariableProvider
import Falconer.ActualLiteralFixedPhaseTinyVariable
import Falconer.ActualLiteralFixedPhasePhysicalFactory
import Falconer.ActualLiteralOuterParameterBaseChoices
import Falconer.ActualLiteralJointOrders
import Falconer.ActualLiteralOuterOrdersRelaxed
import Falconer.ActualLiteralFarAllNumeric
import Falconer.ActualLiteralFixedGeometryNumeric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
/-- Select all slack, orders and phase before the original Frostman laws.
The tiny variable shell is realized by the exact literal original
class recurrences and genuine outer A+B shell on this one phase. -/
theorem actualLiteral_actual_tiny_variable_provider
    (d:ℕ) (hd:2≤d) (b:OrthonormalBasis (Fin d) ℝ E)
    {Gorig : E→E→L[ℝ] E} {U : Set E} {Q : M→E→ℝ} {z : M} {scale:ℝ}
    (o:E) (L:E≃L[ℝ] E) (hs:0<scale) (hU:IsOpen U) (h0:(0:E)∈U)
    (hchart:(fun u:E=>o+L u) '' U⊆(chartAt E z).target)
    (hGorig:ContinuousOn Gorig ((fun u:E=>o+L u) '' U))
    (hG:ContDiffOn ℝ ∞ (actualMetricAffinePullback Gorig o L) U)
    (hp:∀ x∈U,∀ v≠0,0<⟪actualMetricAffinePullback Gorig o L x v,v⟫_ℝ)
    (hsy:∀ x∈U,∀ v w,⟪actualMetricAffinePullback Gorig o L x v,w⟫_ℝ=
      ⟪actualMetricAffinePullback Gorig o L x w,v⟫_ℝ)
    (hG0:actualMetricAffinePullback Gorig o L 0=ContinuousLinearMap.id ℝ E)
    (hpull:∀ u∈(fun u:E=>o+L u) '' U,∀ v:E,
      ⟪Gorig u v,v⟫_ℝ=scale^2*Q ((chartAt E z).symm u)
        (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
          (range (𝓘(ℝ,E))) u v))
    (hnz:∃ x:E,‖x‖≠0)
    (D:E×E→ℝ) (hD:Measurable D)
    (hIntrinsic:∀ p:E×E,p.1∈U→p.2∈U→
      D p=sInf ((fun P:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+L p.2))
        ((chartAt E z).symm (o+L p.1))=>scale*P.length) '' univ)) :
    ActualAffineChosenTinyVariableAnalyticInput d Q scale z o L D := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n:ℕ,d=n+2 := ⟨d-2,by omega⟩
  letI : Fact (Module.finrank ℝ E=n+2) := ⟨by rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]⟩
  letI : MeasurableSpace (ShellPairSpace E) := borel _
  letI : BorelSpace (ShellPairSpace E) := ⟨rfl⟩
  obtain ⟨v,hv⟩ := hnz
  letI : Nontrivial E := ⟨⟨v,0,fun he=>hv (by simp [he])⟩⟩
  obtain ⟨δ,hδ,δ₂,hδ₂,Log,Exp,S,T,Ray,hCert,hS,hT,hExp,hLog,hr,hl,hV,_⟩ :=
    exists_intrinsic_affine_common_positive_actual_shifted_relation z o L hs hU h0 hchart hGorig hG hp hsy hpull D hD hIntrinsic
  intro s hsd hsUpper
  obtain ⟨β,hβ,Hpara⟩ := actualLiteral_outer_parameter_base_choices (n+2) (by omega) s hsd
  let lossThreshold : ℕ := 250*(n+2)+6
  obtain ⟨κinner,hκ,σ₀,hσ₀,η,hη,common,hcommon,hσκ,hκmax,Nbase,Hround⟩ :=
    actualLiteral_global_payment_numeric (n+2) lossThreshold (by omega) hβ
  have hσ₀1 : σ₀≤1 := by linarith only [hσκ,hκmax]
  obtain ⟨err,herr,lam,hlam,κclass,hκclass,herrσ,hlamσ,hlam1,hclass,hsmall,hlamBase,σcap,hσcap,hσcap₀,ξ,hξ,hξβ⟩ :=
    Hpara σ₀ hσ₀ hσ₀1
  let target:=β+η+2
  obtain ⟨j,JB,hJB,Hjoint⟩ := actualLiteral_joint_orders n σ₀ target hσ₀ (by dsimp [target];positivity)
  have hσ₀₂ : σ₀≤2*σ₀ := by linarith
  have hJO := Hjoint σ₀ σ₀ le_rfl hσ₀₂ hσ₀1 hσ₀.le le_rfl
  have hj : 1≤j := by
    by_contra h
    have hj0:j=0 := by omega
    have hA := hJO.2.2.2.2.2.2
    rw [hj0] at hA
    norm_num at hA
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
    dsimp [target] at hA
    push_cast at hA
    linarith only [hA,hσκ,hκmax,hσ₀,hβ,hη,hn]
  have Houter := actualLiteral_outer_orders_relaxed n j JB σ₀ target hσ₀ hσ₀1 hJO.2
  have Hinner := fun σ err hσ hσ₂ hσ₁ herr herrσ => (Hjoint σ err hσ hσ₂ hσ₁ herr herrσ).1
  obtain ⟨Jstat,Jrad,Hfar⟩ := actualLiteralFar_uniform_all_numeric (n+1) (n+2) σ₀ err (β+η+1) hσ₀
  obtain ⟨P,hFamily⟩ := exists_actualLiteral_fixed_affine_analytic n j JB Jstat hj o L hs hchart hGorig hpull hU hG hp hsy h0 hG0 ⟨v,hv⟩ D hD hIntrinsic hδ hCert hS hT hExp hLog hr hl
  obtain ⟨rShell,hrShell,hrPhase,hr160,hrTiny,hRoot,hRloc,hThin,hHalf⟩ :=
    actualLiteral_geometry_radius (n+2) P.sep P.Rloc P.e P.sep_pos P.Rloc_pos P.e_pos P.Rloc_eq
  let q : ℕ→ℕ := fun N=>max 1 ⌈κinner*(N:ℝ)⌉₊
  let sDepth : ℕ→ℕ := fun N=>⌈σ₀*(N:ℝ)⌉₊
  let σ : ℕ→ℝ := fun N=>(sDepth N:ℝ)/N
  have hq : ∀ N,0<q N := fun N=>lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hσ : ∀ N≥Nbase,σ₀≤σ N := fun N hN=>(Hround N hN).2.2.2.2.2.2.1
  refine ⟨P.ε,P.O,P.Ψ,P.w₀,P.Φ,hFamily,P.e,P.e_pos,P.e_phase,rShell,hrShell,hrPhase,σcap,hσcap,ξ,hξ,?_⟩
  apply intrinsicTinyVariableLocalShellShifted_of_actualLiteral_fixed_phase n j JB Jstat b P rShell hrShell hRoot hrPhase
    s err lam κclass β σ₀ σcap ξ hsd herr hlam hlam1 hκclass hβ hsmall hσ₀ herrσ hlamσ hσcap₀.le hξβ
    lossThreshold le_rfl q σ Nbase hσ hq
  exact P.physical_factory b rShell hrShell hr160 hrTiny hRoot hRloc hThin hHalf
    s err lam κclass β κinner σ₀ η common hsd herr hlam hκclass hβ hκ hσ₀ hσ₀1 hη hcommon herrσ hclass hlamBase hσκ hκmax
    Nbase Hround Hinner Houter Hfar
end
end Falconer
