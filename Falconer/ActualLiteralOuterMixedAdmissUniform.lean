import Falconer.ActualLiteralOuterMixedInitial
import Falconer.ActualLiteralOuterSplitCharge
import Falconer.ActualLiteralEndpointEnvelopeUniformN
import Falconer.ActualBModelScalePacket
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d:ℕ}
/-- Actual original mixed outer B child H from the true duplicated
same-class admissible starting states. The fixed inner envelope
discharges all remaining word-measurability/unit-bound premises.
The single reached-word slack is paid explicitly. -/
theorem actualLiteralOuter_mixed_from_admissible_uniform
    (dim J mOrder Ncap:ℕ) [Fact (Module.finrank ℝ E=dim+1)]
    [IsFiniteMeasure ((volume:Measure E).toSphere)]
    (η:Fin Ncap→E→ℝ) (hη:∀ k,ContDiff ℝ ∞ (η k)) (hηc:∀ k,HasCompactSupport (η k))
    (L:Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole:∀ k,‖pole k‖=1) (ho:∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hsupp:∀ k,tsupport (η k)⊆{q|0<((L k).symm q).1}) :
    ∃ CM≥(1:ℝ),∃ CA≥(1:ℝ),∀ {N:ℕ} (hN:0<N)
      (ctx₁ ctx₂:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx₁.measure] [IsFiniteMeasure ctx₂.measure]
      (hSsame:ctx₂.s=ctx₁.s) (c i:ℕ) (hc:c≤N) (hq₁:0<ctx₁.q) (hq₂:0<ctx₂.q)
      (P Q:List (Fin d→Bool)) (hP:P.length=c) (hQ:Q.length=c)
      (u w:ActualLiteralLiftedEndpoint E V) (hWu:0<u.scale) (hWw:0<w.scale)
      (hWordU:u.word.length ≤ mOrder) (hWordW:w.word.length ≤ mOrder)
      (CMglobal CAglobal ctest CW:ℝ) (hCM:CM≤CMglobal) (hCA:CA≤CAglobal)
      (hctest:0<ctest) (hctest₁:ctest≤1/2) (hCW:0≤CW)
      (hRad₁:∀ j,ctx₁.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx₁.s:ℝ)/N) ctest j)
      (hRad₂:∀ j,ctx₂.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx₂.s:ℝ)/N) ctest j)
      (hPay:((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CW*CW)^2≤(2:ℝ)^ctx₁.s)
      (hAdmU:∀ j,ActualLiteralPairAdmissible ctx₁ c N c CMglobal CAglobal ctest mOrder η L pole T (u.childWord j) (u.childWord j))
      (hAdmW:∀ j,ActualLiteralPairAdmissible ctx₂ c N c CMglobal CAglobal ctest mOrder η L pole T (w.childWord j) (w.childWord j))
      (K₁ K₂:Set E) (hK₁:MeasurableSet K₁) (hK₂:MeasurableSet K₂)
      (hAE₁:∀ᵐ x ∂ctx₁.measure,x∈K₁) (hAE₂:∀ᵐ x ∂ctx₂.measure,x∈K₂)
      {S:Set E} (hS:MeasurableSet S) (F G:E≃ᵐ E) {Ψ:ℝ×(E×E)→ℝ} {U:Set (ℝ×(E×E))}
      (hU:IsOpen U) (hΨ:ContDiffOn ℝ ∞ Ψ U) (e:ℝ)
      (hdom:∀ q∈sphere (0:E) 1,∀ x∈S,(e,(q,x))∈U)
      (hΦ₁:Measurable ctx₁.phase) (hΦ₂:Measurable ctx₂.phase)
      (hX:∀ x∈SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P∩K₁,F x∈S)
      (hY:∀ y∈SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q∩K₂,G y∈S)
      (hP₁:∀ q:DirectionSphere E,∀ x∈SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P∩K₁,
        ctx₁.phase (q,x)=e*Ψ (e,(q,F x)))
      (hP₂:∀ q:DirectionSphere E,∀ y∈SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q∩K₂,
        ctx₂.phase (q,y)=e*Ψ (e,(q,G y)))
      (hM₁:0<ctx₁.mass c) (hM₂:0<ctx₂.mass c)
      (hOut₁:Measurable (actualLiteralOuterLiftSymbol ctx₁ c i u))
      (hOut₂:Measurable (actualLiteralOuterLiftSymbol ctx₂ c i w))
      (hCoeff₁:∀ j (q:DirectionSphere E),‖actualLiteralOuterReachedCoeff ctx₁ c i P u j q‖ₑ≤ENNReal.ofReal CW)
      (hCoeff₂:∀ j (q:DirectionSphere E),‖actualLiteralOuterReachedCoeff ctx₂ c i Q w j q‖ₑ≤ENNReal.ofReal CW)
      (E₁ E₂:ℝ)
      (hE₁:∀ j,ctx₁.fullEnergy (.lifted c N c N i P P (u.childWord j) (u.childWord j))≤((2:ℝ)^N)^E₁)
      (hE₂:∀ j,ctx₂.fullEnergy (.lifted c N c N i Q Q (w.childWord j) (w.childWord j))≤((2:ℝ)^N)^E₂),
      shellNamedH ctx₁.measure ctx₂.measure
        (SuffixParent ctx₁.basis ctx₁.origin ctx₁.cube P) (SuffixParent ctx₂.basis ctx₂.origin ctx₂.cube Q)
        (ctx₁.mass c) (ctx₂.mass c) ctx₁.phase ctx₂.phase (actualLiteralOuterLiftSymbol ctx₁ c i u)
        (actualLiteralOuterLiftSymbol ctx₂ c i w) d ((2:ℝ)^c) ((2:ℝ)^N) ≤
      ENNReal.ofReal (((2:ℝ)^N)^((E₁+E₂)/2+(ctx₁.s:ℝ)/N)) := by
  obtain ⟨CM,hCM,CA,hCA,Cword,hCword,HE⟩ := actualLiteral_endpoint_envelope_uniformN (E:=E) (V:=V) (d:=d)
    dim J mOrder Ncap η hη hηc L pole T hpole ho hsupp
  refine ⟨CM,hCM,CA,hCA,?_⟩
  intro N hN ctx₁ ctx₂ inst₁ inst₂ hSsame c i hc hq₁ hq₂ P Q hP hQ u w hWu hWw hWordU hWordW
    CMglobal CAglobal ctest CW hCMg hCAg hctest hctest₁ hCW hRad₁ hRad₂ hPay hAdmU hAdmW
    K₁ K₂ hK₁ hK₂ hAE₁ hAE₂ S hS F G Ψ U hU hΨ e hdom hΦ₁ hΦ₂ hX hY hP₁ hP₂ hM₁ hM₂
    hOut₁ hOut₂ hCoeff₁ hCoeff₂ E₁ E₂ hE₁ hE₂
  have HU (j:Fin (endpointWordSplits u.word).length) :
      Measurable ((u.childWord j).symbol ctx₁ c N c i) ∧
      (∀ x (q:DirectionSphere E),‖(u.childWord j).symbol ctx₁ c N c i (x,q)‖≤1) := by
    obtain ⟨⟨k,hk,_⟩,hA,_⟩ := hAdmU j
    have H := (HE ctx₁ c N c i ctest CMglobal CAglobal hctest hctest₁ hCMg hCAg hRad₁ k (u.childWord j)
      hk hA).1 (u.childWord j).scale hA.scale_one hA.mask_budget
    exact ⟨H.1,H.2.2.1⟩
  have HW (j:Fin (endpointWordSplits w.word).length) :
      Measurable ((w.childWord j).symbol ctx₂ c N c i) ∧
      (∀ x (q:DirectionSphere E),‖(w.childWord j).symbol ctx₂ c N c i (x,q)‖≤1) := by
    obtain ⟨⟨k,hk,_⟩,hA,_⟩ := hAdmW j
    have H := (HE ctx₂ c N c i ctest CMglobal CAglobal hctest hctest₁ hCMg hCAg hRad₂ k (w.childWord j)
      hk hA).1 (w.childWord j).scale hA.scale_one hA.mask_budget
    exact ⟨H.1,H.2.2.1⟩
  have hPay' : ((2:ℝ)^mOrder*(2:ℝ)^mOrder)^2*(CW*CW)^2≤((2:ℝ)^N)^((ctx₁.s:ℝ)/N) := by
    rw [actualDyadicSlack_eq N ctx₁.s hN]
    exact hPay
  exact actualLiteralOuter_child_mixed_paid ctx₁ ctx₂ c i hc hq₁ hq₂ P Q hP hQ u w hWu hWw
    K₁ K₂ hK₁ hK₂ hAE₁ hAE₂ hS F G hU hΨ e hdom hΦ₁ hΦ₂ hX hY hP₁ hP₂ hM₁ hM₂
    hOut₁ hOut₂ (fun j=>(HU j).1) (fun j=>(HW j).1) (fun j=>(HU j).2) (fun j=>(HW j).2)
    (ENNReal.ofReal CW) (ENNReal.ofReal CW) hCoeff₁ hCoeff₂ E₁ E₂ ((ctx₁.s:ℝ)/N) hE₁ hE₂
    (actualLiteralOuter_split_charge u w mOrder hWordU hWordW (one_le_pow₀ (by norm_num)) hCW hPay')
end
end Falconer
