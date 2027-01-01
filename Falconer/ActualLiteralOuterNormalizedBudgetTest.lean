import Falconer.ActualLiteralOuterLiftBudget
import Falconer.ActualBCanonicalGridAssembly
open Set MeasureTheory Metric
open scoped ContDiff ENNReal InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
  {d N : ℕ}
/-- Exact A-chart B symbol premises, including the true original
canonical full parallel tests at [0,c]. The normalized symbol is
the same actual persistent outer endpoint composed with the
physical A affine equivalence; angular derivatives do not change. -/
theorem actualLiteralOuter_normalized_budget_test
    (ctx : ActualLiteralNamedContext E d N) (c i J:ℕ) (hc:c≤N)
    (F Fnorm : E≃ᵐ E) (a:ℝ) (hF:∀ x,F x=a • Fnorm x)
    (η : E→ℝ) (L:(ℝ×V)≃L[ℝ] E) (pole:E) (T:V→ₗᵢ[ℝ] E)
    (hpole:‖pole‖=1) (ho:∀ z,@inner ℝ E _ pole (T z)=0)
    (hL:∀ r z,L (r,z)=r • pole+T z)
    (hsupp:tsupport η⊆{q | 0<(L.symm q).1})
    (word:List (Fin (Module.finrank ℝ V))) (W Wjet amp:ℝ) (m:E→ℂ) (ex:E→H) (ξ:H)
    (S:Set E) (P₀:Set S) (leaves:Finset (FrostmanCube.GridLeaf d N))
    :
    let u := actualLiteralOuterLiftEndpoint ctx F η L pole T word W amp m ex ξ
    let sym := fun z=>amp⁻¹ • shellGraphCarrier ex ξ
      (shellActualSphereLift η L pole T word
        (fun z => m (F z.1)*(actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
          ctx.q c i ctx.tests ctx.pole (F z.1,z.2):ℂ)) W) z
    Measurable (actualLiteralOuterLiftSymbol ctx c i u) →
    (∀ x,ContDiff ℝ ∞ (fun q=>actualLiteralOuterLiftSymbol ctx c i u (x,q))) →
    (∀ x (q:DirectionSphere E),‖actualLiteralOuterLiftSymbol ctx c i u (x,q)‖≤1) →
    (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>actualLiteralOuterLiftSymbol ctx c i u (x,w)) q‖≤Wjet^j) →
    Measurable sym ∧
    (∀ x,ContDiff ℝ ∞ (fun q=>sym (x,q))) ∧
    (∀ x (q:DirectionSphere E),‖sym (x,q)‖≤1) ∧
    (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>sym (x,w)) q‖≤Wjet^j) ∧
    (∀ (v:bCanonicalParentPrefixes leaves 0 c []) (q:DirectionSphere E),
      ∀ x∈bCanonicalCell ctx.basis ctx.origin ctx.cube a P₀ v.val,
      sym (Fnorm.symm x,q)≠0→q∈ctx.tests.good (i+1) ((c,c,false),v.val)) := by
  dsimp only
  intro hm hS hB hJ
  let u := actualLiteralOuterLiftEndpoint ctx F η L pole T word W amp m ex ξ
  let sym := fun z:E×E=>amp⁻¹ • shellGraphCarrier ex ξ
    (shellActualSphereLift η L pole T word
      (fun z => m (F z.1)*(actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
        ctx.q c i ctx.tests ctx.pole (F z.1,z.2):ℂ)) W) z
  change Measurable sym ∧ (∀ x,ContDiff ℝ ∞ (fun q=>sym (x,q))) ∧
    (∀ x (q:DirectionSphere E),‖sym (x,q)‖≤1) ∧
    (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>sym (x,w)) q‖≤Wjet^j) ∧ _
  have hEq : (fun z:E×E=>actualLiteralOuterLiftSymbol ctx c i u (F z.1,z.2))=sym :=
    actualLiteralOuterLiftEndpoint_symbol_eq ctx c i F η L pole T word W amp m ex ξ
  rw [←hEq]
  refine ⟨hm.comp (F.measurable.prodMap measurable_id),fun x=>hS (F x),fun x=>hB (F x),fun x=>hJ (F x),?_⟩
  intro v q x hx hn
  apply actualLiteralOuterLift_original_test ctx c i hc v.val (bCanonicalParent_length leaves 0 c hc [] v) u
    hpole ho hL hsupp (F (Fnorm.symm x)) _ q
  · change sym (Fnorm.symm x,q)≠0 at hn
    rw [←hEq] at hn
    exact hn
  · rw [hF,Fnorm.apply_symm_apply]
    exact hx.2
end
end Falconer
