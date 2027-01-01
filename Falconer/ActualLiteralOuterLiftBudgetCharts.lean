import Falconer.ActualLiteralOuterLiftBudget
import Falconer.ActualBCanonicalModulation
import Falconer.ActualBCanonicalPersistentCarrier
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

theorem actualLiteralOuterLift_budget_chartsN (dim J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (K : ℕ) (η : Fin K→E→ℝ) (hη:∀ k,ContDiff ℝ ∞ (η k)) (hηc:∀ k,HasCompactSupport (η k))
    (L : Fin K→(ℝ×V)≃L[ℝ] E) (pole:Fin K→E) (T:Fin K→V→ₗᵢ[ℝ] E)
    (hpole:∀ k,‖pole k‖=1) (ho:∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hsupp:∀ k,tsupport (η k)⊆{q | 0<((L k).symm q).1}) :
    ∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),
    ∀ k:Fin K,∀ {N:ℕ} (ctx:ActualLiteralNamedContext E d N) (c i:ℕ) (hq:0<ctx.q) (hc:c≤N) (hc4:4*c≤N)
      (word:List (Fin (Module.finrank ℝ V))) (hword:word.length ≤ mOrder)
      (W Wjet Dscale amp:ℝ) (hW:1≤W) (hWjet:1≤Wjet) (hDscale:1≤Dscale) (hamp:Camp≤amp)
      (hRad:∀ D∈outerMaskDescriptors ctx.profile ctx.q N c,∀ k:List (Fin d→Bool),
        ctx.tests.radius (D,k)≤1/2 ∧ (ctx.tests.radius (D,k))⁻¹≤Dscale)
      (hBudget:max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*Cmask*Dscale≤W)
      (hJet:max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*Cmask*Dscale≤Wjet)
      (m f:E→ℂ) (hm:Measurable m) (hf:Measurable f) (hmB:∀ x,‖m x‖≤1) (hfB:∀ x,‖f x‖≤amp⁻¹),
      let u : ActualLiteralLiftedEndpoint E V := ⟨η k,L k,pole k,T k,word,W,m,f⟩
      Measurable (actualLiteralOuterLiftSymbol ctx c i u) ∧
      (∀ x,ContDiff ℝ ∞ (fun q=>actualLiteralOuterLiftSymbol ctx c i u (x,q))) ∧
      (∀ x (q:DirectionSphere E),‖actualLiteralOuterLiftSymbol ctx c i u (x,q)‖≤1) ∧
      (∀ x (q:E),‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>actualLiteralOuterLiftSymbol ctx c i u (x,w)) q‖≤Wjet^j) := by
  classical
  have HH (k:Fin K) := actualLiteralOuterLift_budget_uniformN (E:=E) (V:=V) (d:=d)
    dim J mOrder (η k) (hη k) (hηc k) (L k) (pole k) (T k) (hpole k) (ho k) (hsupp k)
  choose Cmask hCmask Camp hCamp HD using HH
  let CM := 1+∑ k:Fin K,Cmask k
  let CA := 1+∑ k:Fin K,Camp k
  have hCM1 : 1≤CM := le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=>zero_le_one.trans (hCmask k)))
  have hCA1 : 1≤CA := le_add_of_nonneg_right (Finset.sum_nonneg (fun k _=>zero_le_one.trans (hCamp k)))
  have hCM (k:Fin K) : Cmask k≤CM :=
    (Finset.single_le_sum (fun i _=>zero_le_one.trans (hCmask i)) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (by norm_num))
  have hCA (k:Fin K) : Camp k≤CA :=
    (Finset.single_le_sum (fun i _=>zero_le_one.trans (hCamp i)) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (by norm_num))
  refine ⟨CM,hCM1,CA,hCA1,?_⟩
  intro k N ctx c i hq hc hc4 word hword W Wjet Dscale amp hW hWjet hDscale hamp hRad hBudget hJet m f hm hf hmB hfB
  dsimp only
  have hmul : max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*Cmask k*Dscale≤
      max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*CM*Dscale :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCM k) (by positivity)) (zero_le_one.trans hDscale)
  exact HD k ctx c i hq hc hc4 word hword W Wjet Dscale amp hW hWjet hDscale ((hCA k).trans hamp)
    hRad (hmul.trans hBudget) (hmul.trans hJet) m f hm hf hmB hfB
end
end Falconer
