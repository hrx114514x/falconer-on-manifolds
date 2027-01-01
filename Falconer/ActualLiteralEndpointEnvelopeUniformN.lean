import Falconer.ActualLiteralReachedBudgetUniformN
import Falconer.ActualLiteralCurrentJetUniformN
import Falconer.ActualLiteralPairAdmissible
import Falconer.ActualDescriptorSymbolBudget
open Set MeasureTheory Metric
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

/-- One fixed actual chart envelope supplies all current endpoint
jets, unit sphere bounds and every reached-word coefficient. The
persistent Wnorm is never replaced by the current jet scale. All
constants are fixed before N and the original class measure. -/
theorem actualLiteral_endpoint_envelope_uniformN (dim J mOrder Ncap : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (η : Fin Ncap→E→ℝ) (hη : ∀ k,ContDiff ℝ ∞ (η k)) (hηc : ∀ k,HasCompactSupport (η k))
    (Lchart : Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole : Fin Ncap→E) (T : Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole : ∀ k,‖pole k‖=1) (ho : ∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hηsupp : ∀ k,tsupport (η k)⊆{q | 0<((Lchart k).symm q).1}) :
    ∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),∃ Cword≥(0:ℝ),
      ∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i : ℕ)
      (c globalMask globalAmp : ℝ) (hc : 0<c) (hc₁ : c≤1/2)
      (hglobalMask : Cmask≤globalMask) (hglobalAmp : Camp≤globalAmp)
      (hRadius : ∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) c j)
      (k : Fin Ncap) (u : ActualLiteralLiftedEndpoint E V) (hchart : u.onChart (η k) (Lchart k) (pole k) (T k))
      (hu : ActualLiteralEndpointAdmissible ctx a₀ t₀ a globalMask globalAmp c mOrder u),
      let R := (2:ℝ)^N
      let σ := (ctx.s:ℝ)/N
      let Dscale := c⁻¹*directionTestScale R σ (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a)
      (∀ Wjet : ℝ, 1≤Wjet →
        max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card:ℝ)*globalMask*Dscale≤Wjet →
        Measurable (u.symbol ctx a₀ t₀ a i) ∧
        (∀ x,ContDiff ℝ ∞ (fun q=>u.symbol ctx a₀ t₀ a i (x,q))) ∧
        (∀ x (q:DirectionSphere E),‖u.symbol ctx a₀ t₀ a i (x,q)‖≤1) ∧
        (∀ x (w:E),‖w‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun q=>u.symbol ctx a₀ t₀ a i (x,q)) w‖≤Wjet^j)) ∧
      ∀ (b : ℕ) (P : List (Fin d→Bool)) (j : Fin (endpointWordSplits u.word).length) (w : DirectionSphere E),
        ‖u.reachedCoeff ctx a₀ t₀ a b i P j w‖ₑ≤ENNReal.ofReal Cword := by
  obtain ⟨CR,hCR,Cword,hCword,HR⟩ := actualLiteralLifted_reached_uniform_budgetN (E:=E) (V:=V) (d:=d) dim mOrder
  have HH (k:Fin Ncap) := actualLiteralLifted_current_jet_budget_uniformN (E:=E) (V:=V) (d:=d)
    dim J mOrder (η k) (hη k) (hηc k) (Lchart k) (pole k) (T k) (hpole k) (ho k) (hηsupp k)
  choose CM hCM CA hCA HJ using HH
  let Cmask := CR+∑ k:Fin Ncap,CM k
  let Camp := 1+∑ k:Fin Ncap,CA k
  have hsum : 0≤∑ k:Fin Ncap,CM k := Finset.sum_nonneg (fun i _=>zero_le_one.trans (hCM i))
  have hMask : 1≤Cmask := hCR.trans (le_add_of_nonneg_right hsum)
  have hAmp : 1≤Camp := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>zero_le_one.trans (hCA i)))
  have hCRle : CR≤Cmask := le_add_of_nonneg_right hsum
  have hCMle (k:Fin Ncap) : CM k≤Cmask :=
    (Finset.single_le_sum (fun j _=>zero_le_one.trans (hCM j)) (Finset.mem_univ k)).trans (le_add_of_nonneg_left (zero_le_one.trans hCR))
  have hCAle (k:Fin Ncap) : CA k≤Camp :=
    (Finset.single_le_sum (fun j _=>zero_le_one.trans (hCA j)) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨Cmask,hMask,Camp,hAmp,Cword,hCword,?_⟩
  intro N ctx a₀ t₀ a i c globalMask globalAmp hc hc₁ hglobalMask hglobalAmp hRadius k u hchart hu
  dsimp only
  rcases u with ⟨ηu,Lu,eu,Tu,word,W,m,f⟩
  rcases hchart with ⟨rfl,rfl,rfl,rfl⟩
  let u : ActualLiteralLiftedEndpoint E V := ⟨η k,Lchart k,pole k,T k,word,W,m,f⟩
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let L := actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a
  let Dscale := c⁻¹*directionTestScale R σ L
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hmax (D:MaskDescriptor) (hD:D∈s) : D.2.1≤L :=
    actualDescentActiveLength_bound ctx.profile D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2
  have hpay : max 1 (s.card:ℝ)*(0:ℝ)≤c*R^σ := by simp; positivity
  obtain ⟨hDscale,hradius,_⟩ := actualDescriptor_symbol_budget ctx.tests s L hR hσ hc hc₁
    (Cmask:=0) le_rfl hRadius hmax hpay
  have hU : ActualLiteralEndpointAdmissible ctx a₀ t₀ a globalMask globalAmp c mOrder u := hu
  have hU' := hU.weaken hc ((hCMle k).trans hglobalMask) ((hCAle k).trans hglobalAmp) (zero_lt_one.trans_le (hCA k))
  have hU'' := hU.weaken hc (hCRle.trans hglobalMask) le_rfl
    (zero_lt_one.trans_le (hAmp.trans hglobalAmp))
  refine ⟨?_,?_⟩
  · intro Wjet hWjet hbudgetJ
    have hbudJ : max 1 (s.card:ℝ)*CM k*Dscale≤Wjet :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hCMle k).trans hglobalMask) (by positivity))
        (zero_le_one.trans hDscale)).trans hbudgetJ
    exact HJ k ctx a₀ t₀ a a i le_rfl word hU'.word_length W Wjet Dscale (CA k)
      hDscale hU'.scale_one hWjet le_rfl hradius hU'.mask_budget hbudJ m f
      hU'.spatialM hU'.modulationM hU'.spatial_bound hU'.modulation_bound
  · intro b P j w
    exact HR ctx a₀ t₀ a b i u (hpole k) (ho k) Dscale hDscale hU''.scale_one
      hradius hU''.mask_budget hU''.word_length P j w
end
end Falconer
