import Falconer.ActualLiteralOuterLiftBudgetCharts
import Falconer.ActualLiteralOuterInitialAdmissible
import Falconer.ActualLiteralOuterMaskScale
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d:ℕ}
/-- One common fixed-before-N envelope pays actual outer A words,
B symbols, reached singleton coefficients and every duplicated
persistent initial child pair. It can dominate any previously
fixed inner high/direct constants. -/
theorem actualLiteralOuter_endpoint_family_uniform
    (dim J mOrder K:ℕ) [Fact (Module.finrank ℝ E=dim+1)]
    (η:Fin K→E→ℝ) (hη:∀ k,ContDiff ℝ ∞ (η k)) (hηc:∀ k,HasCompactSupport (η k))
    (L:Fin K→(ℝ×V)≃L[ℝ] E) (pole:Fin K→E) (T:Fin K→V→ₗᵢ[ℝ] E)
    (hpole:∀ k,‖pole k‖=1) (ho:∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hsupp:∀ k,tsupport (η k)⊆{q|0<((L k).symm q).1})
    (CM₀ CA₀ CW₀:ℝ) :
    ∃ CM≥(1:ℝ),∃ CA≥(1:ℝ),∃ CW≥(0:ℝ),CM₀≤CM ∧ CA₀≤CA ∧ CW₀≤CW ∧
    ∀ {N:ℕ} (ctx:ActualLiteralNamedContext E d N) (hN:0<N) (hq:0<ctx.q)
      (c i LD:ℕ) (hc:c≤N) (hc4:4*c≤N) (hLD:N-c≤2*LD)
      (ctest:ℝ) (hctest:0<ctest) (hctest₁:ctest≤1/2)
      (hRad:∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) ctest j)
      (hPay:(((N+1)*((N+1)*2)+1:ℕ):ℝ)*CM≤ctest*(2:ℝ)^ctx.s)
      (k:Fin K) (F:E≃ᵐ E) (word:List (Fin (Module.finrank ℝ V))) (hword:word.length ≤ mOrder)
      (W Wjet amp:ℝ) (hW:1≤W) (hWjet:1≤Wjet) (hamp:CA≤amp)
      (hWb:rejectionSymbolBudget ((2:ℝ)^ctx.s) ((2:ℝ)^LD)≤W)
      (hWj:rejectionSymbolBudget ((2:ℝ)^ctx.s) ((2:ℝ)^LD)≤Wjet)
      (m:E→ℂ) (hm:Measurable m) (hmB:∀ x,‖m x‖≤1) (ex:E→H) (hex:Measurable ex) (ξ:H),
      let u := actualLiteralOuterLiftEndpoint ctx F (η k) (L k) (pole k) (T k) word W amp m ex ξ
      Measurable (actualLiteralOuterLiftSymbol ctx c i u) ∧
      (∀ x,ContDiff ℝ ∞ (fun q=>actualLiteralOuterLiftSymbol ctx c i u (x,q))) ∧
      (∀ x (q:DirectionSphere E),‖actualLiteralOuterLiftSymbol ctx c i u (x,q)‖≤1) ∧
      (∀ x q,‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>actualLiteralOuterLiftSymbol ctx c i u (x,w)) q‖≤Wjet^j) ∧
      (∀ P:List (Fin d→Bool),∀ j:Fin (endpointWordSplits word).length,∀ q:E,
        ‖actualLiteralOuterReachedCoeff ctx c i P u j q‖ₑ≤ENNReal.ofReal CW) ∧
      (∀ j:Fin (endpointWordSplits word).length,
        ActualLiteralPairAdmissible ctx c N c CM CA ctest mOrder η L pole T (u.childWord j) (u.childWord j)) := by
  obtain ⟨CM₁,hCM₁,CA₁,hCA₁,HB⟩ := actualLiteralOuterLift_budget_chartsN (E:=E) (V:=V) (d:=d)
    dim J mOrder K η hη hηc L pole T hpole ho hsupp
  obtain ⟨CM₂,hCM₂,CW₂,hCW₂,HR⟩ := actualLiteralOuterReachedCoeff_uniformN (E:=E) (V:=V) (d:=d) dim mOrder
  let CM := max CM₀ (max CM₁ CM₂)
  let CA := max CA₀ CA₁
  let CW := max CW₀ CW₂
  have hCM : 1≤CM := hCM₁.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCA : 1≤CA := hCA₁.trans (le_max_right _ _)
  have hCW : 0≤CW := hCW₂.trans (le_max_right _ _)
  refine ⟨CM,hCM,CA,hCA,CW,hCW,le_max_left _ _,le_max_left _ _,le_max_left _ _,?_⟩
  intro N ctx hN hq c i LD hc hc4 hLD ctest hctest hctest₁ hRad hPay k F word hword W Wjet amp hW hWjet hamp hWb hWj m hm hmB ex hex ξ
  dsimp only
  let Dscale := ctest⁻¹*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N) LD
  let ss := outerMaskDescriptors ctx.profile ctx.q N c
  let u := actualLiteralOuterLiftEndpoint ctx F (η k) (L k) (pole k) (T k) word W amp m ex ξ
  obtain ⟨hDscale,hRadius,hBudget⟩ := actualLiteralOuter_mask_scale ctx.tests ctx.profile ctx.q N c ctx.s LD
    hq hN hc hc4 hLD hctest hctest₁ (zero_le_one.trans hCM) hRad hPay
  have hmul₁ : max 1 (ss.card:ℝ)*CM₁*Dscale ≤ max 1 (ss.card:ℝ)*CM*Dscale := by
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hmul₂ : CM₂*Dscale ≤ max 1 (ss.card:ℝ)*CM*Dscale := by
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hDscale)
    exact (show CM₂≤CM from (le_max_right _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_left (zero_le_one.trans hCM) (le_max_left _ _))
  have hamp' : 0<amp := zero_lt_one.trans_le (hCA.trans hamp)
  obtain ⟨hmU,hfU,hmB',hfB'⟩ := actualLiteralOuterLiftEndpoint_properties ctx F (η k) (L k) (pole k) (T k)
    word W amp hamp' m hm hmB ex hex ξ
  obtain ⟨hM,hSmooth,hUnit,hJet⟩ := HB k ctx c i hq hc hc4 word hword W Wjet Dscale amp hW hWjet hDscale
    ((le_max_right CA₀ CA₁).trans hamp) hRadius
    (hmul₁.trans (hBudget.trans hWb)) (hmul₁.trans (hBudget.trans hWj))
    u.spatial u.modulation hmU hfU hmB' hfB'
  refine ⟨hM,hSmooth,hUnit,hJet,?_,?_⟩
  · intro P j q
    exact (HR ctx c i P u (hpole k) (ho k) Dscale hDscale hW
      (fun p=>hRadius _ (Finset.mem_insert_self _ _) p) (hmul₂.trans (hBudget.trans hWb)) hword j q).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · intro j
    exact actualLiteralOuter_initial_pair_admissible ctx c F η L pole T k word mOrder hword W amp CM CA ctest hW
      (zero_le_one.trans hCM) (zero_lt_one.trans_le hCA) hamp hctest m hm hmB ex hex ξ Dscale
      (actualLiteralOuter_active_scale_le ctx.profile ctx.q N c LD hq hc hc4 hLD _ _ _ (by positivity) hctest)
      hq (hBudget.trans hWb) j
end
end Falconer
