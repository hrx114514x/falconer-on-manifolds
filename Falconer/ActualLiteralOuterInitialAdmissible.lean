import Falconer.ActualLiteralOuterLiftTransport
import Falconer.ActualLiteralPairAdmissible
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d N Ncap : ℕ}

/-- The genuine outer A endpoint gives a legal persistent initial
pair on the single class [c,N]: the same actual subword/cap is
duplicated, while its two angular integration variables remain
independent. This is derived from the exact reached representation,
not a common-cap assumption for arbitrary raw H. -/
theorem actualLiteralOuter_initial_pair_admissible
    (ctx : ActualLiteralNamedContext E d N) (c : ℕ) (F : E≃ᵐ E)
    (η : Fin Ncap→E→ℝ) (L : Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole : Fin Ncap→E) (T : Fin Ncap→V→ₗᵢ[ℝ] E) (k : Fin Ncap)
    (word : List (Fin (Module.finrank ℝ V))) (mOrder:ℕ) (hWord:word.length ≤ mOrder)
    (W amp Cmask Camp ctest : ℝ) (hW:1≤W) (hCmask:0≤Cmask) (hCamp:0<Camp) (hamp:Camp≤amp) (hctest:0<ctest)
    (m : E→ℂ) (hm:Measurable m) (hmB:∀ x,‖m x‖≤1)
    (ex:E→H) (hex:Measurable ex) (ξ:H)
    (Dscale : ℝ)
    (hDscale : ctest⁻¹*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N)
      (actualDescentActiveLength ctx.profile ctx.q N c N c)≤Dscale)
    (hq:0<ctx.q)
    (hBudget : max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*Cmask*Dscale≤W)
    (j : Fin (endpointWordSplits word).length) :
    let u := actualLiteralOuterLiftEndpoint ctx F (η k) (L k) (pole k) (T k) word W amp m ex ξ
    ActualLiteralPairAdmissible ctx c N c Cmask Camp ctest mOrder η L pole T (u.childWord j) (u.childWord j) := by
  dsimp only
  let u := actualLiteralOuterLiftEndpoint ctx F (η k) (L k) (pole k) (T k) word W amp m ex ξ
  have hcard : ((actualNamedActiveDescriptors ctx.profile ctx.q N c N c).card:ℝ)≤
      (outerMaskDescriptors ctx.profile ctx.q N c).card := by
    rw [actualNamedActiveDescriptors_at_base ctx.profile hq]
    exact_mod_cast Finset.card_le_card (Finset.subset_insert _ _)
  have hD0 : 0≤ctest⁻¹*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N)
      (actualDescentActiveLength ctx.profile ctx.q N c N c) :=
    mul_nonneg (inv_nonneg.mpr hctest.le) (directionTestScale_pos _ _ _).le
  have hmask : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N c N c).card:ℝ)*Cmask*
      (ctest⁻¹*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N)
        (actualDescentActiveLength ctx.profile ctx.q N c N c))≤W :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (max_le_max le_rfl hcard) hCmask) hDscale hD0 (by positivity)).trans hBudget
  have hmod : Measurable u.modulation :=
    actualLiteralHighLiftEndpoint_modulation_measurable ctx F (η k) (L k) (pole k) (T k)
      word W amp ex hex ξ
  have hmodB : ∀ x,‖u.modulation x‖≤Camp⁻¹ := fun x=>
    (actualLiteralHighLiftEndpoint_modulation_bound ctx F (η k) (L k) (pole k) (T k)
      word W amp (hCamp.trans_le hamp) ex ξ x).trans (inv_anti₀ hCamp hamp)
  have hsp : Measurable u.spatial := hm.mul ctx.rootSpatial_measurable
  have hspB (x:E) : ‖u.spatial x‖≤1 := by
    change ‖m x*ctx.rootSpatial x‖≤1
    rw [norm_mul]
    exact (mul_le_mul (hmB x) (ctx.rootSpatial_bound x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hu : ActualLiteralEndpointAdmissible ctx c N c Cmask Camp ctest mOrder u :=
    ⟨hW,hmask,hWord,hsp,hmod,hspB,hmodB⟩
  have hp : ActualLiteralPairAdmissible ctx c N c Cmask Camp ctest mOrder η L pole T u u :=
    ⟨⟨k,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩,hu,hu⟩
  exact hp.childWords le_rfl hCmask hctest j j
end
end Falconer
