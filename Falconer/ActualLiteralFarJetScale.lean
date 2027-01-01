import Falconer.ActualLiteralEndpointEnvelopeUniformN
import Falconer.ActualLiteralNamedPolyAbsorb
import Falconer.ActualSuffixWitnessBuffer

open Set
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- The actual persistent endpoint envelope permits a fresh current
jet scale. Its polynomial descriptor count and fixed chart constants
are uniformly absorbed before N. The pair product scale S=2Wjet
satisfies exactly the small contraction premise of the far split. -/
theorem actualLiteralFar_current_scale_uniformN (globalMask c σ₀ : ℝ)
    (hMask : 1≤globalMask) (hc : 0<c) (hc₁ : c≤1/2) (hσ : 0<σ₀) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N≥N₀→0<N→∀ (ctx : ActualLiteralNamedContext E d N)
     (a₀ t₀ a v : ℕ), v≤N→σ₀*(N:ℝ)≤ctx.s→
     a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v→
     let l := actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a
     let σ := (ctx.s:ℝ)/N
     let Dscale := c⁻¹*directionTestScale ((2:ℝ)^N) σ l
     let Wjet := max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card:ℝ)*globalMask*Dscale
     1≤Wjet ∧ 2*Wjet≤(2:ℝ)^ctx.s*directionTestScale ((2:ℝ)^N) σ l ∧ 2*Wjet≤(2:ℝ)^N := by
  have hcoeff : 0≤4*globalMask*c⁻¹ := by positivity
  obtain ⟨N₀,H⟩ := actualLiteral_dyadic_poly_absorb hcoeff hσ 2
  refine ⟨N₀,?_⟩
  intro N hN₀ hN ctx a₀ t₀ a v hv hs hsplit
  dsimp only
  let l := actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a
  let σ := (ctx.s:ℝ)/N
  let R := (2:ℝ)^N
  let Dscale := c⁻¹*directionTestScale R σ l
  let count := ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card:ℝ)
  let Wjet := max 1 count*globalMask*Dscale
  have hR : 0<R := by dsimp [R]; positivity
  have hR₁ : 1≤R := one_le_pow₀ (by norm_num)
  have hD : 1≤Dscale := by
    have hcI : 1≤c⁻¹ := (one_le_inv₀ hc).2 (by linarith)
    exact one_le_mul_of_one_le_of_one_le hcI (le_max_left _ _)
  have hW : 1≤Wjet := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hMask) hD
  have hcard : (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card≤(N+1)*((N+1)*2) :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (listedMaskDescriptors_card ctx.profile ctx.q N a₀ t₀)
  have hcount : max 1 count≤2*((N:ℝ)+1)^2 := by
    apply max_le
    · nlinarith
    · have H : count≤((N:ℝ)+1)*(((N:ℝ)+1)*2) := by dsimp [count]; exact_mod_cast hcard
      nlinarith
  have hpoly := H N hN₀
  have hσ₂ : R^σ₀≤(2:ℝ)^ctx.s := by
    dsimp [R]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hScale : 2*Wjet≤(2:ℝ)^ctx.s*directionTestScale R σ l := by
    calc
      _ = (2*max 1 count*globalMask*c⁻¹)*directionTestScale R σ l := by dsimp [Wjet,Dscale]; ring
      _ ≤ (4*globalMask*c⁻¹*((N:ℝ)+1)^2)*directionTestScale R σ l := by
        apply mul_le_mul_of_nonneg_right _ (by exact (directionTestScale_pos _ _ _).le)
        calc
          _ ≤ 2*(2*((N:ℝ)+1)^2)*globalMask*c⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num)) (by positivity)) (by positivity)
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpoly.trans hσ₂) (directionTestScale_pos _ _ _).le
  have hsum : ctx.s+l≤N := by
    have hL : 2*max l (10*ctx.s)<v := by
      unfold actualDescentSplit at hsplit
      omega
    have h₁ : l ≤ max l (10*ctx.s) := le_max_left _ _
    have h₂ : 10*ctx.s ≤ max l (10*ctx.s) := le_max_right _ _
    omega
  have hS : (2:ℝ)^ctx.s*directionTestScale R σ l≤(2:ℝ)^N := by
    have H := directionTestScale_le_pow hR₁ (by positivity : 0≤σ) l
    calc
      _ ≤ (2:ℝ)^ctx.s*(2:ℝ)^(l:ℝ) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = (2:ℝ)^(ctx.s+l) := by rw [Real.rpow_natCast,←pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hsum
  exact ⟨hW,hScale,hScale.trans hS⟩
end
end Falconer
