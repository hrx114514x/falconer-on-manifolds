import Falconer.ActualLiteralNamedFullGlobal
import Falconer.ActualNamedDescentExponent
open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d N : ℕ}
/-- Exact raw power bound for the literal complete actual local family;
the finite path cardinality and error are paid once. -/
theorem ActualLiteralLocalFamily.rawExponent
    (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d → Prop)
    {R err common expensive termLoss l η T : ℝ}
    (hR : 1≤R) (herr : 0≤err) (hc : 0≤common) (he : 0≤expensive) (hl : 0≤l)
    (hq : 0<ctx.q) (hs : 0<ctx.s) (hsq : ctx.s≤ctx.q)
    (hLip : ∀ m n : ℕ,m≤n → |ctx.profile n-ctx.profile m|≤l*((n:ℝ)-m))
    (data : ActualLiteralLocalFamily ctx good R err common expensive termLoss)
    (x : ActualLiteralAdmissible E V d good) (hx : x.val.frame.finish≤N)
    (hη : 0≤η) (hterm : 0≤termLoss) (hT : η≤T) (herr' : err≤R^(-T))
    (htwo : 2≤R^η) (hK : (((4*(N/ctx.q)+5)+N/ctx.s:ℕ):ℝ)≤R^η) :
    let M := 4*(N/ctx.q)+5
    let K := M+N/ctx.s
    ctx.fullEnergy x.val≤R^(2*ctx.profile x.val.frame.start-actualFramePotential ctx.profile l ctx.q x.val.frame+
      (K:ℝ)*common+(M:ℝ)*expensive+l*(10*ctx.q)+termLoss+η) := by
  have H := data.global ctx good hR herr hc he hl hq hs hsq hLip x hx
  dsimp only [actualFramePaidEnergy] at H ⊢
  exact actual_named_paid_to_raw_exponent hR hη hterm hK herr herr' hT htwo H

/-- The original unlifted angular state energy in the outer mixed
shell argument is the exact ENNReal H of that literal class.
Finiteness ensures the conversion from the proved real bound is exact. -/
theorem ActualLiteralLocalFamily.angularExponent
    (ctx : ActualLiteralNamedContext E d N)
    (good : ActualLiteralFullState E V d → Prop)
    {R err common expensive termLoss l η T : ℝ}
    (hR : 1≤R) (herr : 0≤err) (hc : 0≤common) (he : 0≤expensive) (hl : 0≤l)
    (hq : 0<ctx.q) (hs : 0<ctx.s) (hsq : ctx.s≤ctx.q)
    (hLip : ∀ m n : ℕ,m≤n → |ctx.profile n-ctx.profile m|≤l*((n:ℝ)-m))
    (data : ActualLiteralLocalFamily ctx good R err common expensive termLoss)
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
    (hvalid : ActualLiteralFullState.valid (.raw (.angular a₀ t₀ a v i P Q m₁ m₂) : ActualLiteralFullState E V d))
    (hgood : good (.raw (.angular a₀ t₀ a v i P Q m₁ m₂)))
    (hv : v≤N) (hfinite : ctx.angularEnergy a₀ t₀ a v i P Q m₁ m₂≠⊤)
    (hη : 0≤η) (hterm : 0≤termLoss) (hT : η≤T) (herr' : err≤R^(-T))
    (htwo : 2≤R^η) (hK : (((4*(N/ctx.q)+5)+N/ctx.s:ℕ):ℝ)≤R^η) :
    let M := 4*(N/ctx.q)+5
    let K := M+N/ctx.s
    ctx.angularEnergy a₀ t₀ a v i P Q m₁ m₂≤
      ENNReal.ofReal (R^(2*ctx.profile a-intervalPotential ctx.profile l (10*ctx.q) a v+
        (K:ℝ)*common+(M:ℝ)*expensive+l*(10*ctx.q)+termLoss+η)) := by
  let x : ActualLiteralAdmissible E V d good := ⟨.raw (.angular a₀ t₀ a v i P Q m₁ m₂),hvalid,hgood⟩
  have H := data.rawExponent ctx good hR herr hc he hl hq hs hsq hLip x hv hη hterm hT herr' htwo hK
  change (ctx.angularEnergy a₀ t₀ a v i P Q m₁ m₂).toReal≤_ at H
  rw [←ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal H
end
end Falconer
