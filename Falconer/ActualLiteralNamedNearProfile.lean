import Falconer.ActualLiteralNamedFullNear
import Falconer.ActualLiteralNamedFullWitnessConstruct
import Falconer.ActualBModelScalePacket

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Model ratios and the original centered profile in the literal
near rule, all on the same dyadic depth parameter. -/
theorem actualLiteralNear_model_packet
    (ctx : ActualLiteralNamedContext E d N) (m : ℕ→ℝ)
    (hModel : ctx.mass=actualDyadicModelMass N m)
    (hProfile : ctx.profile=actualDyadicCenteredProfile N d m)
    (a b v : ℕ) (hN : 0<N) (hab : a≤b) (hbv : b≤v) (hvN : v≤N) :
    let R := (2:ℝ)^N
    let I := m b-m a
    let ds := (d:ℝ)*((b:ℝ)-a)/N
    (∀ j,0<ctx.mass j) ∧
    ((2:ℝ)^v/(2:ℝ)^a)^d=R^ds*((2:ℝ)^v/(2:ℝ)^b)^d ∧
    (ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a)=R^(-2*I) ∧
    ctx.profile b-ctx.profile a=I-ds/2 := by
  dsimp only
  rw [hModel,hProfile]
  obtain ⟨hm,_,hr,hp,_,hs,_,_⟩ := actualB_model_scale_packet N d a b v hN hab hbv hvN m m
  refine ⟨hm,hs.symm,?_,hp⟩
  rw [hr,←Real.rpow_add (by positivity)]
  congr 1
  ring

/-- The actual lifted near prefactor is the precise raw profile
cost with zero additional direction cost. The grid degree and
reached normalized subword factors are independently paid by
the supplied small polynomial loss. -/
theorem actualLiteralNear_raw_coefficient
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a b v i : ℕ)
    (P Q P' Q' : List (Fin d→Bool)) (u₁ u₂ w₁ w₂ : ActualLiteralLiftedEndpoint E V)
    (C₁ C₂ : ℝ≥0∞) (k : ℕ) {R loss₁ loss₂ η : ℝ} (hR : 0<R)
    (hpoly : (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*(actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal≤R^η) :
    (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R^(-2*(ctx.profile b-ctx.profile a)+loss₁+loss₂)*
      (actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal ≤
      R^(actualLiteralRawExponent ctx (.lifted a₀ t₀ a v i P Q u₁ u₂)
        (.lifted a₀ t₀ b v i P' Q' w₁ w₂) .near (loss₁+loss₂+η)) := by
  calc
    _ = R^(-2*(ctx.profile b-ctx.profile a)+loss₁+loss₂)*
        ((((2*k+1:ℕ)^(2*d):ℕ):ℝ)*(actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal) := by ring
    _ ≤ R^(-2*(ctx.profile b-ctx.profile a)+loss₁+loss₂)*R^η :=
      mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hR.le _)
    _ = _ := by
      rw [←Real.rpow_add hR]
      congr 1
      unfold actualLiteralRawExponent actualNamedStepCost
      simp [ActualLiteralFullState.frame,ActualDescentFrame.start]
      ring

end
end Falconer
