import Falconer.ActualFarProfilePayment

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- The physical dyadic far prefactor and the named D collision
width are exactly the two powers used by the far profile payment. -/
theorem actualNamedFar_dyadic_prefactors (d v b : ℕ) (hbv : b≤v) :
    (((2:ℝ)^v/(2:ℝ)^b)^(-((d:ℝ)-1)))*(((2:ℝ)^(v-b))⁻¹) =
      (2:ℝ)^(-((d:ℝ)-1)*((v:ℝ)-b))*(2:ℝ)^(-((v:ℝ)-b)) := by
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_sub (by norm_num : (0:ℝ)<2),
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_natCast,
    ← Real.rpow_neg (by norm_num : (0:ℝ)≤2),Nat.cast_sub hbv]
  congr 2 <;> ring

/-- Explicitly absorb the actual number of occupied coarse cells and
the fixed partner degree into the physical far-transition raw leading
cost. This matches the hLead input of shellNamedFar_profile_bound
with the same model mass and same named state maximum. -/
theorem actualNamedFar_coarse_leading_profile
    (d v b n₁ n₂ Kdeg : ℕ) (hbv : b≤v)
    (I loss₁ loss₂ K B₁ B₂ c Mb : ℝ)
    (hK : 0≤K) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂) (hc : 0<c)
    (h₁ : (n₁:ℝ)≤(2:ℝ)^(I+loss₁)) (h₂ : (n₂:ℝ)≤(2:ℝ)^(I+loss₂))
    (Z X : ℝ≥0∞)
    (hX : X≤(↑(n₁*n₂*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
      (ENNReal.ofReal (K*(B₁*B₂)*(c^(-((d:ℝ)-1))*
        (((2:ℝ)^v/(2:ℝ)^b)^(-((d:ℝ)-1))))*(Mb^4*((2:ℝ)^(v-b))⁻¹)) * Z)) :
    X≤ENNReal.ofReal ((K*(B₁*B₂)*c^(-((d:ℝ)-1))*((2*Kdeg+1)^(2*d):ℕ))*
      (2:ℝ)^(2*I+loss₁+loss₂)*
      (2:ℝ)^(-((d:ℝ)-1)*((v:ℝ)-b))*Mb^4*
      (2:ℝ)^(-((v:ℝ)-b))) * Z := by
  apply hX.trans
  have hcount : (n₁:ℝ)*(n₂:ℝ)≤(2:ℝ)^(2*I+loss₁+loss₂) := by
    calc
      _ ≤ (2:ℝ)^(I+loss₁)*(2:ℝ)^(I+loss₂) :=
        mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring
  let Q := ((2*Kdeg+1)^(2*d):ℕ)
  let A := K*(B₁*B₂)*c^(-((d:ℝ)-1))
  let T := (((2:ℝ)^v/(2:ℝ)^b)^(-((d:ℝ)-1)))
  let U := (((2:ℝ)^(v-b))⁻¹)
  have hA : 0≤A := by dsimp [A]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have hU : 0≤U := by dsimp [U]; positivity
  change (↑(n₁*n₂*Q):ℝ≥0∞)*(ENNReal.ofReal (K*(B₁*B₂)*(c^(-((d:ℝ)-1))*T)*(Mb^4*U))*Z) ≤ _
  have heOrig : K*(B₁*B₂)*(c^(-((d:ℝ)-1))*T)*(Mb^4*U)=A*T*Mb^4*U := by dsimp [A]; ring
  rw [heOrig]
  rw [← mul_assoc,← ENNReal.ofReal_natCast (n₁*n₂*Q),
    ← ENNReal.ofReal_mul (by positivity : 0≤((n₁*n₂*Q:ℕ):ℝ))]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  push_cast
  have hmul : (n₁:ℝ)*(n₂:ℝ)*Q*(A*T*Mb^4*U) ≤
      (2:ℝ)^(2*I+loss₁+loss₂)*Q*(A*T*Mb^4*U) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg Q))
      (by positivity)
  refine hmul.trans_eq ?_
  have he : T*U = (2:ℝ)^(-((d:ℝ)-1)*((v:ℝ)-b))*(2:ℝ)^(-((v:ℝ)-b)) :=
    actualNamedFar_dyadic_prefactors d v b hbv
  calc
    _ = A*Q*(2:ℝ)^(2*I+loss₁+loss₂)*Mb^4*(T*U) := by ring
    _ = _ := by rw [he]; dsimp [A,Q]; push_cast; ring

end
end Falconer
