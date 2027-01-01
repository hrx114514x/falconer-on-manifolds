import Falconer.RenScalarProductFourierDense
import Falconer.RenScalarMixedFrostman
namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000
variable {ι : Type*} [Fintype ι]

/-- Every original ball of radius r produces a genuine square
of weighted pairs at distance at most 2r. This transfers the
manuscript's pair-mass (rather than pointwise ball) hypothesis. -/
theorem renFiniteBallMass_sq_le_pair (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {r R c : ℝ} (hR : 2*r≤R) :
    (renFiniteBallMass w x r c)^2≤renFinitePairMass w x R := by
  unfold renFiniteBallMass renFinitePairMass
  rw [pow_two,Finset.sum_mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hi : |x i-c|≤r <;> by_cases hj : |x j-c|≤r
  · have h : |x i-x j|≤R := by
      have H := abs_sub_le (x i) c (x j)
      rw [abs_sub_comm c (x j)] at H
      linarith
    simp [hi,hj,h]
  all_goals simp only [hi,hj,if_false,zero_mul,mul_zero]
  all_goals exact mul_nonneg (hw i) (by split <;> simp [hw j])

theorem renFiniteBallMass_nonneg (w x : ι→ℝ) (hw : ∀i,0≤w i) (r c : ℝ) :
    0≤renFiniteBallMass w x r c := by
  unfold renFiniteBallMass
  exact Finset.sum_nonneg (fun i _=>by split <;> simp [hw i])

theorem renFiniteBallMass_le_one (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (r c : ℝ) :
    renFiniteBallMass w x r c≤1 := by
  unfold renFiniteBallMass
  rw [←ht]
  exact Finset.sum_le_sum (fun i _=>by split <;> simp [hw i])

theorem renFiniteBallMass_rescale_half (w x : ι→ℝ) (r c : ℝ) :
    renFiniteBallMass w (fun i=>x i/2) r c=renFiniteBallMass w x (2*r) (2*c) := by
  unfold renFiniteBallMass
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  congr 1
  rw [show x i/2-c=(x i-2*c)/2 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),div_le_iff₀ (by norm_num)]
  rw [mul_comm r]

/-- A pair Frostman cap at the original physical resolution gives
a pointwise ball cap for the normalized half-size original law. -/
theorem renFiniteBallMass_half_pair_frostman (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {r R C α κ c : ℝ} (hR0 : 0<R) (hR1 : R≤1) (hR : 4*r≤R)
    (hC : 0≤C) (hκ : κ≤α/2)
    (hpair : renFinitePairMass w x R≤C*R^α) :
    renFiniteBallMass w (fun i=>x i/2) r c≤Real.sqrt C*R^κ := by
  rw [renFiniteBallMass_rescale_half]
  have H := (renFiniteBallMass_sq_le_pair w x hw (r:=2*r) (R:=R) (c:=2*c) (by linarith)).trans hpair
  have H' : renFiniteBallMass w x (2*r) (2*c)≤Real.sqrt (C*R^α) := by
    apply (Real.le_sqrt (renFiniteBallMass_nonneg w x hw _ _) (by positivity)).mpr
    exact H
  apply H'.trans
  rw [Real.sqrt_mul hC]
  simp_rw [Real.sqrt_eq_rpow]
  rw [←Real.rpow_mul hR0.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_ge hR0 hR1 (by linarith)

end
end Falconer
