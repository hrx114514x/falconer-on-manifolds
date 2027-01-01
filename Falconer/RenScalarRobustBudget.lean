import Falconer.RenScalarLiBudgetScale
import Falconer.RenScalarMultiplierLocalize

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000

/-- Only the three elementary costs in the robust projection route
are needed; no inverse BSG mixed-set exponent enters. -/
theorem renRobustBudget_inverse (J : ℕ) {η b R : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hR : 1 ≤ R)
    (hηR : η⁻¹ ≤ R) (hbR : b⁻¹ ≤ R) (hJR : (J+1:ℝ) ≤ R) :
    (renLiCollisionLambda η J)⁻¹ ≤ 22*R^5 ∧
    renLiCollisionD b ≤ 7*R ∧
    (((2*⌈2*(2/b+2)⌉+3).toNat):ℝ) ≤ 21*R := by
  refine ⟨?_,?_,?_⟩
  · unfold renLiCollisionLambda
    rw [inv_div,div_eq_mul_inv]
    have HJ := pow_le_pow_left₀ (show 0 ≤ (J+1:ℝ) by positivity) hJR 4
    exact (mul_le_mul (mul_le_mul_of_nonneg_left HJ (by norm_num)) hηR
      (inv_nonneg.mpr hη.le) (by positivity)).trans_eq (by ring)
  · unfold renLiCollisionD
    have H' := Int.ceil_nonneg (inv_nonneg.mpr hb.le)
    have e : (((2*⌈b⁻¹⌉+3).toNat:ℤ):ℝ)=2*(⌈b⁻¹⌉:ℤ)+3 := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [←Int.cast_natCast,e]
    linarith [Int.ceil_lt_add_one (b⁻¹)]
  · have H' := Int.ceil_nonneg (show 0 ≤ 2*(2/b+2) by positivity)
    have e : (((2*⌈2*(2/b+2)⌉+3).toNat:ℤ):ℝ)=2*(⌈2*(2/b+2)⌉:ℤ)+3 := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [←Int.cast_natCast,e]
    have Hc := Int.ceil_lt_add_one (2*(2/b+2))
    have he : 2*(2/b+2)+1=4*b⁻¹+5 := by ring
    rw [he] at Hc
    linarith

variable {ι ω : Type*} [Fintype ι] [Fintype ω]

/-- Restrict the original coefficient law only by removing multipliers
too close to zero; no localization into a relative ratio bin is used
in the robust projection proof. -/
theorem renAffineMultiplier_remove_nearzero (w x : ι → ℝ) (u y : ω → ℝ)
    (hw : ∀i,0 ≤ w i) (ht : ∑i,w i=1) (hu : ∀j,0 ≤ u j)
    {h η b : ℝ} (hh : 0 < h) (hη : 0 < η) (hE : 0 < renCollisionMass w x h 0)
    (hnear : renFiniteBallMass u y b 0 ≤ η/10)
    (H : η*renCollisionMass w x h 0 ≤
      ∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) :
    let T := Finset.univ.filter (fun j=>¬ |y j| ≤ b)
    T.Nonempty ∧ η/2*renCollisionMass w x h 0 ≤
      ∑j∈T,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0 := by
  dsimp only
  let E := renCollisionMass w x h 0
  let f := fun j=>renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0
  let v := fun j=>u j*f j
  let S := Finset.univ.filter (fun j=>¬ |y j| ≤ b)
  let B₀ := Finset.univ.filter (fun j=>|y j| ≤ b)
  have hsmall : ∑j∈B₀,v j ≤ η/2*E := by
    calc
      _  ≤  ∑j∈B₀,u j*(5*E) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (renAffineCollision_uniform w x hw ht hh (y j)) (hu j)
      _ = renFiniteBallMass u y b 0*(5*E) := by
        rw [←Finset.sum_mul]
        unfold renFiniteBallMass B₀
        simp only [sub_zero,Finset.sum_filter]
      _  ≤  η/10*(5*E) := mul_le_mul_of_nonneg_right hnear (by positivity)
      _ = _ := by ring
  have hbig : η/2*E ≤ ∑j∈S,v j := by
    have Hsplit : (∑j∈B₀,v j)+(∑j∈S,v j)=∑j,v j :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j=>|y j| ≤ b) v
    change η*E ≤ ∑j,v j at H
    linarith
  have hpos : 0 < ∑j∈S,v j := (by positivity : 0 < η/2*E).trans_le hbig
  have hSn : S.Nonempty := by
    by_contra Hn
    rw [Finset.not_nonempty_iff_eq_empty.mp Hn,Finset.sum_empty] at hpos
    exact (lt_irrefl _ hpos)
  exact ⟨hSn,hbig⟩

end
end Falconer
