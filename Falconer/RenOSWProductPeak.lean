import Falconer.RenScalarProductPeak
import Falconer.RenScalarProductFourierFromLi

namespace Falconer
noncomputable section
open Classical Finset Set MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 350000

variable {ι : Type*} [Fintype ι]

/-- The high-density branch of the existing weighted peak argument
requires no scalar flattening. One base L² bound and one Frostman
coefficient cap suffice for the first actual doubled product. -/
theorem renOSW_product_peak {F E : ℝ} (hF : 0≤F) (hE : 0≤E)
    (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (hx : ∀i,|x i|≤1)
    {T ξ : ℝ} (hT : 2≤T) (hl : T/4≤ξ) (hu : ξ≤T/2)
    (hf : ∀r≥T⁻¹,∀c,renFiniteBallMass w x r c≤F*T^(1/8:ℝ)*r^(1/2:ℝ))
    (henergy : renScalarEnergy w x T≤E) :
    ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖ ≤
      (128*F*E)^(1/5:ℝ)*T^(-3/40:ℝ) := by
  have hT0 : 0<T := by linarith
  have hM : renScalarMoment w x 1 T≤renScalarEnergy w x T := by
    unfold renScalarMoment renScalarEnergy
    apply intervalIntegral.integral_mono_on hT0.le
    · exact ((renFiniteChar_continuous w x).norm.pow _).intervalIntegrable _ _
    · exact ((renFiniteChar_continuous w x).norm.pow _).intervalIntegrable _ _
    · intro z _
      exact pow_le_pow_of_le_one (norm_nonneg _) (renFiniteChar_norm_le w x hw ht z) (by norm_num)
  have H := renScalarMoment_product_peak w x hw ht hx 1 hT hl hu hF
    (by norm_num : 0<(1/2:ℝ)) hf
  have h4 : (4:ℝ)^(1/2:ℝ)=2 := by rw [←Real.sqrt_eq_rpow]; norm_num
  have H' : ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖^5≤(128*F*E)*T^(-3/8:ℝ) := by
    apply H.trans
    rw [h4,show (1/8:ℝ)-1/2= -3/8 by norm_num]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM.trans henergy) (by positivity)
      _ = _ := by norm_num; ring
  have Hroot := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 5) H' (by norm_num : 0≤(1/5:ℝ))
  rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _),Real.mul_rpow (by positivity)
    (Real.rpow_nonneg hT0.le _),←Real.rpow_mul hT0.le] at Hroot
  norm_num at Hroot
  simpa only [show (-3/40:ℝ)=-(3/40) by ring] using Hroot

theorem renOSW_collision_half_pair (w x : ι→ℝ) (r : ℝ) :
    renCollisionMass w (fun i=>x i/2) r 0=renFinitePairMass w x (2*r) := by
  unfold renCollisionMass renFinitePairMass
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_zero]
  have he : |x i/2-x j/2|≤r ↔ |x i-x j|≤2*r := by
    rw [show x i/2-x j/2=(x i-x j)/2 by ring,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num),mul_comm r]
  simp only [he]
  split <;> simp_all

/-- Exact doubled finite-index product from the pairing operation. -/
theorem renOSW_pair_char_fin (w x : ι→ℝ) (ξ : ℝ) :
    renFiniteChar (renPairWeight w) (renPairProd x) ξ =
      renFiniteChar (renFiniteSumWeight w 2) (renFiniteProductValue x 2) ξ := by
  let e : ι×ι ≃ (Fin 2→ι) := (finTwoArrowEquiv ι).symm
  unfold renFiniteChar
  exact Fintype.sum_equiv e _ _ (fun p=>by
    simp [e,renPairWeight,renPairProd,renFiniteSumWeight,renFiniteProductValue,Fin.prod_univ_two,finTwoArrowEquiv])

end
end Falconer
