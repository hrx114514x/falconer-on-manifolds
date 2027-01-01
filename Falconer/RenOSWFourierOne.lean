import Falconer.RenOSWProductPeak

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators
set_option maxHeartbeats 250000

/-- Unconditional α=1 case of the exact manuscript finite product
Fourier interface. This uses elementary collision energy and the
weighted peak estimate, not any sum-product or projection theorem. -/
theorem renRealProductFourierDecay_one (C₀ : ℝ) (hC₀ : 2 ≤ C₀) :
    renRealProductFourierDecay 1 C₀ := by
  let β : ℝ := 1/20
  let A : ℝ := 16*Real.pi
  let D : ℝ := 8*Real.pi
  let F : ℝ := renLiPairFrostCost C₀ D (1/2)
  let H := ∑' j : ℤ,TranslatedBinCollision.offsetWeight j
  let E : ℝ := 1+8*H*A*C₀^2
  have hβ : 0 < β := by norm_num [β]
  have hCpos : 0 < C₀ := by linarith
  have hA : 1 ≤ A := by unfold A; linarith [Real.pi_gt_three]
  have hA0 : 0 < A := by linarith
  have hD : 1 ≤ D := by unfold D; linarith [Real.pi_gt_three]
  have hF : 0 < F := renLiPairFrostCost_pos hC₀ hD
  have hH : 0 ≤ H := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  have hE : 0 < E := by positivity
  let R := C₀^4
  have hR : 1 ≤ R := one_le_pow₀ (by linarith)
  let C₁ := (128*F*E)^(1/5:ℝ)+R^β
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨2,by norm_num,β,C₁,hβ,hC₁,?_⟩
  intro ι _ w x η hη hx hw ht hpair
  let z := |η|
  have hz : 1 ≤ z := hη
  have hz0 : 0 < z := by linarith
  let X := fun i=>x i/2
  let T := A*z
  let ξ := T/2
  have hTz : z ≤ T := by unfold T; exact le_mul_of_one_le_left hz0.le hA
  have hT : 2 ≤ T := by unfold T A; nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ Real.pi by positivity),Real.pi_gt_three]
  have hT0 : 0 < T := by linarith
  have hX : ∀i,|X i| ≤ 1 := by
    intro i
    unfold X
    rw [abs_of_nonneg (by linarith [(hx i).1])]
    linarith [(hx i).2]
  have hphase : ‖renFiniteChar (renFiniteSumWeight w 2) (renFiniteProductValue x 2) (2*Real.pi*η)‖ =
      ‖renFiniteChar (renPairWeight w) (renPairProd X) ξ‖ := by
    rw [renOSW_pair_char_fin]
    have hs : renFiniteProductValue x 2=(fun p=>(2:ℝ)^2*renFiniteProductValue X 2 p) := by
      funext p
      unfold X
      rw [renFiniteProduct_half_value]
      field_simp
    rw [hs,renFiniteChar_rescale]
    have hm : 2*Real.pi*η*(2:ℝ)^2=A*η/2 := by unfold A; ring
    rw [hm]
    by_cases hη0 : 0 ≤ η
    · simp [z,T,ξ,abs_of_nonneg hη0]
    · have hn := lt_of_not_ge hη0
      have he : A*η/2= -ξ := by unfold ξ T z; rw [abs_of_neg hn]; ring
      rw [he,renFiniteChar_norm_even]
  rw [hphase]
  by_cases hzR : R ≤ z
  · let L := C₀/z
    let U := C₀⁻¹*z^(-β)
    have hL : 0 < L := by positivity
    have hLU : L ≤ U := by
      have H' : C₀^2 ≤ z^(1/2:ℝ) := by
        have H'' := Real.rpow_le_rpow (by positivity : 0≤C₀^4) hzR (by norm_num : (0:ℝ)≤1/2)
        rw [←Real.rpow_natCast,←Real.rpow_mul hCpos.le] at H''
        norm_num at H''
        simpa [Real.rpow_natCast] using H''
      have H'' : C₀^2≤z^(1-β) := H'.trans (Real.rpow_le_rpow_of_exponent_le hz (by norm_num [β]))
      unfold L U
      rw [div_le_iff₀ hz0,mul_assoc]
      apply (le_inv_mul_iff₀ hCpos).mpr
      have heq : z^(-β)*z=z^(1-β) := by
        calc
          _ = z^(-β)*z^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hz0]; congr 1; ring
      rw [heq]
      convert H'' using 1 <;> ring
    have hcapL : renFinitePairMass w x L ≤ C₀*L := by simpa only [Real.rpow_one] using hpair L le_rfl hLU
    have hmesh : 2*T⁻¹ ≤ L := by
      unfold L T
      rw [mul_inv_rev,mul_comm (z⁻¹) (A⁻¹),←mul_assoc,←div_eq_mul_inv]
      rw [div_le_div_iff_of_pos_right hz0]
      apply (div_le_iff₀ hA0).2
      nlinarith only [mul_le_mul hC₀ hA (by norm_num : (0:ℝ) ≤ 1) hCpos.le]
    have hEcap : renScalarEnergy w X T ≤ E := by
      have Hc : renCollisionMass w X T⁻¹ 0 ≤ C₀*L := by
        rw [renOSW_collision_half_pair]
        have Hmono : renFinitePairMass w x (2*T⁻¹) ≤ renFinitePairMass w x L := by
          unfold renFinitePairMass
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hw i)
          apply Finset.sum_le_sum
          intro j _
          by_cases Hij : |x i-x j| ≤ 2*T⁻¹
          · simp [Hij,Hij.trans hmesh]
          · simp only [Hij,if_false]
            split  <;> simp [hw j]
        exact Hmono.trans hcapL
      apply (renScalarEnergy_collision w X hw hT0).2.trans
      calc
        _  ≤  8*H*T*(C₀*L) := mul_le_mul_of_nonneg_left Hc (by positivity)
        _ = 8*H*A*C₀^2 := by unfold T L; field_simp <;> ring
        _  ≤  E := by unfold E; linarith
    have hh : 0 < T⁻¹ := inv_pos.mpr hT0
    have hDT : D*z=T/2 := by unfold T A D; ring
    have hhl : (T⁻¹)⁻¹/4 ≤ D*z := by rw [inv_inv,hDT]; linarith
    have hhu : D*z ≤ (T⁻¹)⁻¹/2 := by rw [inv_inv,hDT]
    have Hcap := renLiPairFrostman_from_manuscript w x hw ht hC₀ hD
      (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤1/2)
      (by norm_num : (0:ℝ)<1/8) hβ (by norm_num [β]) (by norm_num [β])
      hzR hh hhl hhu hpair
    have hFcap : ∀ r≥T⁻¹,∀c,renFiniteBallMass w X r c≤F*T^(1/8:ℝ)*r^(1/2:ℝ) := by
      intro r hr c
      simpa [F,X,Real.inv_rpow hT0.le,Real.rpow_neg hT0.le] using Hcap r hr c
    have H' := renOSW_product_peak hF.le hE.le w X hw ht hX hT
      (show T/4 ≤ ξ by unfold ξ; linarith) (show ξ ≤ T/2 by rfl) hFcap hEcap
    apply H'.trans
    have hpow : T^(-3/40:ℝ) ≤ z^(-β) :=
      (Real.rpow_le_rpow_of_nonpos hz0 hTz (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le hz (by norm_num [β]))
    exact mul_le_mul (by unfold C₁; linarith [Real.rpow_nonneg (by linarith : 0 ≤ R) β]) hpow
      (by positivity) hC₁.le
  · have H' := renFiniteChar_norm_le (renPairWeight w) (renPairProd X) (renPairWeight_nonneg w hw)
      (renPairWeight_total w ht) ξ
    apply H'.trans
    rw [Real.rpow_neg hz0.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hz0 _),one_mul]
    exact (Real.rpow_le_rpow hz0.le (le_of_not_ge hzR) hβ.le).trans (by unfold C₁; linarith [Real.rpow_nonneg (by positivity : 0≤128*F*E) (1/5:ℝ)])

end
end Falconer
