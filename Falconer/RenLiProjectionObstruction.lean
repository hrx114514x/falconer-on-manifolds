import Falconer.RenLiCoverEnergy

open Set Metric Finset MeasureTheory Filter
open scoped Pointwise BigOperators
namespace Falconer
noncomputable section
open Classical

/-- Quantitative real projection growth: assuming uniformly small
original X+aX for all a in the coefficient interval, the geometric
near/far decomposition forces this explicit covering obstruction.
No projection growth assumption enters the proof. -/
theorem renLi_projection_obstruction (X : Finset ℝ) {δ ρ K : ℝ}
    (hδ : 0<δ) (hρ : 0<ρ) (hK : 0<K)
    (hN : 0<(renBSGBallNum δ (X:Set ℝ):ℝ))
    (hcoarse : 0<(renBSGBallNum (2*ρ+2*δ) (X:Set ℝ):ℝ))
    (hsmall : ∀ a∈Icc (1/2:ℝ) (3/2),
        (renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ)):ℝ) ≤ K*(renBSGBallNum δ (X:Set ℝ):ℝ)) :
    1 ≤ 4*K*(renBSGBallNum δ (X:Set ℝ):ℝ)*δ/ρ +
      16*K^2/(renBSGBallNum (2*ρ+2*δ) (X:Set ℝ):ℝ) := by
  let N : ℝ := renBSGBallNum δ (X:Set ℝ)
  let C : ℝ := renBSGBallNum (2*ρ+2*δ) (X:Set ℝ)
  change 1 ≤ 4*K*N*δ/ρ + 16*K^2/C
  change 0<N at hN
  change 0<C at hcoarse
  obtain ⟨P,hPX,hsep,hcover⟩ := renLi_maximal_separated_net X (h:=4*δ) (by positivity)
  let m : ℝ := P.card
  have hm : N ≤ 4*m := by
    have H1 := renLi_cover_double X hδ.le
    have H2 := renLi_cover_double X (δ:=2*δ) (by positivity)
    have H3 := renBSGBallNum_le (4*δ) (X:Set ℝ) P hcover
    rw [show 2*(2*δ)=4*δ by ring] at H2
    have H : renBSGBallNum δ (X:Set ℝ) ≤ 4*P.card := by
      calc
        _ ≤ 2*renBSGBallNum (2*δ) (X:Set ℝ) := H1
        _ ≤ 2*(2*renBSGBallNum (4*δ) (X:Set ℝ)) := Nat.mul_le_mul_left 2 H2
        _ = 4*renBSGBallNum (4*δ) (X:Set ℝ) := by omega
        _ ≤ _ := Nat.mul_le_mul_left 4 H3
    unfold N m
    exact_mod_cast H
  have hmpos : 0 < m := by linarith
  have hlocal : ∀ y∈P, ((renLiLocal P y ρ).card:ℝ) ≤ K*N/C := by
    intro y hy
    apply (le_div_iff₀ hcoarse).mpr
    have H := renLi_local_count_from_sumset P X hPX y hδ.le hρ.le
      (fun u hu v hv huv=> by linarith [hsep u hu v hv huv])
    have H' : C*((renLiLocal P y ρ).card:ℝ) ≤
        (renBSGBallNum δ ((X:Set ℝ)+(X:Set ℝ)):ℝ) := by unfold C; exact_mod_cast H
    have hs := hsmall 1 (by norm_num)
    rw [one_smul] at hs
    rw [mul_comm]
    exact H'.trans hs
  have hmean := renLiProjectionEnergy_mean P hδ.le hρ (L:=K*N/C) (by positivity) hsep hlocal
  have hEi : Integrable (renLiProjectionEnergy P δ) renLiCoefficientMeasure := by
    unfold renLiProjectionEnergy
    exact integrable_finset_sum P (fun y _=>integrable_finset_sum P
      (fun z _=>renLiPairEnergy_integrable P δ y z))
  have henon (a:ℝ) : 0≤renLiProjectionEnergy P δ a := by
    unfold renLiProjectionEnergy renLiPairEnergy
    exact Finset.sum_nonneg (fun y _=>Finset.sum_nonneg (fun z _=>Finset.sum_nonneg
      (fun x _=>Finset.sum_nonneg (fun x' _=>by split <;> norm_num))))
  have hbound : ∀ᵐ a ∂renLiCoefficientMeasure,
      m^4/(K*N) ≤ renLiProjectionEnergy P δ a := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc (1/2:ℝ) (3/2)) measurableSet_Icc] with a ha
    apply (div_le_iff₀ (mul_pos hK hN)).mpr
    rw [mul_comm]
    exact (renLi_projection_cover_lower P X hPX (a:=a) hδ.le).trans
      (mul_le_mul_of_nonneg_right (hsmall a ha) (henon a))
  have hlow := integral_mono_ae (integrable_const (m^4/(K*N))) hEi hbound
  rw [integral_const,smul_eq_mul,renLiCoefficientMeasure_real,one_mul] at hlow
  have hmean' : m^4/(K*N) ≤ m^4*(4*δ/ρ)+m^2*(K*N/C) := hlow.trans hmean
  have hnorm' := div_le_div_of_nonneg_right hmean' (show 0 ≤ m^4 by positivity)
  have hnorm : 1/(K*N) ≤ 4*δ/ρ+(K*N/C)/m^2 := by
    convert hnorm' using 1 <;> field_simp [ne_of_gt hmpos,ne_of_gt hK,ne_of_gt hN,ne_of_gt hcoarse,ne_of_gt hρ] <;> ring
  have hm2 : N^2 ≤ 16*m^2 := by nlinarith [mul_le_mul hm hm hN.le (show 0 ≤ 4*m by positivity)]
  have hterm : K*N/C/m^2 ≤ 16*K/(N*C) := by
    calc
      _ = K/(N*C)*(N^2/m^2) := by field_simp [ne_of_gt hN,ne_of_gt hcoarse,ne_of_gt hmpos]; ring
      _ ≤ K/(N*C)*16 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (show 0 < m^2 by positivity)).mpr hm2) (by positivity)
      _ = _ := by ring
  have hfinal := (hnorm.trans (add_le_add_left hterm _))
  have hmul := mul_le_mul_of_nonneg_right hfinal (show 0≤K*N by positivity)
  convert hmul using 1 <;> field_simp [ne_of_gt hK,ne_of_gt hN,ne_of_gt hcoarse,ne_of_gt hρ] <;> ring

end
end Falconer
