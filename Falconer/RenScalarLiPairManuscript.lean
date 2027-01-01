import Falconer.RenScalarPairBall
import Falconer.RenScalarLiDyadicAsymptotic

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000

theorem renLiDyadic_band {f : ℝ} (hf : 1≤f) :
    ∃ n : ℕ, (renDyadicWeightFloor n)⁻¹/4≤f ∧ f≤(renDyadicWeightFloor n)⁻¹/2 := by
  have Ht : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have H : ∃ n : ℕ,2*f≤(2:ℝ)^n := (Ht.eventually (eventually_ge_atTop (2*f))).exists
  let n := Nat.find H
  have hn : 2*f≤(2:ℝ)^n := Nat.find_spec H
  have hnz : n≠0 := by
    intro he
    rw [he,pow_zero] at hn
    linarith
  have hp : (2:ℝ)^(n-1)<2*f := lt_of_not_ge (Nat.find_min H (show n-1<Nat.find H by omega))
  have he : (2:ℝ)^n=2*(2:ℝ)^(n-1) := by
    nth_rw 1 [show n=n-1+1 by omega]
    rw [pow_succ,mul_comm]
  refine ⟨n,?_,?_⟩ <;> unfold renDyadicWeightFloor <;> rw [inv_inv]
  · linarith
  · linarith

def renLiPairFrostCost (C₀ D κ : ℝ) :=
  1+Real.sqrt C₀*(max 4 (4*D*C₀))^κ+(4*C₀)^κ

theorem renLiPairFrostCost_pos {C₀ D κ : ℝ} (hC₀ : 2≤C₀) (hD : 1≤ D) :
    0<renLiPairFrostCost C₀ D κ := by
  unfold renLiPairFrostCost
  have H : 0≤ max (4:ℝ) (4*D*C₀) := (by norm_num : (0:ℝ)≤4).trans (le_max_left _ _)
  positivity

/-- Actual manuscript pair-mass hypothesis need not extend to the
whole radius range. The small missing radii are charged at the
fixed lower endpoint; large radii are paid for by the allowed h^-ζ
loss. This avoids replacing original pair caps by an unjustified
uniform Frostman estimate. -/
theorem renLiPairFrostman_from_manuscript {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    {C₀ D α κ ζ e η h : ℝ}
    (hC₀ : 2≤C₀) (hD : 1≤ D) (hκ : 0<κ) (hκα : κ≤α/2) (hζ : 0<ζ)
    (he : 0<e) (he1 : e≤1/2) (heκ : e*κ≤ζ)
    (hη : C₀^4≤η) (hh : 0<h) (hhl : h⁻¹/4≤ D*η) (hhu : D*η≤ h⁻¹/2)
    (hpair : ∀r,C₀/η≤r → r≤C₀⁻¹*η^(-e) → renFinitePairMass w x r≤C₀*r^α) :
    ∀s≥h,∀c,renFiniteBallMass w (fun i=>x i/2) s c≤renLiPairFrostCost C₀ D κ*h^(-ζ)*s^κ := by
  let L := C₀/η
  let U := C₀⁻¹*η^(-e)
  let M := max (4:ℝ) (4*D*C₀)
  let F := renLiPairFrostCost C₀ D κ
  have hC : 0<C₀ := by linarith
  have hη1 : 1≤η := (one_le_pow₀ (by linarith : (1:ℝ)≤C₀)).trans hη
  have hη0 : 0<η := by linarith
  have hL : 0<L := by positivity
  have hU : 0<U := by positivity
  have hF0 : 0<F := renLiPairFrostCost_pos hC₀ hD
  have hM : 0< M := (by norm_num : (0:ℝ)<4).trans_le (le_max_left _ _)
  have hU1 : U≤1 := by
    unfold U
    exact (mul_le_mul ((inv_le_one₀ hC).mpr (by linarith)) (Real.rpow_le_one_of_one_le_of_nonpos hη1 (by linarith)) (by positivity) (by norm_num)).trans_eq (by norm_num)
  have hLU : L≤ U := by
    have H' : C₀^2≤η^(1/2:ℝ) := by
      have H'' := Real.rpow_le_rpow (by positivity : 0≤C₀^4) hη (by norm_num : (0:ℝ)≤1/2)
      rw [←Real.rpow_natCast,←Real.rpow_mul hC.le] at H''
      norm_num at H''
      simpa [Real.rpow_natCast] using H''
    have H'' : C₀^2≤η^(1-e) := H'.trans (Real.rpow_le_rpow_of_exponent_le hη1 (by linarith))
    unfold L U
    rw [div_le_iff₀ hη0,mul_assoc]
    apply (le_inv_mul_iff₀ hC).mpr
    have heq : η^(-e)*η=η^(1-e) := by
      calc
        _ = η^(-e)*η^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hη0]; congr 1; ring
    rw [heq]
    convert H'' using 1 <;> ring
  have hηh : η≤ h⁻¹ := by
    have HH : η≤D*η := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hη0.le]
    exact HH.trans (hhu.trans (by linarith [inv_pos.mpr hh]))
  have hh1 : h≤1 := by simpa only [inv_inv] using (inv_le_one₀ (inv_pos.mpr hh)).mpr (hη1.trans hηh)
  have hhz : 1≤ h^(-ζ) := by
    rw [Real.rpow_neg hh.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hh _)).mpr (Real.rpow_le_one hh.le hh1 hζ.le)
  have hLh : L≤4*D*C₀*h := by
    unfold L
    apply (div_le_iff₀ hη0).mpr
    have H := mul_le_mul_of_nonneg_right hhl (show 0≤4*h by positivity)
    have H' : h⁻¹/4*(4*h)=1 := by field_simp; ring
    rw [H'] at H
    nlinarith only [mul_le_mul_of_nonneg_left H hC.le]
  intro s hs c
  have hs0 := hh.trans_le hs
  let R:=max (4*s) L
  have hR : 0<R := hL.trans_le (le_max_right _ _)
  have hRS : R≤M*s := by
    apply max_le
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le
    · apply hLh.trans
      exact mul_le_mul (le_max_right _ _) hs hh.le hM.le
  by_cases hRU : R≤ U
  · have H := renFiniteBallMass_half_pair_frostman w x hw (c:=c) hR (hRU.trans hU1)
      (le_max_left _ _) hC.le hκα (hpair R (le_max_right _ _) hRU)
    apply H.trans
    calc
      _ ≤ Real.sqrt C₀*(M*s)^κ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hRS hκ.le) (Real.sqrt_nonneg _)
      _ = Real.sqrt C₀*M^κ*s^κ := by rw [Real.mul_rpow hM.le hs0.le]; ring
      _ ≤ _ := by
        have hFM : Real.sqrt C₀*M^κ≤ F := by
          unfold F renLiPairFrostCost M
          linarith only [Real.rpow_nonneg (show 0≤4*C₀ by positivity) κ]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hFM.trans (by simpa using mul_le_mul_of_nonneg_left hhz (show 0≤ F from hF0.le))
  · have H' : U<4*s := lt_of_not_ge (fun hn=>hRU (max_le hn hLU))
    have hs' : η^(-e)/(4*C₀)≤s := by
      unfold U at H'
      apply (div_le_iff₀ (by positivity : 0<4*C₀)).mpr
      have H'' := mul_lt_mul_of_pos_left H' hC
      rw [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at H''
      linarith
    have HF : (4*C₀)^κ≤ F := by
      unfold F renLiPairFrostCost
      linarith only [mul_nonneg (Real.sqrt_nonneg C₀) (Real.rpow_nonneg hM.le κ)]
    have Hηζ : η^ζ≤ h^(-ζ) := by
      rw [Real.rpow_neg hh.le,←Real.inv_rpow hh.le]
      exact Real.rpow_le_rpow hη0.le hηh hζ.le
    have Hp : (η^(-e)/(4*C₀))^κ≤s^κ :=
      Real.rpow_le_rpow (by positivity) hs' hκ.le
    apply (renFiniteBallMass_le_one w _ hw ht s c).trans
    calc
      1 ≤ η^(ζ-e*κ) := Real.one_le_rpow hη1 (by linarith)
      _ = (4*C₀)^κ*η^ζ*(η^(-e)/(4*C₀))^κ := by
        rw [Real.div_rpow (by positivity) (by positivity),←Real.rpow_mul hη0.le,sub_eq_add_neg,Real.rpow_add hη0]
        rw [show -e*κ=-(e*κ) by ring]
        field_simp [Real.rpow_pos_of_pos (show 0<4*C₀ by positivity) κ |>.ne']
        ring
      _ ≤ F*h^(-ζ)*s^κ := by
        exact mul_le_mul (mul_le_mul HF Hηζ (by positivity) hF0.le) Hp (by positivity) (by positivity)

end
end Falconer
