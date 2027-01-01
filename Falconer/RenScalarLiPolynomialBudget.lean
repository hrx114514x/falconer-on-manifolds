import Falconer.RenScalarLiBudgetScale

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

def renLiRhoCost : ℝ := 16*(32*22*21)^2
def renLiLCost : ℝ := 8*renLiRhoCost^4*22^2*7^3
def renLiUCost : ℝ := 4096*(32*22*21)^8*60*22
def renLiWCost : ℝ := renSliceRuzsaCost 1^8*22^3*renSliceDilationCost 1 1^4*
  (renLiUCost*renLiLCost)^9
def renLiKCost : ℝ := 2+renSliceRuzsaCost 1*renLiWCost^2+
  renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*renLiWCost^4

/-- All numerical constants of the finite Li configuration are
polynomial in one roughness scale, with explicit degree. This
separates proved combinatorial costs from the independent growth
exponent ε. -/
theorem renLiPolynomialBudget (H J : ℕ) {η b R : ℝ}
    (hη : 0<η) (hb : 0<b) (hb1 : b≤1) (hR : 1≤R)
    (hηR : η⁻¹≤R) (hbR : b⁻¹≤R) (hJR : (J+1:ℝ)≤R) (hHR : (H:ℝ)≤R) :
    let lam := renLiCollisionLambda η J
    let D := renLiCollisionD b
    let ρ := renLiCollisionRho η b J
    let L := renLiCollisionL η b 1 J
    let U := renLiCollisionU η b 1 J
    let W := renLiCollisionW H η b 1 J
    let K := renLiKCost*R^4152
    1/(308*renLiRhoCost*R^18)≤ρ*lam/(2*D) ∧
    1/(220*renLiRhoCost^4*R^53)≤ρ^4/2*(η/(110*(J+1:ℝ)^4)) ∧
    2≤K ∧
    renSliceRuzsaCost 1*W^2≤K*L^2 ∧
    renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*W^4≤K*L^4 := by
  dsimp only
  let lam := renLiCollisionLambda η J
  let D := renLiCollisionD b
  let Dg : ℝ := ((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)
  let ρ := renLiCollisionRho η b J
  let L := renLiCollisionL η b 1 J
  let U := renLiCollisionU η b 1 J
  let W := renLiCollisionW H η b 1 J
  let K := renLiKCost*R^4152
  have hR0 : 0<R := by linarith
  have hlam : 0<lam := renLiCollisionLambda_pos hη J
  have hD : 0<D := renLiCollisionD_pos hb
  have hρ : 0<ρ := renLiCollisionRho_pos hη hb J
  have hL : 0<L := renLiCollisionL_pos hη hb zero_lt_one J
  have hDg : 0<Dg := by
    dsimp [Dg]
    have H' := Int.ceil_nonneg (show 0≤2*(2/b+2) by positivity)
    exact_mod_cast (show 0<(2*⌈2*(2/b+2)⌉+3).toNat by omega)
  have hlamR : lam⁻¹≤22*R^5 := by
    unfold lam renLiCollisionLambda
    rw [inv_div]
    rw [div_eq_mul_inv]
    have HJ := pow_le_pow_left₀ (show 0≤(J+1:ℝ) by positivity) hJR 4
    exact (mul_le_mul (mul_le_mul_of_nonneg_left HJ (by norm_num)) hηR
      (inv_nonneg.mpr hη.le) (by positivity)).trans_eq (by ring)
  have hDR : D≤7*R := by
    unfold D renLiCollisionD
    have H' := Int.ceil_nonneg (inv_nonneg.mpr hb.le)
    have e : (((2*⌈b⁻¹⌉+3).toNat:ℤ):ℝ)=2*(⌈b⁻¹⌉:ℤ)+3 := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [←Int.cast_natCast,e]
    linarith [Int.ceil_lt_add_one (b⁻¹)]
  have hDgR : Dg≤21*R := by
    unfold Dg
    have H' := Int.ceil_nonneg (show 0≤2*(2/b+2) by positivity)
    have e : (((2*⌈2*(2/b+2)⌉+3).toNat:ℤ):ℝ)=2*(⌈2*(2/b+2)⌉:ℤ)+3 := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    rw [←Int.cast_natCast,e]
    have Hc := Int.ceil_lt_add_one (2*(2/b+2))
    have he : 2*(2/b+2)+1=4*b⁻¹+5 := by ring
    rw [he] at Hc
    linarith
  have hρR : ρ⁻¹≤renLiRhoCost*R^12 := by
    unfold ρ renLiCollisionRho
    change (1/(16*(2*(16/lam)*Dg)^2))⁻¹≤_
    rw [inv_div,div_one,div_eq_mul_inv]
    have H' : 2*(16*lam⁻¹)*Dg≤32*22*21*R^6 := by
      calc
        _ ≤ 2*(16*(22*R^5))*(21*R) := by gcongr
        _ = _ := by ring
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H' 2) (by norm_num : (0:ℝ)≤16)).trans_eq
    unfold renLiRhoCost
    ring
  have hLR : L⁻¹≤renLiLCost*R^61 := by
    have e : L⁻¹=8*ρ⁻¹^4*lam⁻¹^2*D^3 := by
      unfold L renLiCollisionL
      change ((ρ^2)^2/2*lam^2/(4*D^3*1))⁻¹=_
      field_simp [hρ.ne',hlam.ne',hD.ne']
      ring
    rw [e]
    calc
      _ ≤ 8*(renLiRhoCost*R^12)^4*(22*R^5)^2*(7*R)^3 := by gcongr
      _ = _ := by unfold renLiLCost; ring
  have hUR : U≤renLiUCost*R^54 := by
    unfold U renLiCollisionU
    change 4096*(2*(16/lam)*Dg)^8*Real.sqrt ((50/(lam*1))*(10*D/(lam*1)))≤_
    simp only [mul_one]
    have H' : 2*(16/lam)*Dg≤32*22*21*R^6 := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ 2*(16*(22*R^5))*(21*R) := by gcongr
        _ = _ := by ring
    have Hs : Real.sqrt ((50/lam)*(10*D/lam))≤60*22*R^6 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · rw [div_eq_mul_inv,div_eq_mul_inv]
        calc
          _ ≤ (50*(22*R^5))*(10*(7*R)*(22*R^5)) := by gcongr
          _ ≤ _ := by
            have Hpow : R^11≤R^12 := pow_le_pow_right₀ hR (by norm_num)
            nlinarith only [Hpow]
    calc
      _ ≤ 4096*(32*22*21*R^6)^8*(60*22*R^6) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H' 8) (by norm_num)) Hs (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by unfold renLiUCost; ring
  have hDilation : renSliceDilationCost 1 H≤22*R := by
    unfold renSliceDilationCost
    norm_num
    push_cast
    linarith
  have hRuz0 : 0≤renSliceRuzsaCost 1 := renSliceCost_nonneg _
  have hDil0 : 0≤renSliceDilationCost 1 H := renSliceDilationCost_nonneg _ _
  have hDil1 : 0≤renSliceDilationCost 1 1 := renSliceDilationCost_nonneg _ _
  have hDil2 : 0≤renSliceDilationCost 1 2 := renSliceDilationCost_nonneg _ _
  have hU0 : 0≤U := by unfold U renLiCollisionU; positivity
  have hUC : 0≤renLiUCost := by unfold renLiUCost; positivity
  have hLC : 0≤renLiLCost := by unfold renLiLCost renLiRhoCost; positivity
  have hWC : 0≤renLiWCost := by unfold renLiWCost; positivity
  have hW0 : 0≤W := by
    unfold W renLiCollisionW
    change 0≤renSliceRuzsaCost 1^8*renSliceDilationCost 1 H^3*renSliceDilationCost 1 1^4*U^9/L^8
    positivity
  have hWL : W/L≤renLiWCost*R^1038 := by
    have e : W/L=renSliceRuzsaCost 1^8*renSliceDilationCost 1 H^3*
        renSliceDilationCost 1 1^4*(U*L⁻¹)^9 := by
      unfold W renLiCollisionW
      change renSliceRuzsaCost 1^8*renSliceDilationCost 1 H^3*
        renSliceDilationCost 1 1^4*U^9/L^8/L=_
      rw [div_div,←pow_succ,div_eq_mul_inv,mul_pow,inv_pow]
      ring
    rw [e]
    have hUL : U*L⁻¹≤renLiUCost*renLiLCost*R^115 := by
      calc
        _ ≤ renLiUCost*R^54*(renLiLCost*R^61) := mul_le_mul hUR hLR (inv_nonneg.mpr hL.le) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ renSliceRuzsaCost 1^8*(22*R)^3*renSliceDilationCost 1 1^4*
          (renLiUCost*renLiLCost*R^115)^9 := by gcongr
      _ = _ := by unfold renLiWCost; ring
  have hK : 2≤K := by
    unfold K renLiKCost
    have Hpow : 1≤R^4152 := one_le_pow₀ hR
    have HK : (2:ℝ)≤2+renSliceRuzsaCost 1*renLiWCost^2+
      renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*renLiWCost^4 := by
      linarith only [mul_nonneg hRuz0 (sq_nonneg renLiWCost),
        mul_nonneg (mul_nonneg (pow_nonneg hRuz0 3) hDil2) (pow_nonneg hWC 4)]
    have HK0 : 0≤2+renSliceRuzsaCost 1*renLiWCost^2+renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*renLiWCost^4 := by linarith only [HK]
    have Ht := mul_le_mul_of_nonneg_left Hpow HK0
    rw [mul_one] at Ht
    exact HK.trans Ht
  refine ⟨?_,?_,hK,?_,?_⟩
  · have H' : (ρ*lam/(2*D))⁻¹≤308*renLiRhoCost*R^18 := by
      rw [inv_div,div_eq_mul_inv,mul_inv_rev]
      calc
        _ ≤ 2*(7*R)*((22*R^5)*(renLiRhoCost*R^12)) := by gcongr
        _ = _ := by ring
    simpa only [one_div] using (inv_anti₀ (by positivity : 0<(ρ*lam/(2*D))⁻¹) H').trans_eq (inv_inv _)
  · have H' : (ρ^4/2*(η/(110*(J+1:ℝ)^4)))⁻¹≤220*renLiRhoCost^4*R^53 := by
      rw [mul_inv_rev,inv_div,inv_div]
      simp_rw [div_eq_mul_inv]
      rw [←inv_pow]
      have HJ := pow_le_pow_left₀ (show 0≤(J+1:ℝ) by positivity) hJR 4
      calc
        _ ≤ (110*R^4*R)*(2*(renLiRhoCost*R^12)^4) := by
          gcongr
        _ = _ := by ring
    simpa only [one_div] using (inv_anti₀ (by positivity : 0<(ρ^4/2*(η/(110*(J+1:ℝ)^4)))⁻¹) H').trans_eq (inv_inv _)
  · have H' := pow_le_pow_left₀ (by positivity : 0≤W/L) hWL 2
    have Hpow : R^2076≤R^4152 := pow_le_pow_right₀ hR (by norm_num)
    have H'' : renSliceRuzsaCost 1*(W/L)^2≤K := by
      calc
        _ ≤ renSliceRuzsaCost 1*(renLiWCost*R^1038)^2 := mul_le_mul_of_nonneg_left H' (by positivity)
        _ = renSliceRuzsaCost 1*renLiWCost^2*R^2076 := by ring
        _ ≤ _ := by
          unfold K renLiKCost
          exact mul_le_mul (by linarith only [mul_nonneg (mul_nonneg (pow_nonneg hRuz0 3) hDil2) (pow_nonneg hWC 4)]) Hpow (by positivity) (by positivity)
    rw [div_pow] at H''
    exact (div_le_iff₀ (by positivity : 0<L^2)).mp (by simpa [mul_div_assoc] using H'')
  · have H' := pow_le_pow_left₀ (by positivity : 0≤W/L) hWL 4
    have H'' : renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*(W/L)^4≤K := by
      calc
        _ ≤ renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*(renLiWCost*R^1038)^4 :=
          mul_le_mul_of_nonneg_left H' (by positivity)
        _ = renSliceRuzsaCost 1^3*renSliceDilationCost 1 2*renLiWCost^4*R^4152 := by ring
        _ ≤ _ := by
          unfold K renLiKCost
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_nonneg hRuz0 (sq_nonneg renLiWCost)]
    rw [div_pow] at H''
    exact (div_le_iff₀ (by positivity : 0<L^4)).mp (by simpa [mul_div_assoc] using H'')

end
end Falconer
