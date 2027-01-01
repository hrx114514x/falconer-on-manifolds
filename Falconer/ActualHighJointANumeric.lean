import Falconer.ActualHighJointSymbolContraction
import Falconer.ActualBModelScalePacket
import Falconer.ActualHighBLiftedMargins
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section

/-- Exact common high A+B inverse and amplitude-scale budgets in
literal dyadic scales. A polynomial W-power and the physical shell
radial integral are both paid by explicit R exponents. -/
theorem actual_high_joint_A_numeric
    (N s a p v L dim j : ℕ) (hN:0<N) (ha:a ≤ p) (hp:p ≤ v) (hv:v ≤ N)
    (h20:20*s ≤ v-a) (hY:p-a ≤ v-p+2*s) (hL:2*L ≤ v-a+2*s)
    {d₀ aperture Aw err Tloss phys : ℝ} (hd₀:0<d₀) (hap:0<aperture)
    (hAw:1 ≤ Aw) (herr:0 ≤ err) (hphys:0<phys)
    (hscale:phys⁻¹=(2:ℝ)^a)
    (hPay:8*Aw^2*(5+2*aperture⁻¹^2) ≤ d₀*((2:ℝ)^s)^2)
    (hdPay:d₀ ≤ 2*(2:ℝ)^N)
    (hOrder: 2*(dim+2:ℕ)+2+4*err+Tloss ≤ 32*((s:ℝ)/N)*(j+1:ℕ))
    (massProduct : ℝ) (hmass0:0 ≤ massProduct)
    (hmass:massProduct ≤ ((2:ℝ)^N)^(2*err)) :
    let R := (2:ℝ)^N
    let Z := (2:ℝ)^s
    let σ := (s:ℝ)/N
    let X := (2:ℝ)^(v-p)
    let Y := (2:ℝ)^(p-a)
    let Lscale := (2:ℝ)^L
    let W := Aw*(1+rejectionSymbolBudget Z Lscale+(rejectionCapRadius Z Y aperture)⁻¹+Y/Z^30)
    let qinv := 1/Z^16
    1 ≤ W ∧ 0 ≤ qinv ∧ qinv ≤ 1 ∧ qinv ≤ R^(-16*σ) ∧
      W^2/(((2:ℝ)^v/2)*phys*d₀) ≤ qinv ∧
      (dim+2:ℕ)+(2+4*err+Tloss)/2 ≤ (16*σ)*(j+1:ℕ) ∧
      W^(dim+2) ≤ R^((dim+2:ℕ):ℝ) ∧
      phys*(volume.restrict (Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v))).real univ*massProduct^2 ≤
        R^(2+4*err) := by
  dsimp only
  let R := (2:ℝ)^N
  let Z := (2:ℝ)^s
  let σ := (s:ℝ)/N
  let X := (2:ℝ)^(v-p)
  let Y := (2:ℝ)^(p-a)
  let Lscale := (2:ℝ)^L
  let W := Aw*(1+rejectionSymbolBudget Z Lscale+(rejectionCapRadius Z Y aperture)⁻¹+Y/Z^30)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hZ : 1 ≤ Z := one_le_pow₀ (by norm_num)
  have hZp : 0<Z := zero_lt_one.trans_le hZ
  have hZpow : R^σ=Z := actualDyadicSlack_eq N s hN
  have hX : 0<X := by dsimp [X]; positivity
  have hYp : 0<Y := by dsimp [Y]; positivity
  have hL0 : 0 ≤ Lscale := by dsimp [Lscale]; positivity
  have hXYeq : X*Y=(2:ℝ)^(v-a) := by dsimp [X,Y]; rw [←pow_add]; congr 1 <;> omega
  have hXY20 : Z^20 ≤ X*Y := by
    rw [hXYeq]; dsimp [Z]; rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hYX : Y ≤ X*Z^2 := by
    dsimp [X,Y,Z]; rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hLX : Lscale^2 ≤ X*Y*Z^2 := by
    rw [hXYeq]; dsimp [Lscale,Z]; rw [←pow_mul,←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hW : 1 ≤ W := by
    dsimp [W]; apply one_le_mul_of_one_le_of_one_le hAw
    unfold rejectionSymbolBudget
    have hcap : 0 ≤ (rejectionCapRadius Z Y aperture)⁻¹ :=
      inv_nonneg.mpr (rejectionCapRadius_pos hZp hYp hap).le
    have hsym : 0≤Z*max 1 (Lscale/Z^50) := mul_nonneg hZp.le (zero_le_one.trans (le_max_left _ _))
    have hdiv : 0≤Y/Z^30 := by positivity
    linarith only [hcap,hsym,hdiv]
  have hContract := inverse_joint_symbol_actual_high hZ hX hYp hXY20 hYX hL0 hLX hap
    (zero_le_one.trans hW) (zero_le_one.trans hAw) (le_rfl : W ≤ _) hd₀ hPay
  have hXYR : X*Y ≤ R := by rw [hXYeq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hphysXY : (2:ℝ)^v*phys=X*Y := by
    rw [hXYeq,←inv_inv phys,hscale,←Nat.sub_add_cancel (ha.trans hp),pow_add]
    field_simp
  have hqR : 1/Z^16=R^(-16*σ) := by
    rw [show (-16:ℝ)*σ=-(σ*(16:ℕ)) by norm_num <;> ring,Real.rpow_neg hRp.le,
      Real.rpow_mul_natCast hRp.le,hZpow,one_div]
  have hq1 : 1/Z^16 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hZ)
  have hW2 : W^2 ≤ R^2 := by
    have hh := (div_le_iff₀ (by positivity : 0<(X*Y/2)*d₀)).mp hContract
    calc
      _  ≤  (1/Z^16)*((X*Y/2)*d₀) := hh
      _  ≤  (1:ℝ)*((R/2)*(2*R)) := mul_le_mul hq1
        (mul_le_mul (div_le_div_of_nonneg_right hXYR (by norm_num)) hdPay hd₀.le (by positivity))
        (by positivity) (by positivity)
      _ = _ := by ring
  have hWR : W ≤ R := by nlinarith only [hW2,hW,hR,sq_nonneg (W-R)]
  have hV : 0<(2:ℝ)^v := by positivity
  have hRad : (volume.restrict (Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v))).real univ ≤ 2*(2:ℝ)^v := by
    rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith only [hV])]
    linarith only [hV]
  have hRadScale : phys*(volume.restrict (Icc ((2:ℝ)^v/2) (2*(2:ℝ)^v))).real univ ≤ R^2 := by
    calc
      _  ≤  phys*(2*(2:ℝ)^v) := mul_le_mul_of_nonneg_left hRad hphys.le
      _ = 2*(X*Y) := by rw [←hphysXY]; ring
      _  ≤  2*R := mul_le_mul_of_nonneg_left hXYR (by norm_num)
      _  ≤  R^2 := by
        have h2R : 2 ≤ R := by dsimp [R]; simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ N by omega)
        nlinarith only [mul_le_mul_of_nonneg_right h2R hRp.le]
  refine ⟨hW,by positivity,hq1,hqR.le,?_,?_,?_,?_⟩
  · rw [show (2:ℝ)^v/2*phys=X*Y/2 by rw [←hphysXY]; ring]
    exact hContract
  · push_cast at *
    linarith only [hOrder]
  · rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans hW) hWR _
  · calc
      _  ≤  R^2*(R^(2*err))^2 := mul_le_mul hRadScale (pow_le_pow_left₀ hmass0 hmass 2)
        (sq_nonneg _) (by positivity)
      _ = R^(2+4*err) := by rw [←Real.rpow_natCast R 2,←Real.rpow_mul_natCast hRp.le,←Real.rpow_add hRp]; congr 1; push_cast; ring
end
end Falconer
