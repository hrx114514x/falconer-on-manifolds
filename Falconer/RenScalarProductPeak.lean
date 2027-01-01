import Falconer.RenScalarMixedEnergy
import Falconer.RenScalarMixedFrostman
import Falconer.RenScalarPeakMoment

namespace Falconer
noncomputable section
open Set Finset MeasureTheory
open scoped BigOperators ComplexConjugate
open Classical
set_option maxHeartbeats 500000
variable {ι : Type*} [Fintype ι]

theorem renRealPhase_chord_upper (t : ℝ) : ‖renRealPhase t-1‖≤2*|t| := by
  by_cases ht : |t|≤1
  · have H : ‖(t:ℂ)*Complex.I‖≤1 := by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using ht
    simpa [renRealPhase,norm_mul,Complex.norm_real,Real.norm_eq_abs] using Complex.norm_exp_sub_one_le H
  · have H := norm_sub_le (renRealPhase t) (1:ℂ)
    rw [renRealPhase_norm,norm_one] at H
    linarith

theorem renRealPhase_chord_difference (s t : ℝ) :
    ‖renRealPhase s-renRealPhase t‖≤2*|s-t| := by
  have e : renRealPhase s-renRealPhase t=(renRealPhase (s-t)-1)*renRealPhase t := by
    rw [sub_mul,one_mul,←renRealPhase_add,sub_add_cancel]
  rw [e,norm_mul,renRealPhase_norm,mul_one]
  exact renRealPhase_chord_upper _

theorem renFiniteChar_norm_lip (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (hx : ∀i,|x i|≤1) (s t : ℝ) :
    |‖renFiniteChar w x s‖-‖renFiniteChar w x t‖|≤2*|s-t| := by
  apply (abs_norm_sub_norm_le _ _).trans
  unfold renFiniteChar
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑i,‖(w i:ℂ)*renRealPhase (s*x i)-(w i:ℂ)*renRealPhase (t*x i)‖ := norm_sum_le _ _
    _ ≤ ∑i,w i*(2*|s-t|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i)]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      apply (renRealPhase_chord_difference _ _).trans
      rw [←sub_mul,abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_left (hx i) (abs_nonneg (s-t))]
    _ = _ := by rw [←Finset.sum_mul,ht,one_mul]

theorem renFiniteChar_norm_even (w x : ι→ℝ) (s : ℝ) :
    ‖renFiniteChar w x (-s)‖=‖renFiniteChar w x s‖ := by
  have e : renFiniteChar w x (-s)=starRingEnd ℂ (renFiniteChar w x s) := by
    unfold renFiniteChar
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,Complex.conj_ofReal,renRealPhase_conj,neg_mul]
  rw [e,Complex.norm_conj]

theorem renScalarMoment_symmetric (w x : ι→ℝ) (r : ℕ) {T : ℝ} (hT : 0≤T) :
    (∫ t in Icc (-T) T, ‖renFiniteChar w x t‖^(4*r))=2*renScalarMoment w x r T := by
  let f := fun t:ℝ=>‖renFiniteChar w x t‖^(4*r)
  have hf : Continuous f := (renFiniteChar_continuous w x).norm.pow _
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -T≤T)]
  change (∫ t in -T..T,f t)=_
  have H := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (-T) 0) (hf.intervalIntegrable (μ:=volume) 0 T)
  have He : (∫ t in -T..0,f t)=∫ t in (0:ℝ)..T,f t := by
    have H' := intervalIntegral.integral_comp_neg (f:=f) (a:=0) (b:=T)
    rw [neg_zero] at H'
    rw [←H']
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [f]
    rw [renFiniteChar_norm_even]
  unfold renScalarMoment
  rw [←H,He]
  ring

/-- Weighted peak transfer with true Frostman coefficient samples.
The evaluated product Fourier law is the next exact doubled law.
The bandwidth is dyadic only in the later application. -/
theorem renScalarMoment_product_peak (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (hx : ∀i,|x i|≤1) (r : ℕ) {T ξ F κ ζ : ℝ}
    (hT : 2≤T) (hξl : T/4≤ξ) (hξu : ξ≤T/2)
    (hF : 0≤F) (hκ : 0<κ)
    (hfrost : ∀s≥T⁻¹,∀c,renFiniteBallMass w x s c≤F*T^ζ*s^κ) :
    ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖^(4*r+1) ≤
      (4*(2:ℝ)^(4*r)*F*4^κ)*T^(ζ-κ)*renScalarMoment w x r T := by
  have hT0 : 0<T := by linarith
  have hξ : 0<ξ := by linarith
  let g:=fun s:ℝ=>‖renFiniteChar w x s‖
  let y:=fun i=>ξ*x i
  let A:=F*T^ζ*(4*T⁻¹)^κ
  have hA : 0≤A := by positivity
  have hball (s:ℝ) : (∑ i, if |s-y i|≤1 then w i else 0)≤A := by
    have H1 : T⁻¹≤ξ⁻¹ := inv_anti₀ hξ (by linarith)
    have H2 : ξ⁻¹≤4*T⁻¹ := by
      have H' := inv_anti₀ (show 0<T/4 by positivity) hξl
      exact H'.trans_eq (by field_simp)
    have H := hfrost (ξ⁻¹) H1 (s/ξ)
    have e : (∑ i, if |s-y i|≤1 then w i else 0)=renFiniteBallMass w x ξ⁻¹ (s/ξ) := by
      unfold renFiniteBallMass
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      dsimp [y]
      rw [show s-ξ*x i = -ξ*(x i-s/ξ) by field_simp; ring,abs_mul,abs_of_neg (neg_neg_of_pos hξ),neg_neg]
      rw [←one_div,le_div_iff₀ hξ,mul_comm ξ]
    rw [e]
    exact H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_nonneg.mpr hξ.le) H2 hκ.le) (by positivity))
  have Hy (i : ι) : |y i|≤T/2 := by
    unfold y
    rw [abs_mul,abs_of_pos hξ]
    exact (mul_le_mul_of_nonneg_left (hx i) hξ.le).trans (by simpa using hξu)
  have Hpeak := renScalar_weighted_peak_transfer g (renFiniteChar_continuous w x).norm
    (fun s=>⟨norm_nonneg _,renFiniteChar_norm_le w x hw ht s⟩)
    (L:=2) (B:=T/2) (C:=A) (by norm_num) (by positivity) hA
    (renFiniteChar_norm_lip w x hw ht hx) (4*r) w y hw Hy hball
  have Hinteg :
      (∫ t in Icc (-(T/2)-1) (T/2+1),g t^(4*r))≤ 2*renScalarMoment w x r T := by
    have Hsub : Icc (-(T/2)-1) (T/2+1)⊆Icc (-T) T :=
      Icc_subset_Icc (by linarith) (by linarith)
    have Hmono := setIntegral_mono_set
      (((renFiniteChar_continuous w x).norm.pow (4*r)).continuousOn.integrableOn_compact (μ:=volume) (isCompact_Icc (a:=-T) (b:=T)))
      (ae_of_all _ fun t=>pow_nonneg (norm_nonneg _) (4*r)) (ae_of_all _ Hsub)
    exact Hmono.trans_eq (renScalarMoment_symmetric w x r hT0.le)
  have HJ := renFiniteChar_weightedJensen w (fun i=>renFiniteChar w x (ξ*x i)) hw ht (4*r+1)
  rw [←renFiniteChar_pairProd] at HJ
  apply HJ.trans
  apply Hpeak.trans
  apply (mul_le_mul_of_nonneg_left Hinteg (by positivity)).trans_eq
  unfold A
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.inv_rpow hT0.le,←Real.rpow_neg hT0.le,
    sub_eq_add_neg,Real.rpow_add hT0]
  ring

end
end Falconer
