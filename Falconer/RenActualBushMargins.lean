import Falconer.RenActualBushScaleData

/-! The real stage margins from the exact finite derivation hold
simultaneously for all sufficiently fine meshes, after choosing the
single epsilon from the verified Gram exponent closure. -/
open Filter Set MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace BigOperators
namespace Falconer
noncomputable section
open Classical

variable {d m : ℕ}

theorem renBushGraph_eventual_margins {C ε κ cT CP A : ℝ}
    (hd : 0 < d) (hm : 2 ≤ m) (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε < 1/4)
    (hκ : 0 < κ) (hcT : 0 < cT) (hCP : 0 < CP) (hA : 1 ≤ A)
    (hGramExp : (2*(m:ℝ)+1)*renFurstPlateChoice (2*(d:ℝ))*ε/κ < 1) :
    renFurstPlateChoice (2*(d:ℝ))*ε/κ ≤ 1 ∧
    (∀ᶠ R : ℝ in atTop,
      4*(C*R⁻¹) ≤ R^(-2*ε) ∧
      3*(4*C+3)^d*(1+R^(-2*ε)/R⁻¹) ≤ R^(1-ε)/8 ∧
      2*(renPlateAbsoluteConstant d ⌈2*(d:ℝ)*C⌉₊ A*CP*(1+ε⁻¹))  ≤
        (1/(32*renBushPairConst d C))*cT/CP*R^ε ∧
      (m.factorial:ℝ)*(m:ℝ)*
        (2*(8*(d:ℝ)*C*R⁻¹/(R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ))))  ≤
        (R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)/2)^(2*m)/2) := by
  let q : ℝ := 2*(d:ℝ)
  let a := renFurstPlateChoice q*ε/κ
  have ha0 : 0 ≤ a := by dsimp [a,q,renFurstPlateChoice]; positivity
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hGram' : (2*(m:ℝ)+1)*a < 1 := by
    dsimp [a,q]
    convert hGramExp using 1  <;> ring
  have ha1 : a ≤ 1 := by nlinarith
  refine ⟨ha1,?_⟩
  let Cabs := renPlateAbsoluteConstant d ⌈2*(d:ℝ)*C⌉₊ A*CP*(1+ε⁻¹)
  let c := (1/(32*renBushPairConst d C))*cT/CP
  let Cg := (m.factorial:ℝ)*(m:ℝ)*(16*(d:ℝ)*C)
  let bg := (1/2:ℝ)^(2*m)/2
  have hc : 0 < c := by dsimp [c]; have h := renBushPairConst_pos d hd C hC; positivity
  have hCg : 0 ≤ Cg := by dsimp [Cg]; positivity
  have hbg : 0 < bg := by dsimp [bg]; positivity
  have h1 : 0 < 1-2*ε := by linarith
  have hGramEv := renFurst_gram_slack (m:=(m:ℝ)) (q:=q) (κ:=κ) (ε:=ε) (C:=Cg) (b:=bg)
    hκ hGramExp hCg hbg
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop h1).eventually_gt_atTop (4*C),
    (tendsto_rpow_atTop hε).eventually_gt_atTop (48*(4*C+3)^d),
    (tendsto_rpow_atTop hε).eventually_gt_atTop (2*Cabs/c),
    hGramEv] with R hR hFar hNear hPlate hGram
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hRinv : R⁻¹=R^(-1:ℝ) := (Real.rpow_neg_one R).symm
  have hhFar : 4*(C*R⁻¹) ≤ R^(-2*ε) := by
    have hh := mul_le_mul_of_nonneg_right hFar.le (inv_nonneg.mpr hR0.le)
    rw [hRinv,← Real.rpow_add hR0,show (1-2*ε)+(-1)=-2*ε by ring] at hh
    rw [hRinv,← mul_assoc]
    exact hh
  have heNear : R^(-2*ε)/R⁻¹ = R^(1-2*ε) := by
    rw [hRinv,← Real.rpow_sub hR0]
    congr 1
    ring
  have hnear0 : 1 ≤ R^(1-2*ε) := Real.one_le_rpow hR h1.le
  have hhNear : 3*(4*C+3)^d*(1+R^(-2*ε)/R⁻¹) ≤ R^(1-ε)/8 := by
    rw [heNear]
    have hh := mul_le_mul_of_nonneg_right hNear.le
      (Real.rpow_nonneg hR0.le (1-2*ε))
    rw [← Real.rpow_add hR0,show ε+(1-2*ε)=1-ε by ring] at hh
    have h : 0 ≤ (4*C+3)^d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hnear0 h]
  have hhPlate : 2*Cabs ≤ c*R^ε := by
    exact ((div_lt_iff₀ hc).mp hPlate).le.trans_eq (mul_comm _ _)
  have hρ : 0 < R^(-a) := by positivity
  have hρpow : (R^(-a)/2)^(2*m)/2 = bg*R^(-2*(m:ℝ)*a) := by
    rw [div_pow,← Real.rpow_natCast (R^(-a)) (2*m),← Real.rpow_mul hR0.le]
    dsimp [bg]
    rw [div_pow]
    have he : -a*(↑(2*m):ℝ)=-2*(m:ℝ)*a := by push_cast; ring
    rw [he]
    ring
  have hratio : R⁻¹/R^(-a)=R^(-1+a) := by
    rw [hRinv,← Real.rpow_sub hR0]
    congr 1
    ring
  have hGram2 : Cg*R^(-1+a) ≤ bg*R^(-2*(m:ℝ)*a) := by
    convert hGram using 1  <;> dsimp [a]  <;> congr 1  <;> ring
  refine ⟨hhFar,hhNear,hhPlate,?_⟩
  rw [show -renFurstPlateChoice (2*(d:ℝ))*ε/κ = -a by dsimp [a,q]; ring]
  rw [hρpow,show (m.factorial:ℝ)*(m:ℝ)*(2*(8*(d:ℝ)*C*R⁻¹/R^(-a))) =
      Cg*(R⁻¹/R^(-a)) by dsimp [Cg]; ring,hratio]
  exact hGram2

end
end Falconer
