import Falconer.RenScalarIntervalFromLi
import Falconer.RenScalarRobustOriginal

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000
/-- The exact finite Fourier argument needs only a uniform affine collision gain.
This version separates its analytic iteration from the source of that gain. -/
theorem renRealProductFourierDecay_of_uniformFlatten {α C₀ : ℝ}
    (hα : 0 < α) (hC₀ : 2 ≤ C₀)
    (hFlat : ∀ κ β : ℝ, 0 < κ → κ ≤ 1 → 0 < β → β < 1 → ∃ ζ > 0, renLiUniformFlatten.{0,0} κ β ζ) :
    renRealProductFourierDecay α C₀ := by
  let κ:=min (α/2) (1/2)
  let β:=κ/4
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκα : κ ≤ α/2 := min_le_left _ _
  have hκ1 : κ ≤ 1/2 := min_le_right _ _
  have hβ : 0 < β := by positivity
  have hβ1 : β < 1 := by dsimp [β]; linarith
  obtain ⟨ζ₀,hζ₀,Hflat⟩ := hFlat κ β hκ (by linarith) hβ hβ1
  let ζ:=min ζ₀ (κ/4)
  have hζ : 0 < ζ := lt_min hζ₀ (by positivity)
  have hζκ : ζ ≤ κ/4 := min_le_right _ _
  have Hflat' : renLiUniformFlatten.{0,0} κ β ζ := renLiUniformFlatten_mono (min_le_left ζ₀ (κ/4)) Hflat
  have hτ : 0 < κ-ζ-β := by dsimp [β]; linarith
  obtain ⟨k,hk⟩ := exists_nat_ge (1/ζ)
  have hk' : 1 ≤ ζ*(k:ℝ) := by
    have H := (div_le_iff₀ hζ).mp hk
    linarith
  let m:=2^(k+1)
  have hm : 0 < m := by positivity
  let D:=2*Real.pi*(2:ℝ)^m
  have hD : 1 ≤ D := by
    unfold D
    have H : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    nlinarith only [Real.pi_gt_three,H,mul_nonneg (show 0 ≤ Real.pi by positivity) (sub_nonneg.mpr H)]
  let F:=renLiPairFrostCost C₀ D κ
  have hF : 0 < F := renLiPairFrostCost_pos hC₀ hD
  let r:=renProductTreeMomentOrder k
  let γ:=(κ-ζ-β)/(4*(r:ℝ)+1)
  have hγ : 0 < γ := by positivity
  let e:=min (γ/2) (min (1/2) (ζ/(2*κ)))
  have he : 0 < e := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have heγ : e ≤ γ := (min_le_left _ _).trans (by linarith)
  have he1 : e ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have heκ : e*κ ≤ ζ := by
    have H : e ≤ ζ/(2*κ) := (min_le_right _ _).trans (min_le_right _ _)
    have H' := (le_div_iff₀ (show 0 < 2*κ by positivity)).mp H
    nlinarith
  obtain ⟨C,hC,HC⟩ := renScalarProductTree_fourier_band hκ hβ hζ hτ
    (a:=1/2) (F₀:=F) (by norm_num) (by norm_num) hF Hflat' k hk'
  obtain ⟨N₀,HN⟩ := Filter.eventually_atTop.mp HC
  let R₀:=max (C₀^4) ((2:ℝ)^N₀)
  have hR₀ : 1 ≤ R₀ := (one_le_pow₀ (by linarith : (1:ℝ) ≤ C₀)).trans (le_max_left _ _)
  let C₁:=C+R₀^e
  have hC₁ : 0 < C₁ := by unfold C₁; linarith only [hC,Real.rpow_nonneg (show 0 ≤ R₀ by linarith) e]
  refine ⟨m,hm,e,C₁,he,hC₁,?_⟩
  intro ι _ w x η hη hx hw ht hpair
  let z:=|η|
  have hz : 1 ≤ z := hη
  have hz0 : 0 < z := by linarith
  let X:=fun i=>x i/2
  have hX : ∀i,(1/2:ℝ) ≤ X i ∧ X i ≤ 1 := by
    intro i
    exact ⟨by dsimp [X]; linarith [(hx i).1],by dsimp [X]; linarith [(hx i).2]⟩
  have hphase : ‖renFiniteChar (renFiniteSumWeight w m) (renFiniteProductValue x m) (2*Real.pi*η)‖=
      ‖renFiniteChar (renFiniteSumWeight w m) (renFiniteProductValue X m) (D*z)‖ := by
    have hscale : renFiniteProductValue x m=(fun p=>(2:ℝ)^m*renFiniteProductValue X m p) := by
      funext p
      dsimp [X]
      rw [renFiniteProduct_half_value]
      field_simp
    rw [hscale,renFiniteChar_rescale]
    have hmul : 2*Real.pi*η*(2:ℝ)^m=D*η := by unfold D; ring
    rw [hmul]
    by_cases hη0 : 0 ≤ η
    · simp [z,abs_of_nonneg hη0]
    · have hn : η < 0 := lt_of_not_ge hη0
      rw [show z=-η by exact abs_of_neg hn,mul_neg]
      exact (renFiniteChar_norm_even _ _ _).symm
  rw [hphase]
  by_cases hzbig : R₀ ≤ z
  · have hDz : 1 ≤ D*z := by simpa using mul_le_mul hD hz (by norm_num : (0:ℝ) ≤ 1) (show 0 ≤ D by linarith)
    obtain ⟨n,hnl,hnu⟩ := renLiDyadic_band hDz
    let h:=renDyadicWeightFloor n
    let T:=h⁻¹
    have hh := renDyadicWeightFloor_pos n
    have hT : 0 < T := inv_pos.mpr hh
    have hzT : z ≤ T := by
      have H : z ≤ D*z := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hz0.le]
      exact H.trans (hnu.trans (by linarith))
    have hN : N₀ ≤ n := by
      have H : (2:ℝ)^N₀ ≤ T := (le_max_right (C₀^4) _).trans (hzbig.trans hzT)
      change (2:ℝ)^N₀ ≤ (renDyadicWeightFloor n)⁻¹ at H
      unfold renDyadicWeightFloor at H
      rw [inv_inv] at H
      by_contra! hn
      exact (not_le_of_gt (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hn)) H
    have hcap := renLiPairFrostman_from_manuscript w x hw ht hC₀ hD hκ hκα hζ he he1 heκ
      ((le_max_left _ _).trans hzbig) hh hnl hnu hpair
    have HF := HN n hN ι w X hw ht hX hcap (D*z) hnl hnu
    change ‖renFiniteChar (renProductTreeWeight w (k+1)) (renProductTreeValue X (k+1)) (D*z)‖ ≤ C*T^(-(κ-ζ-β)/(4*(r:ℝ)+1)) at HF
    rw [neg_div] at HF
    rw [renProductTreeChar_fin] at HF
    change ‖renFiniteChar (renFiniteSumWeight w m) (renFiniteProductValue X m) (D*z)‖ ≤ C*T^(-γ) at HF
    apply HF.trans
    have Hpow : T^(-γ) ≤ z^(-e) :=
      (Real.rpow_le_rpow_of_nonpos hz0 hzT (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hz (by linarith))
    exact mul_le_mul (by unfold C₁; linarith only [Real.rpow_nonneg (show 0 ≤ R₀ by linarith) e]) Hpow (by positivity) hC₁.le
  · have Hnorm := renFiniteChar_norm_le (renFiniteSumWeight w m) (renFiniteProductValue X m)
      (renFiniteSumWeight_nonneg w hw m) (renFiniteSumWeight_total w ht m) (D*z)
    have H' : z^e ≤ R₀^e := Real.rpow_le_rpow hz0.le (le_of_not_ge hzbig) he.le
    have Hsmall : 1 ≤ C₁*z^(-e) := by
      rw [Real.rpow_neg hz0.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hz0 _),one_mul]
      exact H'.trans (by unfold C₁; linarith)
    exact Hnorm.trans Hsmall

/-- The already checked homogeneous interval construction starts
from genuine finite Fourier decay alone. -/
theorem renRealIntervalGrowth_of_fourier {α p : ℝ}
    (hα : 0<α) (hp : 0<p)
    (hFourier : renRealProductFourierDecay α (2*(2:ℝ)^α)) :
    renRealIntervalGrowth α p := by
  have hC₀ : 2≤2*(2:ℝ)^α := by
    have H := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hα.le
    linarith
  obtain ⟨j,Hj⟩ := renRealGenerated_unit_rough hα hFourier
  obtain ⟨n,hn⟩ := exists_nat_ge (16*p+1)
  let q:=((n+1:ℕ):ℝ)/16
  have hq : 0<q-p := by dsimp [q]; push_cast; linarith
  let j' := j+2*n
  let s:=renScalarRectSize j'
  have hs : 0<s := renScalarRectSize_pos j'
  have H : ∀ᶠ R : ℝ in atTop,
      ∀ (B : Finset ℝ) (w : ℝ→ℝ),
      0∈B → 1∈B → (∀ y∈B,0≤y ∧ y≤1) → (∀ y∈B,0≤w y) →
      (∑ y∈B,w y)=1 →
      (∀ c ρ, R⁻¹≤ρ → ρ≤1 → renSliceScalarMass B w c ρ≤2*(2*ρ)^α) →
      ∀ t : ℝ, |t|≤1 →
        ∃ a∈renScalarGenerated (B : Set ℝ) j', |t-a|≤R^(-p) := by
    filter_upwards [Hj,eventually_ge_atTop (1:ℝ),
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).eventually_ge_atTop 4,
      (tendsto_rpow_atTop hq).eventually_ge_atTop ((5:ℝ)^(n+1))]
      with R HR hR hRfour hRcost
    intro B w hzero hone hB hw ht hf t htarg
    have hR0 : 0<R := by linarith
    let σ:=R^(-1/16:ℝ)
    have hσ : 0<σ := Real.rpow_pos_of_pos hR0 _
    have hσ4 : σ≤1/4 := by
      unfold σ
      rw [show (-1/16:ℝ)=-(1/16) by norm_num,Real.rpow_neg hR0.le,←one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hRfour
    have hOne : (1:ℝ)∈renScalarGenerated (B : Set ℝ) j :=
      renScalarGenerated_mono_stage _ (Nat.zero_le _) hone
    have Hbase : ∀ u : ℝ, |u|≤1 → ∃ a∈renScalarGenerated (B : Set ℝ) j, |u-a|≤1*σ := by
      intro u hu
      simpa only [one_mul] using HR B w hzero hone hB hw ht hf u hu
    obtain ⟨a,ha,he⟩ := renScalarGenerated_refine_interval (B : Set ℝ) j
      (L:=1) (by norm_num) hσ hσ4 hOne Hbase n t (by simpa using htarg)
    refine ⟨a,ha,he.trans ?_⟩
    simp only [one_pow,one_mul]
    have hσpow : σ^(n+1)=R^(-q) := by
      unfold σ q
      rw [←Real.rpow_mul_natCast hR0.le]
      congr 1
      ring
    rw [mul_pow,hσpow]
    calc
      _ ≤ R^(q-p)*R^(-q) := mul_le_mul_of_nonneg_right hRcost (by positivity)
      _ = _ := by rw [←Real.rpow_add hR0]; congr 1; ring
  obtain ⟨R₀,HR₀⟩ := Filter.eventually_atTop.mp H
  let S:=max 1 R₀
  let σ₀:=S⁻¹
  have hS : 0<S := (zero_lt_one : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hσ₀ : 0<σ₀ := inv_pos.mpr hS
  refine ⟨s,hs,σ₀,hσ₀,?_⟩
  intro B w σ hσ hσσ₀ hσ1 hzero hone hB hw ht hf t ht0 ht1
  let R:=σ⁻¹
  have hR : 0<R := inv_pos.mpr hσ
  have hR₀ : R₀≤R := by
    have H' := inv_anti₀ hσ hσσ₀
    change σ₀⁻¹≤R at H'
    rw [show σ₀⁻¹=S by exact inv_inv _] at H'
    exact (le_max_right _ _).trans H'
  have hfin : ∀ c ρ,R⁻¹≤ρ → ρ≤1 → renSliceScalarMass B w c ρ≤2*(2*ρ)^α := by
    intro c ρ hρ hρ1
    rw [show R⁻¹=σ by exact inv_inv _] at hρ
    exact hf c ρ hρ hρ1
  obtain ⟨a,ha,herr⟩ := HR₀ R hR₀ B w hzero hone hB hw ht hfin t (by rwa [abs_of_nonneg ht0])
  obtain ⟨f,g,hfg,hEq⟩ := renScalarGenerated_homogeneous B hzero hone j' a ha
  refine ⟨f,g,hfg,?_⟩
  rw [←hEq]
  apply herr.trans_eq
  unfold R
  rw [Real.inv_rpow hσ.le,Real.rpow_neg hσ.le,inv_inv]


/-- Independent rank-one real projection theorem implies the exact
weighted scalar interval generation input needed by the manuscript.
This route bypasses real Li sum-product and BG ring generation. -/
theorem renRealIntervalGrowth_of_robustProjection {α p : ℝ}
    (hα : 0 < α) (hp : 0 < p)
    (hHe : ∀ κ a : ℝ, 0 < κ → κ ≤ 1 → 0 < a → a < 2 → renHePlanarRobust.{0} a κ) :
    renRealIntervalGrowth α p := by
  apply renRealIntervalGrowth_of_fourier hα hp
  apply renRealProductFourierDecay_of_uniformFlatten hα
  · have H := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hα.le
    linarith
  · intro κ β hκ hκ1 hβ hβ1
    apply renLiUniformFlatten_of_robustProjection hκ hκ1 hβ hβ1
    intro a ha
    exact hHe κ a hκ hκ1 (by linarith [ha.1]) (by linarith [ha.2])

end
end Falconer
