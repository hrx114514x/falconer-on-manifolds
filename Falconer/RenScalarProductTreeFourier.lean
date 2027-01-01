import Falconer.RenScalarMomentTree
import Falconer.RenScalarProductPeak

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000
universe u v

theorem renLiUniformFlatten_mono {κ β ζ ζ' : ℝ}
    (hζ : ζ'≤ζ) (H : renLiUniformFlatten.{u,v} κ β ζ) :
    renLiUniformFlatten.{u,v} κ β ζ' := by
  intro B Bx F₀ hB hBx hF₀
  filter_upwards [H hB hBx hF₀] with n H
  intro ι ω _ _ w x u y hw ht hu hut hy hx
  let h:=renDyadicWeightFloor n
  change (∀r≥h,∀c,renFiniteBallMass w x r c≤F₀*h^(-ζ')*r^κ) →
    (∀r≥h,∀c,renFiniteBallMass u y r c≤F₀*h^(-ζ')*r^κ) →
    h^(1-β)≤renCollisionMass w x h 0 → _
  intro hFx hFy hE
  have hh := renDyadicWeightFloor_pos n
  have hh1 := renLiDyadic_floor_le_one n
  have hpow : h^(-ζ')≤h^(-ζ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  have hbound (r : ℝ) (hr : h≤r) : F₀*h^(-ζ')*r^κ≤F₀*h^(-ζ)*r^κ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hF₀.le) (Real.rpow_nonneg (hh.le.trans hr) _)
  apply (H ι ω w x u y hw ht hu hut hy hx
    (fun r hr c=>(hFx r hr c).trans (hbound r hr))
    (fun r hr c=>(hFy r hr c).trans (hbound r hr)) hE).trans_le
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hh hh1 hζ)
    (le_trans (Real.rpow_nonneg hh.le _) hE)

/-- For any finite fixed depth k≥1/ζ, the actual next product tree
has power Fourier decay on the whole corresponding dyadic band.
All constants are independent of the finite original atom labels. -/
theorem renScalarProductTree_fourier_band {κ β ζ a F₀ : ℝ}
    (hκ : 0<κ) (hβ : 0<β) (hζ : 0<ζ) (hτ : 0<κ-ζ-β)
    (ha : 0<a) (ha1 : a≤1) (hF₀ : 0<F₀)
    (hflat : renLiUniformFlatten.{u,u} κ β ζ) (k : ℕ) (hk : 1≤ζ*(k:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (ι : Type u) [Fintype ι] (w x : ι→ℝ),
      (∀i,0≤w i) → (∑i,w i=1) → (∀i,a≤x i ∧ x i≤1) →
      (let h:=renDyadicWeightFloor n
       let T:=h⁻¹
       (∀s≥h,∀c,renFiniteBallMass w x s c≤F₀*h^(-ζ)*s^κ) →
       ∀ ξ : ℝ, T/4≤ξ → ξ≤T/2 →
       ‖renFiniteChar (renProductTreeWeight w (k+1)) (renProductTreeValue x (k+1)) ξ‖≤
         C*T^(-(κ-ζ-β)/(4*(renProductTreeMomentOrder k:ℝ)+1))) := by
  obtain ⟨D,hD,HD⟩ := renScalarMoment_tree_iteration hζ ha ha1 hF₀ hflat k
  let A:=renProductTreeFloor a k
  let F:=renProductTreeFrostCost a κ F₀ k
  let r:=renProductTreeMomentOrder k
  let N:=4*r+1
  let K:=4*(2:ℝ)^(4*r)*F*4^κ*(2*D)
  have hK : 0<K := by
    have hF := renProductTreeFrostCost_pos (κ:=κ) ha hF₀ k
    positivity
  have hN : (0:ℝ)<N := by dsimp [N]; positivity
  let C:=K^((N:ℝ)⁻¹)
  refine ⟨C,Real.rpow_pos_of_pos hK _,?_⟩
  filter_upwards [HD,eventually_ge_atTop (1:ℕ)] with n Hn hn
  intro ι _ w x hw ht hx
  let h:=renDyadicWeightFloor n
  let T:=h⁻¹
  change (∀s≥h,∀c,renFiniteBallMass w x s c≤F₀*h^(-ζ)*s^κ) → _
  intro hf ξ hl hu
  have hh := renDyadicWeightFloor_pos n
  have hh1 := renLiDyadic_floor_le_one n
  have hT : 0<T := inv_pos.mpr hh
  have hT2 : 2≤T := by
    unfold T h renDyadicWeightFloor
    rw [inv_inv]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn).trans_eq' (by norm_num)
  let W:=renProductTreeWeight w k
  let X:=renProductTreeValue x k
  have H := renProductTree_law w x hw ht hh ha ha1 hF₀ hx hf k
  obtain ⟨hW,hWt,hX,hF⟩ := H
  have hXa : ∀i,|X i|≤1 := fun i=>by
    rw [abs_of_nonneg ((renProductTreeFloor_pos ha k).le.trans (hX i).1)]
    exact (hX i).2
  have hFpos := renProductTreeFrostCost_pos (κ:=κ) ha hF₀ k
  have hβeq : h^(-β)=T^β := by unfold T; rw [Real.inv_rpow hh.le,Real.rpow_neg hh.le]
  have hζeq : h^(-ζ)=T^ζ := by unfold T; rw [Real.inv_rpow hh.le,Real.rpow_neg hh.le]
  have hTi : T⁻¹=h := inv_inv _
  have hF' : ∀s≥T⁻¹,∀c,renFiniteBallMass W X s c≤F*T^ζ*s^κ := by
    intro s hs c
    rw [hTi] at hs
    rw [←hζeq]
    exact hF s hs c
  have Hm := Hn ι w x hw ht hx hf
  have hM : renScalarMoment W X r T≤2*D*T^β := by
    have Hlarge : 1≤h^(-β) := by rw [hβeq]; exact Real.one_le_rpow (by linarith) hβ.le
    have Hsmall : h^(ζ*(k:ℝ)-1)≤1 := Real.rpow_le_one hh.le hh1 (by linarith)
    apply Hm.trans
    rw [←hβeq]
    nlinarith only [mul_le_mul_of_nonneg_left (Hsmall.trans Hlarge) (show 0≤D by linarith)]
  have Hpeak := renScalarMoment_product_peak W X hW hWt hXa r hT2 hl hu hFpos.le hκ hF'
  have Hpow : ‖renFiniteChar (renPairWeight W) (renPairProd X) ξ‖^N≤K*T^(-(κ-ζ-β)) := by
    apply Hpeak.trans
    calc
      _ ≤ (4*(2:ℝ)^(4*r)*F*4^κ)*T^(ζ-κ)*(2*D*T^β) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by unfold K; rw [show -(κ-ζ-β)=(ζ-κ)+β by ring,Real.rpow_add hT]; ring
  let g:=‖renFiniteChar (renPairWeight W) (renPairProd X) ξ‖
  have hg : 0≤g := norm_nonneg _
  change g≤C*T^(-(κ-ζ-β)/(4*(r:ℝ)+1))
  have Hroot := Real.rpow_le_rpow (pow_nonneg hg N) Hpow (inv_nonneg.mpr hN.le)
  rw [←Real.rpow_natCast,←Real.rpow_mul hg,mul_inv_cancel₀ hN.ne',Real.rpow_one] at Hroot
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hT.le _),←Real.rpow_mul hT.le] at Hroot
  apply Hroot.trans_eq
  unfold C N
  push_cast
  rw [div_eq_mul_inv]

end
end Falconer
