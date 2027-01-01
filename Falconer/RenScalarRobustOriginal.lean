import Falconer.RenScalarRobustDyadicFlatten
import Falconer.RenScalarCellSameWidth
import Falconer.RenScalarMomentUniformStep

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 350000
universe u v

/-- Original finite weights and arbitrary duplicate support:
the same-width cell compression carries the rank-one robust
projection gain back to the unrounded probability law. -/
theorem renLiUniformFlatten_of_robustProjection {κ β : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hHe : ∀ α ∈ Icc (κ/2) (2-β/2), renHePlanarRobust.{v} α κ) :
    ∃ ζ : ℝ, 0 < ζ ∧ renLiUniformFlatten.{u,v} κ β ζ := by
  obtain ⟨ζ₀,hζ₀,Hflat⟩ := renRobustCollision_separated_dyadic_flatten.{0,v}
    hκ hκ1 (show 0 < β/2 by positivity) (show β/2 < 1 by linarith) hHe
  let ζ := ζ₀/2
  have hζ : 0 < ζ := by positivity
  refine ⟨ζ,hζ,?_⟩
  intro B Bx F₀ hB hBx hF₀
  let D : ℝ := ((2*⌈2+B⌉+3).toNat:ℝ)
  have hD : 0 < D := by
    unfold D
    have H := Int.ceil_nonneg (show 0 ≤ 2+B by linarith)
    exact_mod_cast (show 0 < (2*⌈2+B⌉+3).toNat by omega)
  filter_upwards [Hflat (B:=B) (Bx:=Bx+1) (F₀:=F₀*2^κ) hB (by positivity) (by positivity),
    renLiDyadic_power_eventually 11 (β/2) 0 (by positivity),
    renLiDyadic_power_eventually (7*D) ζ₀ ζ (by unfold ζ; linarith)] with n HF hgain hwidth
  intro ι ω _ _ w x u y hw ht hu hut hy hx
  let h := renDyadicWeightFloor n
  change (∀r ≥ h,∀c,renFiniteBallMass w x r c ≤ F₀*h^(-ζ)*r^κ) →
    (∀r ≥ h,∀c,renFiniteBallMass u y r c ≤ F₀*h^(-ζ)*r^κ) →
    h^(1-β) ≤ renCollisionMass w x h 0 → _
  intro hFx hFy hE
  by_contra! Hbad
  let P := renScalarCells x h
  let W := fun k : ↥P => renScalarCellWeight w x h k
  let a := fun k : ↥P => h*((k:ℤ):ℝ)
  let E := renCollisionMass W a h 0
  have hh := renDyadicWeightFloor_pos n
  have hh1 := renLiDyadic_floor_le_one n
  have hW : ∀ k,0 ≤ W k := fun k => renScalarCells_weight_nonneg w x h hw k
  have hWt : ∑ k,W k=1 := renScalarCellCompression_total w x h ht
  have ha : ∀k,|a k| ≤ Bx+1 := fun k => (renScalarCellCompression_support x hh hx k).trans (by linarith)
  have hs := renScalarCellCompression_separated x hh
  have hpow : h^(-ζ) ≤ h^(-ζ₀) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by unfold ζ; linarith)
  have hCapX : ∀ r ≥ h, ∀ c, renFiniteBallMass W a r c ≤ (F₀*2^κ)*h^(-ζ₀)*r^κ := by
    intro r hr c
    have hr0 : 0 ≤ r := hh.le.trans hr
    calc
      _ ≤ renFiniteBallMass w x (r+h) c := renScalarCellCompression_ball w x hw hh c
      _ ≤ F₀*h^(-ζ)*(r+h)^κ := hFx _ (by linarith) c
      _ ≤ F₀*h^(-ζ₀)*(2*r)^κ := by gcongr <;> linarith
      _ = _ := by rw [Real.mul_rpow (by norm_num) hr0]; ring
  have hCapY : ∀r ≥ h,∀c,renFiniteBallMass u y r c ≤ (F₀*2^κ)*h^(-ζ₀)*r^κ := by
    intro r hr c
    have hr0 : 0 ≤ r := hh.le.trans hr
    have h2 : 1 ≤ (2:ℝ)^κ := Real.one_le_rpow (by norm_num) hκ.le
    calc
      _ ≤ F₀*h^(-ζ)*r^κ := hFy r hr c
      _ ≤ (F₀*2^κ)*h^(-ζ₀)*r^κ := by
        gcongr
        exact le_mul_of_one_le_right hF₀.le h2
  have hE' : h^(1-β/2) ≤ E := by
    have H := (renScalarCellCompression_self_compare w x hw hh).1
    change renCollisionMass w x h 0 ≤ 11*E at H
    have Hg : 11*h^(β/2) ≤ 1 := by simpa using hgain.le
    have Hmul := mul_le_mul_of_nonneg_right Hg (Real.rpow_nonneg hh.le (1-β))
    rw [mul_assoc,←Real.rpow_add hh,one_mul,show β/2+(1-β)=1-β/2 by ring] at Hmul
    linarith
  have hEpos := (Real.rpow_pos_of_pos hh (1-β/2)).trans_le hE'
  have Hbad' := renScalarCellCompression_mixed_relative w x u y hw hu hh (by linarith : 0 ≤ B)
    (Real.rpow_nonneg hh.le ζ) hy Hbad
  change h^ζ/(7*D)*E ≤ ∑j,u j*renCollisionMass (renPairWeight W) (renPairAffine a (y j)) h 0 at Hbad'
  have Hstrict : h^ζ₀ < h^ζ/(7*D) := (lt_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hwidth)
  have HF' := HF (↥P) ω W a u y hW hWt hu hut hy ha hs hCapX hCapY hE'
  exact (not_lt_of_ge Hbad') (HF'.trans_le (mul_le_mul_of_nonneg_right Hstrict.le hEpos.le))
end
end Falconer
