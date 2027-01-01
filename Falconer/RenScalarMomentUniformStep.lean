import Falconer.RenScalarLiDyadicFlatten
import Falconer.RenScalarMixedBound
import Falconer.RenScalarMixedFrostmanActual
import Falconer.RenScalarMixedLow

namespace Falconer
noncomputable section
open Set Finset Filter MeasureTheory
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000

universe u v
def renLiUniformFlatten (κ β ζ : ℝ) : Prop :=
    ∀ {B Bx F₀ : ℝ}, 1≤B → 0≤Bx → 0<F₀ →
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (ω : Type v) [Fintype ι] [Fintype ω],
      ∀ (w x : ι→ℝ) (u y : ω→ℝ),
      (∀i,0≤w i) → (∑i,w i=1) → (∀j,0≤u j) → (∑j,u j≤1) →
      (∀j,|y j|≤B) → (∀i,|x i|≤Bx) →
      (let h:=renDyadicWeightFloor n
       (∀r≥h,∀c,renFiniteBallMass w x r c≤F₀*h^(-ζ)*r^κ) →
       (∀r≥h,∀c,renFiniteBallMass u y r c≤F₀*h^(-ζ)*r^κ) →
       h^(1-β)≤renCollisionMass w x h 0 →
       (∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) <
         h^ζ*renCollisionMass w x h 0)

theorem renLiUniformFlatten_of_realLi {κ β : ℝ}
    (hκ : 0<κ) (hβ : 0<β) (hβ1 : β<1)
    (hLi : renRealLiSumProduct κ (β/2)) :
    ∃ ζ : ℝ,0<ζ ∧ renLiUniformFlatten.{u,v} κ β ζ :=
  renLiCollision_dyadic_flatten hκ hβ hβ1 hLi

/-- Uniform one-step recurrence. Small self-collision is already
a terminal energy gain. Otherwise the real Li theorem gives a
strict factor h^ζ of the previous actual state moment. Both branches
combine into the additive low-energy floor, with no assumptions on
the mixture apart from its inherited original Frostman bound. -/
theorem renScalarMoment_uniform_step {κ β ζ a F₀ : ℝ}
    (hζ : 0<ζ) (ha : 0<a) (ha1 : a≤1) (hF₀ : 0<F₀)
    (hflat : renLiUniformFlatten.{u,u} κ β ζ) (r : ℕ) (hr : 0<r) :
    ∃ C : ℝ,1≤C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (ι : Type u) [Fintype ι] (w x : ι→ℝ),
      (∀i,0≤w i) → (∑i,w i=1) → (∀i,a≤x i ∧ x i≤1) →
      (let h:=renDyadicWeightFloor n
       let T:=h⁻¹
       (∀s≥h,∀c,renFiniteBallMass w x s c≤F₀*h^(-ζ)*s^κ) →
       renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T≤
         C*(h^ζ*renScalarMoment w x r T+h^(-β))) := by
  let D := ∑' j : ℤ,TranslatedBinCollision.offsetWeight j
  have hD : 0≤D := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  let C₁ := 64*Real.pi^2*D*(1+a⁻¹)
  let C₂ := 256*D
  let C := 1+C₁+C₂
  have hC₁ : 0≤C₁ := by positivity
  have hC₂ : 0≤C₂ := by positivity
  have hC : 1≤C := by dsimp [C]; linarith
  have hC1 : C₁≤C := by dsimp [C]; linarith
  have hC2 : C₂≤C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  let F₁ := F₀*(1+a^(-κ))
  have hF₁ : 0<F₁ := by positivity
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  have Hr := hflat (B:=(r:ℝ)) (Bx:=(r:ℝ)) (F₀:=F₁) hr1 (by positivity) hF₁
  filter_upwards [Hr] with n H
  intro ι _ w x hw ht hx
  let h:=renDyadicWeightFloor n
  let T:=h⁻¹
  change (∀s≥h,∀c,renFiniteBallMass w x s c≤F₀*h^(-ζ)*s^κ)→
    renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T≤
      C*(h^ζ*renScalarMoment w x r T+h^(-β))
  intro hfrost
  have hh := renDyadicWeightFloor_pos n
  have hT : 0<T := inv_pos.mpr hh
  have hTi : T⁻¹=h := inv_inv _
  let u := renDifferenceSumWeight w r
  let p := renDifferenceSumValue x r
  let v := renDifferenceSumWeight (renPairWeight w) r
  let q := renDifferenceSumValue (renPairProd x) r
  let σ := renMixWeight u v
  let z := renMixValue p q
  have hMix := renScalarMoment_mix_frostman w x hw ht r hr hh ha ha1
    (show 0≤F₀*h^(-ζ) by positivity) hx hfrost
  obtain ⟨hσ,hσt,hz,hf⟩ := hMix
  have hf' : ∀s≥h,∀c,renFiniteBallMass σ z s c≤F₁*h^(-ζ)*s^κ := by
    intro s hs c
    exact (hf s hs c).trans_eq (by unfold F₁; ring)
  have hze : T^(-ζ)=h^ζ := by
    unfold T
    rw [Real.inv_rpow hh.le,Real.rpow_neg hh.le,inv_inv]
  have hβe : T^β=h^(-β) := by unfold T; rw [Real.inv_rpow hh.le,Real.rpow_neg hh.le]
  have hβe' : T^(β-1)=h^(1-β) := by
    unfold T
    rw [Real.inv_rpow hh.le,←Real.rpow_neg hh.le]
    congr 1
    ring
  have hM : 0≤renScalarMoment w x r T := renScalarMoment_nonneg w x r hT.le
  by_cases hlow : renCollisionMass σ z h 0≤h^(1-β)
  · have Hl : renCollisionMass σ z T⁻¹ 0≤T^(β-1) := by rw [hTi,hβe']; exact hlow
    have H' := renScalarMoment_step_low w x hw ht r (β:=β) hT Hl
    rw [hβe] at H'
    apply H'.trans
    change C₂*h^(-β)≤C*(h^ζ*renScalarMoment w x r T+h^(-β))
    exact (mul_le_mul_of_nonneg_right hC2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by linarith))
  · have H' := H _ _ σ z σ z hσ hσt hσ (le_of_eq hσt) hz hz hf' hf' (le_of_lt (lt_of_not_ge hlow))
    have Hf : renMixedCollision σ z T⁻¹≤T^(-ζ)*renCollisionMass σ z T⁻¹ 0 := by
      rw [hTi,hze]
      exact H'.le
    have Hm := renScalarMoment_step w x hw ht r hT ha hx Hf
    rw [hze] at Hm
    apply Hm.trans
    change C₁*h^ζ*renScalarMoment w x r T≤C*(h^ζ*renScalarMoment w x r T+h^(-β))
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hC1 (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by linarith))

end
end Falconer
