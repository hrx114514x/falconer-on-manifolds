import Falconer.RenScalarClassSize

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

theorem renDyadicClass_mass_card_lower (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (j : Fin (J+1)) (hj : j.val≠J) {h m : ℝ} (hh : 0≤h) (hm : 0 ≤ m)
    (hmass : m≤∑i,renMassPart w label j i) :
    m^2≤4*renCollisionMass w x h 0*(Fintype.card {i : ι // label i=j}:ℝ) := by
  let U := renDyadicWeightFloor j.val
  let M := (Fintype.card {i : ι // label i=j}:ℝ)
  have H := hmass.trans (renDyadicWeight_class_size w J label hlabel j hj).2
  have H' := (renDyadicWeight_class_upper w x hw ht J label hlabel j hj hh).2
  have Hsq := pow_le_pow_left₀ hm H 2
  rw [mul_pow] at Hsq
  change m^2≤U^2*M^2 at Hsq
  have Ht := mul_le_mul_of_nonneg_right H' (show 0≤M by positivity)
  change U^2*M*M≤_ at Ht
  nlinarith

/-- Selected class cardinalities are comparable to inverse original
collision, with explicit independent multipliers. This is the
balanced-size bookkeeping required by the additive-multiplicative
BSG iteration. -/
theorem renDyadicClass_size_two_sided (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (p : Fin (J+1)×Fin (J+1)) (hp1 : p.1.val≠J) (hp2 : p.2.val≠J)
    {h η y b : ℝ} (hh : 0<h) (hη : 0<η) (hb : 0<b) (hy : b≤|y|)
    (hC : 0<renCollisionMass w x h 0)
    (hsep : ∀i j,i≠j→h≤|x i-x j|)
    (H : η*renCollisionMass w x h 0 ≤
      renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0) :
    let D := ((2*⌈b⁻¹⌉+3).toNat:ℝ)
    let E := renCollisionMass w x h 0
    let M := (Fintype.card {i : ι // label i=p.1}:ℝ)
    let N := (Fintype.card {i : ι // label i=p.2}:ℝ)
    η^2/(4*D^2*E)≤M ∧ M≤50/(η*E) ∧
    η^2/(100*E)≤N ∧ N≤10*D/(η*E) := by
  dsimp only
  let D := ((2*⌈b⁻¹⌉+3).toNat:ℝ)
  let E := renCollisionMass w x h 0
  let M := (Fintype.card {i : ι // label i=p.1}:ℝ)
  let N := (Fintype.card {i : ι // label i=p.2}:ℝ)
  have hD : 0<D := by
    dsimp [D]
    have H := Int.ceil_nonneg (inv_nonneg.mpr hb.le)
    exact_mod_cast (show 0<(2*⌈b⁻¹⌉+3).toNat by omega)
  obtain ⟨hm,hn,hM,hN⟩ := renDyadicClass_mass_size w x hw ht J label hlabel p hp1 hp2 hh hη hb hy hC hsep H
  have hm' := renDyadicClass_mass_card_lower w x hw ht J label hlabel p.1 hp1 hh.le
    (m:=η/D) (by positivity) hm
  have hn' := renDyadicClass_mass_card_lower w x hw ht J label hlabel p.2 hp2 hh.le
    (m:=η/5) (by positivity) hn
  change (η/D)^2≤4*E*M at hm'
  change (η/5)^2≤4*E*N at hn'
  change η*E*M≤50 at hM
  change η*E*N≤10*D at hN
  change η^2/(4*D^2*E)≤M ∧ M≤50/(η*E) ∧ η^2/(100*E)≤N ∧ N≤10*D/(η*E)
  refine ⟨?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right hm' (sq_nonneg D)
    rw [div_pow,div_mul_cancel₀ _ (sq_pos_of_pos hD).ne'] at H
    exact H.trans_eq (by ring)
  · apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_comm _ _).trans_le hM
  · apply (div_le_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_right hn' (by norm_num : (0:ℝ)≤25)
    rw [div_pow] at H
    norm_num at H
    nlinarith
  · apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_comm _ _).trans_le hN

end
end Falconer
