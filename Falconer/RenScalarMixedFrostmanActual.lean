import Falconer.RenScalarMixedFrostman

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000
variable {ι : Type*} [Fintype ι]

theorem renFiniteBallMass_pairProd_frostman (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    {h a F κ : ℝ} (hh : 0<h) (ha : 0<a) (ha1 : a≤1) (hF : 0≤F)
    (hx : ∀i,a≤x i ∧ x i≤1)
    (hball : ∀r≥h,∀c,renFiniteBallMass w x r c≤F*r^κ) :
    ∀r≥h,∀c,renFiniteBallMass (renPairWeight w) (renPairProd x) r c≤F*a^(-κ)*r^κ := by
  intro r hr c
  have hr0 := hh.trans_le hr
  have hr' : r≤r/a := (le_div_iff₀ ha).mpr (by nlinarith [mul_nonneg hr0.le (sub_nonneg.mpr ha1)])
  have H := renFiniteBallMass_pairProd w x hw ht hr0.le ha (show r/a≤r/a by rfl)
    (fun i=> (hx i).1.trans (le_abs_self _))
    (hball (r/a) (hr.trans hr')) c
  apply H.trans_eq
  rw [Real.div_rpow hr0.le ha.le,Real.rpow_neg ha.le]
  ring

theorem renPairProd_support (x : ι→ℝ) {a : ℝ} (ha : 0≤a)
    (hx : ∀i,a≤x i ∧ x i≤1) :
    ∀ p, a*a≤renPairProd x p ∧ renPairProd x p≤1 := by
  intro p
  unfold renPairProd
  exact ⟨mul_le_mul (hx p.1).1 (hx p.2).1 ha (ha.trans (hx p.1).1),
    (mul_le_mul (hx p.1).2 (hx p.2).2 (ha.trans (hx p.2).1) (by norm_num)).trans_eq (by norm_num)⟩

theorem renDifferenceSum_support (x : ι→ℝ) {a : ℝ} (ha : 0≤a)
    (hx : ∀i,a≤x i ∧ x i≤1) (r : ℕ) :
    ∀p, |renDifferenceSumValue x r p|≤r := by
  intro p
  unfold renDifferenceSumValue renFiniteSumValue renPairDiff
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑j : Fin r,(1:ℝ) := Finset.sum_le_sum fun j _=>abs_le.mpr
      ⟨by linarith [(hx (p j).1).1,(hx (p j).2).2],
       by linarith [(hx (p j).1).2,(hx (p j).2).1]⟩
    _ = r := by simp

/-- Exact original law of the mixed moment step: mass one, bounded
support independent of mesh, Frostman cap with a fixed cost. -/
theorem renScalarMoment_mix_frostman (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (r : ℕ) (hr : 0<r) {h a F κ : ℝ} (hh : 0<h) (ha : 0<a) (ha1 : a≤1) (hF : 0≤F)
    (hx : ∀i,a≤x i ∧ x i≤1)
    (hball : ∀s≥h,∀c,renFiniteBallMass w x s c≤F*s^κ) :
    let u := renDifferenceSumWeight w r
    let p := renDifferenceSumValue x r
    let v := renDifferenceSumWeight (renPairWeight w) r
    let q := renDifferenceSumValue (renPairProd x) r
    let σ := renMixWeight u v
    let z := renMixValue p q
    (∀i,0≤σ i) ∧ (∑i,σ i=1) ∧ (∀i,|z i|≤r) ∧
      (∀s≥h,∀c,renFiniteBallMass σ z s c≤F*(1+a^(-κ))*s^κ) := by
  dsimp only
  let u := renDifferenceSumWeight w r
  let p := renDifferenceSumValue x r
  let v := renDifferenceSumWeight (renPairWeight w) r
  let q := renDifferenceSumValue (renPairProd x) r
  let σ := renMixWeight u v
  let z := renMixValue p q
  have hw' := renPairWeight_nonneg w hw
  have ht' := renPairWeight_total w ht
  have hu : ∀i,0≤u i := renFiniteSumWeight_nonneg _ hw' _
  have hv : ∀i,0≤v i := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg _ hw') _
  have hut : ∑i,u i=1 := renFiniteSumWeight_total _ ht' _
  have hvt : ∑i,v i=1 := renFiniteSumWeight_total _ (renPairWeight_total _ ht') _
  refine ⟨renMixWeight_nonneg u v hu hv,renMixWeight_total u v hut hvt,?_,?_⟩
  · intro i
    cases i with
    | inl j => exact renDifferenceSum_support x ha.le hx r j
    | inr j => exact renDifferenceSum_support (renPairProd x) (mul_nonneg ha.le ha.le) (renPairProd_support x ha.le hx) r j
  · intro s hs c
    have hs0 := hh.trans_le hs
    have hP := renFiniteBallMass_pairProd_frostman w x hw ht hh ha ha1 hF hx hball s hs
    have hu' : renFiniteBallMass u p s c≤F*s^κ := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      apply renFiniteBallMass_sum _ _ hw' ht' n hs0.le
      exact fun a=>renFiniteBallMass_pairDiff w x hw ht hs0.le (hball s hs) a
    have hv' : renFiniteBallMass v q s c≤F*a^(-κ)*s^κ := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      apply renFiniteBallMass_sum _ _ (renPairWeight_nonneg _ hw') (renPairWeight_total _ ht') n hs0.le
      exact fun a=>renFiniteBallMass_pairDiff _ _ hw' ht' hs0.le hP a
    rw [show renFiniteBallMass σ z s c=(renFiniteBallMass u p s c+renFiniteBallMass v q s c)/2 from renFiniteBallMass_mix u p v q s c]
    nlinarith only [hu',hv',mul_nonneg hF (Real.rpow_nonneg hs0.le κ),
      mul_nonneg (mul_nonneg hF (Real.rpow_nonneg ha.le (-κ))) (Real.rpow_nonneg hs0.le κ)]

end
end Falconer
