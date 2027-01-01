import Falconer.RenScalarMixedEnergy

namespace Falconer
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 500000
variable {ι : Type*} [Fintype ι]

/-- Doubling the product law costs only the fixed reciprocal
support floor in the same moment and bandwidth. -/
theorem renScalarMoment_double_bound (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) {T a : ℝ} (hT : 0<T) (ha : 0<a)
    (hx : ∀i,a≤x i ∧ x i≤1) :
    renScalarMoment (renPairWeight w) (renPairProd x) r T ≤
      a⁻¹*renScalarMoment w x r T := by
  let F := fun ξ : ℝ => ‖renFiniteChar w x ξ‖^(4*r)
  have hF : Continuous F := (renFiniteChar_continuous w x).norm.pow _
  have hF0 (ξ : ℝ) : 0≤F ξ := pow_nonneg (norm_nonneg _) _
  have H : renScalarMoment (renPairWeight w) (renPairProd x) r T ≤
      ∑i,w i*(∫ξ in (0:ℝ)..T,F (x i*ξ)) := by
    unfold renScalarMoment
    have hcont (i : ι) : Continuous (fun ξ:ℝ=>w i*F (x i*ξ)) :=
      continuous_const.mul (hF.comp (continuous_const.mul continuous_id))
    have hsum : (∑i,w i*(∫ξ in (0:ℝ)..T,F (x i*ξ))) =
        ∫ξ in (0:ℝ)..T,∑i,w i*F (x i*ξ) := by
      rw [intervalIntegral.integral_finset_sum (fun i _=>(hcont i).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul]
    rw [hsum]
    apply intervalIntegral.integral_mono_on hT.le
    · exact ((renFiniteChar_continuous _ _).norm.pow _).intervalIntegrable _ _
    · exact (continuous_finset_sum _ (fun i _=>hcont i)).intervalIntegrable _ _
    · intro ξ _
      dsimp only [F]
      rw [renFiniteChar_pairProd]
      have h := renFiniteChar_weightedJensen w (fun i=>renFiniteChar w x (ξ*x i)) hw ht (4*r)
      apply h.trans_eq
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm ξ (x i)]
  apply H.trans
  calc
    _ ≤ ∑i,w i*(a⁻¹*renScalarMoment w x r T) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have hxi : 0<x i := ha.trans_le (hx i).1
      have H' := intervalIntegral.integral_comp_mul_left F (a:=0) (b:=T) hxi.ne'
      simp only [mul_zero,smul_eq_mul] at H'
      rw [H']
      have Hm : 0≤x i*T := by positivity
      have Hm' : x i*T≤T := by nlinarith [mul_nonneg (sub_nonneg.mpr (hx i).2) hT.le]
      have Hadd := intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable (μ:=volume) 0 (x i*T)) (hF.intervalIntegrable (μ:=volume) (x i*T) T)
      have Hpos : 0≤∫ ξ in x i*T..T,F ξ := intervalIntegral.integral_nonneg Hm' (fun ξ _=>hF0 ξ)
      have HInt : (∫ ξ in (0:ℝ)..x i*T,F ξ)≤∫ ξ in (0:ℝ)..T,F ξ := by linarith
      exact mul_le_mul (inv_anti₀ ha (hx i).1) HInt
        (intervalIntegral.integral_nonneg Hm (fun ξ _=>hF0 ξ)) (inv_nonneg.mpr ha.le)
    _ = _ := by rw [←Finset.sum_mul,ht,one_mul]

/-- Exact mixture energy bounded by the original state moment,
with explicit support-floor factor. No collision flattening premise. -/
theorem renScalarMoment_mix_bound (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) {T a : ℝ} (hT : 0<T) (ha : 0<a)
    (hx : ∀i,a≤x i ∧ x i≤1) :
    let u := renDifferenceSumWeight w r
    let p := renDifferenceSumValue x r
    let v := renDifferenceSumWeight (renPairWeight w) r
    let q := renDifferenceSumValue (renPairProd x) r
    let σ := renMixWeight u v
    let z := renMixValue p q
    renScalarEnergy σ z T ≤ (1+a⁻¹)/2*renScalarMoment w x r T := by
  dsimp only
  let u := renDifferenceSumWeight w r
  let p := renDifferenceSumValue x r
  let v := renDifferenceSumWeight (renPairWeight w) r
  let q := renDifferenceSumValue (renPairProd x) r
  let σ := renMixWeight u v
  let z := renMixValue p q
  let f := fun ξ=>‖renFiniteChar w x ξ‖
  let g := fun ξ=>‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖
  have hF (ξ : ℝ) : ‖renFiniteChar σ z ξ‖=(f ξ^(2*r)+g ξ^(2*r))/2 := by
    unfold σ z
    rw [renFiniteChar_mix]
    dsimp only [u,p,v,q]
    rw [renFiniteChar_differenceSum,renFiniteChar_differenceSum]
    rw [←Complex.ofReal_add,←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hF' (ξ : ℝ) : ‖renFiniteChar σ z ξ‖^2 ≤ (f ξ^(4*r)+g ξ^(4*r))/2 := by
    have he (z:ℝ) : z^(4*r)=(z^(2*r))^2 := by rw [←pow_mul]; congr 1; ring
    rw [hF,he,he]
    nlinarith [sq_nonneg (f ξ^(2*r)-g ξ^(2*r))]
  have H : renScalarEnergy σ z T ≤
      (renScalarMoment w x r T + renScalarMoment (renPairWeight w) (renPairProd x) r T)/2 := by
    unfold renScalarEnergy renScalarMoment
    rw [←intervalIntegral.integral_add,←intervalIntegral.integral_div]
    · apply intervalIntegral.integral_mono_on hT.le
      · exact ((renFiniteChar_continuous _ _).norm.pow _).intervalIntegrable _ _
      · exact (((renFiniteChar_continuous _ _).norm.pow _).add
          ((renFiniteChar_continuous _ _).norm.pow _)).div_const _ |>.intervalIntegrable _ _
      · intro ξ _
        exact hF' ξ
    · exact ((renFiniteChar_continuous _ _).norm.pow _).intervalIntegrable _ _
    · exact ((renFiniteChar_continuous _ _).norm.pow _).intervalIntegrable _ _
  apply H.trans
  have H' := renScalarMoment_double_bound w x hw ht r hT ha hx
  linarith

/-- One full energy-improving step; the only deep assumption is
the independently formulated averaged collision flattening estimate
on the genuine mixture. -/
theorem renScalarMoment_step (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) {T a γ : ℝ} (hT : 0<T) (ha : 0<a)
    (hx : ∀i,a≤x i ∧ x i≤1) :
    let u := renDifferenceSumWeight w r
    let p := renDifferenceSumValue x r
    let v := renDifferenceSumWeight (renPairWeight w) r
    let q := renDifferenceSumValue (renPairProd x) r
    let σ := renMixWeight u v
    let z := renMixValue p q
    renMixedCollision σ z T⁻¹ ≤ T^(-γ)*renCollisionMass σ z T⁻¹ 0 →
    renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T ≤
      64*Real.pi^2*(∑' j : ℤ,TranslatedBinCollision.offsetWeight j)*(1+a⁻¹)*
        T^(-γ)*renScalarMoment w x r T := by
  dsimp only
  intro hf
  have H := renScalarMoment_iteration w x hw ht r hT hf
  have H' := renScalarMoment_mix_bound w x hw ht r hT ha hx
  dsimp only at H H'
  have hC : 0≤∑' j : ℤ,TranslatedBinCollision.offsetWeight j :=
    tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  exact H.trans ((mul_le_mul_of_nonneg_left H' (by positivity)).trans_eq (by ring))

end
end Falconer
