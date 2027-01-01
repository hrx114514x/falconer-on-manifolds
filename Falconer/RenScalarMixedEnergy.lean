import Falconer.RenScalarMixedIteration
import Falconer.RenScalarEnergyCollision

namespace Falconer
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

def renPairAffine (x : ι→ℝ) (y : ℝ) (p : ι×ι) :=
  x p.1+y*x p.2

theorem renFiniteChar_pairAffine (w x : ι→ℝ) (y ξ : ℝ) :
    renFiniteChar (renPairWeight w) (renPairAffine x y) ξ =
      renFiniteChar w x ξ*renFiniteChar w x (y*ξ) := by
  unfold renFiniteChar renPairWeight renPairAffine
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add,show ξ*(y*x j)=y*ξ*x j by ring,renRealPhase_add]
  push_cast
  ring

def renMixedCollision (w x : ι→ℝ) (h : ℝ) :=
  ∑ i,w i*renCollisionMass (renPairWeight w) (renPairAffine x (x i)) h 0

def renMixedEnergy (w x : ι→ℝ) (T : ℝ) :=
  ∫ ξ in (0:ℝ)..T, ∑ i,w i*‖renFiniteChar w x ξ‖^2*‖renFiniteChar w x (ξ*x i)‖^2

theorem renMixedEnergy_eq (w x : ι→ℝ) (T : ℝ) :
    renMixedEnergy w x T =
      ∑ i,w i*renScalarEnergy (renPairWeight w) (renPairAffine x (x i)) T := by
  unfold renMixedEnergy renScalarEnergy
  have hf := renFiniteChar_continuous w x
  have H (i : ι) : Continuous (fun ξ:ℝ=>w i*‖renFiniteChar w x ξ‖^2*‖renFiniteChar w x (ξ*x i)‖^2) :=
    (continuous_const.mul (hf.norm.pow 2)).mul ((hf.comp (continuous_id.mul continuous_const)).norm.pow 2)
  rw [intervalIntegral.integral_finset_sum (fun i _=>(H i).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro ξ _
  dsimp only
  rw [renFiniteChar_pairAffine,norm_mul,mul_pow,mul_comm (x i) ξ]
  ring

theorem renMixedEnergy_collision (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {T : ℝ} (hT : 0<T) :
    renMixedEnergy w x T ≤
      8*(∑' j : ℤ,TranslatedBinCollision.offsetWeight j)*T*renMixedCollision w x T⁻¹ := by
  rw [renMixedEnergy_eq]
  unfold renMixedCollision
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have H := (renScalarEnergy_collision (renPairWeight w) (renPairAffine x (x i))
    (renPairWeight_nonneg w hw) hT).2
  exact (mul_le_mul_of_nonneg_left H (hw i)).trans_eq (by ring)

theorem renMixedEnergy_gain (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {T γ : ℝ} (hT : 0<T)
    (hflatten : renMixedCollision w x T⁻¹ ≤ T^(-γ)*renCollisionMass w x T⁻¹ 0) :
    renMixedEnergy w x T ≤
      4*Real.pi^2*(∑' j : ℤ,TranslatedBinCollision.offsetWeight j)*T^(-γ)*renScalarEnergy w x T := by
  let C := ∑' j : ℤ,TranslatedBinCollision.offsetWeight j
  have hC : 0≤C := tsum_nonneg TranslatedBinCollision.offsetWeight_nonneg
  have H := (renMixedEnergy_collision w x hw hT).trans
    (mul_le_mul_of_nonneg_left hflatten (show 0≤8*C*T by positivity))
  have H' := (renScalarEnergy_collision w x hw hT).1
  have HH := mul_le_mul_of_nonneg_left H' (show 0≤4*Real.pi^2*C*T^(-γ) by positivity)
  apply H.trans
  apply le_trans _ HH
  change 8*C*T*(T^(-γ)*renCollisionMass w x T⁻¹ 0) ≤ 4*Real.pi^2*C*T^(-γ)*((2/Real.pi)^2/2*T*renCollisionMass w x T⁻¹ 0)
  apply le_of_eq
  field_simp [Real.pi_pos.ne']
  ring

def renScalarMoment (w x : ι→ℝ) (r : ℕ) (T : ℝ) :=
  ∫ ξ in (0:ℝ)..T,‖renFiniteChar w x ξ‖^(4*r)

/-- Exact integrated Li mixed iteration. The only non-elementary input
remaining is the independently stated averaged collision flattening
for the actual mixture law, not a Fourier or interval density premise. -/
theorem renScalarMoment_iteration (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) {T γ : ℝ} (hT : 0<T) :
    let u := renDifferenceSumWeight w r
    let a := renDifferenceSumValue x r
    let v := renDifferenceSumWeight (renPairWeight w) r
    let b := renDifferenceSumValue (renPairProd x) r
    let σ := renMixWeight u v
    let z := renMixValue a b
    renMixedCollision σ z T⁻¹ ≤ T^(-γ)*renCollisionMass σ z T⁻¹ 0 →
    renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T ≤
      128*Real.pi^2*(∑' j : ℤ,TranslatedBinCollision.offsetWeight j)*T^(-γ)*renScalarEnergy σ z T := by
  dsimp only
  let u := renDifferenceSumWeight w r
  let a := renDifferenceSumValue x r
  let v := renDifferenceSumWeight (renPairWeight w) r
  let b := renDifferenceSumValue (renPairProd x) r
  let σ := renMixWeight u v
  let z := renMixValue a b
  have hu : ∀p,0≤u p := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg w hw) _
  have hv : ∀p,0≤v p := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg _ (renPairWeight_nonneg w hw)) _
  have hσ : ∀p,0≤σ p := renMixWeight_nonneg u v hu hv
  intro hflatten
  change renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T ≤
    128*Real.pi^2*(∑' j : ℤ,TranslatedBinCollision.offsetWeight j)*T^(-γ)*renScalarEnergy σ z T
  have H : renScalarMoment (renPairWeight w) (renPairProd x) (2*r^2+r) T ≤ 32*renMixedEnergy σ z T := by
    unfold renScalarMoment renMixedEnergy
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT.le
    · exact ((renFiniteChar_continuous _ _).norm.pow _).intervalIntegrable _ _
    · apply Continuous.intervalIntegrable
      apply continuous_const.mul
      apply continuous_finset_sum
      intro p _
      exact (continuous_const.mul ((renFiniteChar_continuous σ z).norm.pow 2)).mul
        (((renFiniteChar_continuous σ z).comp (continuous_id.mul continuous_const)).norm.pow 2)
    · intro ξ _
      exact renFiniteChar_mixedIteration w x hw ht r ξ
  exact H.trans ((mul_le_mul_of_nonneg_left (renMixedEnergy_gain σ z hσ hT hflatten) (by norm_num)).trans_eq (by ring))

end
end Falconer
