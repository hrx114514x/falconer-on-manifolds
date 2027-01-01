import Falconer.RenScalarSincPair

namespace Falconer
noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

theorem renFiniteChar_continuous (w x : ι→ℝ) : Continuous (renFiniteChar w x) := by
  unfold renFiniteChar renRealPhase
  fun_prop

def renScalarEnergy (w x : ι→ℝ) (T : ℝ) : ℝ :=
  ∫ ξ in (0:ℝ)..T,‖renFiniteChar w x ξ‖^2

theorem renScalarEnergy_nonneg (w x : ι→ℝ) {T : ℝ} (hT : 0≤T) :
    0≤renScalarEnergy w x T := intervalIntegral.integral_nonneg hT fun _ _=>sq_nonneg _

theorem renScalarEnergy_scale (w x : ι→ℝ) {T c : ℝ} (hc : 0<c) :
    ∫ ξ in (0:ℝ)..T,‖renFiniteChar w x (c*ξ)‖^2 =
      c⁻¹*renScalarEnergy w x (c*T) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun ξ : ℝ => ‖renFiniteChar w x ξ‖^2) (a:=0) (b:=T) hc.ne'
  simpa [renScalarEnergy,smul_eq_mul] using h

theorem renCollisionMass_mono (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h h' : ℝ} (hh : h≤h') (a : ℝ) :
    renCollisionMass w x h a≤renCollisionMass w x h' a := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases H : |x i-x j-a|≤h
  · simp [H,H.trans hh]
  · simp only [if_neg H]
    split
    · exact mul_nonneg (hw i) (hw j)
    · exact le_rfl

/-- The actual finite unweighted Fourier energy over positive bandwidth T
is comparable to T times the mesh collision C_(1/T). All constants
come from the independently verified triangular kernel. -/
theorem renScalarEnergy_collision (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {T : ℝ} (hT : 0<T) :
    (2/Real.pi)^2/2*T*renCollisionMass w x T⁻¹ 0 ≤ renScalarEnergy w x T ∧
    renScalarEnergy w x T ≤
      8*(∑' j : ℤ,TranslatedBinCollision.offsetWeight j)*T*renCollisionMass w x T⁻¹ 0 := by
  let F := fun ξ : ℝ => ‖renFiniteChar w x ξ‖^2
  have hF : Continuous F := (renFiniteChar_continuous w x).norm.pow 2
  have hF0 (ξ : ℝ) : 0≤F ξ := sq_nonneg _
  have hT' : 0<T/2 := by positivity
  have hh : T⁻¹ ≤ (T/2)⁻¹ := by
    apply inv_anti₀ hT'
    linarith
  have hlow := mul_le_mul_of_nonneg_left (renCollisionMass_mono w x hw hh 0)
      (sq_nonneg (2/Real.pi))
  have hlow' := hlow.trans (renSincPair_lower w x hw (inv_pos.mpr hT'))
  rw [inv_inv,renSincPair_triangular] at hlow'
  have H1 : ∫r in (0:ℝ)..1,(1-r)*F (T*r) ≤ ∫r in (0:ℝ)..1,F (T*r) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact ((continuous_const.sub continuous_id).mul (hF.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · exact (hF.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    · intro r hr
      have hr0 : 0≤r := hr.1
      nlinarith [mul_nonneg hr0 (hF0 (T*r))]
  have H2 : (∫r in (0:ℝ)..1,F (T*r))=T⁻¹*renScalarEnergy w x T := by
    simpa [F] using renScalarEnergy_scale w x (T:=1) hT
  rw [H2] at H1
  have H3 : (2/Real.pi)^2*renCollisionMass w x T⁻¹ 0 ≤ 2*(T⁻¹*renScalarEnergy w x T) := by
    apply hlow'.trans
    rw [show 2*(T/2)=T by ring]
    exact mul_le_mul_of_nonneg_left H1 (by norm_num)
  have H4 := mul_le_mul_of_nonneg_left H3 (show 0≤T/2 by positivity)
  have H5 : T/2*(2*(T⁻¹*renScalarEnergy w x T))=renScalarEnergy w x T := by
    field_simp [hT.ne']
    ring
  rw [H5] at H4
  constructor
  · convert H4 using 1 <;> ring
  · have hu := renSincPair_upper w x hw (inv_pos.mpr hT)
    rw [inv_inv] at hu
    have H6 : (∫r in (0:ℝ)..(1/2),F (2*T*r)) ≤ renSincPair w x T := by
      rw [renSincPair_triangular]
      rw [←intervalIntegral.integral_const_mul]
      let G := fun r : ℝ => 2*((1-r)*F (2*T*r))
      have hG : Continuous G := continuous_const.mul ((continuous_const.sub continuous_id).mul
        (hF.comp (continuous_const.mul continuous_id)))
      calc
        _ ≤ ∫r in (0:ℝ)..(1/2),G r := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact (hF.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
          · exact hG.intervalIntegrable _ _
          · intro r hr
            dsimp [G]
            have Hr : r≤1/2 := hr.2
            nlinarith [mul_nonneg (show 0≤1-2*r by linarith) (hF0 (2*T*r))]
        _ ≤ ∫r in (0:ℝ)..1,G r := by
          have ha := intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable (μ:=volume) 0 (1/2)) (hG.intervalIntegrable (μ:=volume) (1/2) 1)
          have hb : 0≤∫r in (1/2:ℝ)..1,G r := intervalIntegral.integral_nonneg (by norm_num) (fun r hr=>by
            dsimp [G]
            exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hr.2) (hF0 _)))
          linarith
        _ = _ := rfl
    have H7 : (∫r in (0:ℝ)..(1/2),F (2*T*r))=(2*T)⁻¹*renScalarEnergy w x T := by
      have H := renScalarEnergy_scale w x (T:=1/2) (c:=2*T) (by positivity)
      rw [show 2*T*(1/2)=T by ring] at H
      exact H
    rw [H7] at H6
    have H := mul_le_mul_of_nonneg_left (H6.trans hu) (show 0≤2*T by positivity)
    have He : 2*T*((2*T)⁻¹*renScalarEnergy w x T)=renScalarEnergy w x T := by
      rw [←mul_assoc,mul_inv_cancel₀ (by positivity : 0<2*T).ne',one_mul]
    rw [He] at H
    exact H.trans_eq (by ring)

end
end Falconer
