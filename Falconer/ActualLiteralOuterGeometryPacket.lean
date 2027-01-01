import Falconer.ActualLiteralHighGeometryPacket
open Set MeasureTheory Metric
open scoped ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The outer original separated local relation has a genuine fixed
(nonunit) physical normalizer chosen from the actual parent
separation, and literal original supports under the same Ptest. -/
theorem actualLiteral_outer_geometry_packet
    (e Rloc γ sep Bmax r:ℝ) (he:0<e) (he1:e≤1) (hγ:0<γ) (hsep:2*Rloc+γ≤sep)
    (hr:0<r) (hrlarge:r≤e) (hsmall:r*Rloc≤e/160)
    (x₀ y₀:E) (hxRoot:x₀∈closedBall (0:E) (e/160)) (hyRoot:y₀∈closedBall (0:E) (e/160))
    (hsep':sep*r≤dist y₀ x₀) (hmax':dist y₀ x₀≤Bmax*r)
    (X Y:Set E) (hX:X⊆closedBall x₀ (r*Rloc)) (hY:Y⊆closedBall y₀ (r*Rloc)) :
    ∃ κ∈actualLiteralHighPtest (E:=E) Rloc γ Bmax,
      ∃ hκ₁:κ.1=e, ∃ hκ₂:0<κ.2.1,
      (κ.1*κ.2.1)⁻¹=r⁻¹ ∧
      let F := actualLowPhysicalLeftCoord κ (by rw [hκ₁]; exact he.ne') hκ₂.ne'
      let G := actualLowPhysicalRightCoord κ (by rw [hκ₁]; exact he.ne') hκ₂.ne'
      F.symm '' X⊆closedBall (0:E) Rloc ∧
      G.symm '' Y⊆closedBall (0:E) Rloc ∧
      (∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
        F u∈closedBall (0:E) (e/80) ∧ G v∈closedBall (0:E) (e/80) ∧ F u≠G v ∧
        (shellCellFrame κ (u,v)).2∈retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))) ∧
      (∀ x y:E,shellCellFrame κ (F.symm x,G.symm y)=smoothPatchPhysicalMorseParameter e (x,y)) := by
  let κ : ℝ×ℝ×E×E := (e,(r/e,e⁻¹ • x₀,r⁻¹ • (y₀-x₀)))
  have hκ₁ : κ.1=e := rfl
  have hκ₂ : 0<κ.2.1 := div_pos hr he
  have hnₓ : ‖x₀‖≤e/160 := by simpa [mem_closedBall,dist_zero_right] using hxRoot
  have hnᵧ : ‖y₀‖≤e/160 := by simpa [mem_closedBall,dist_zero_right] using hyRoot
  have hκmem : κ∈actualLiteralHighPtest Rloc γ Bmax := by
    refine ⟨⟨he.le,he1⟩,⟨hκ₂.le,?_⟩,?_,?_,?_⟩
    · exact (div_le_one he).mpr hrlarge
    · change e⁻¹ • x₀∈closedBall (0:E) (1/160)
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
      exact (mul_le_mul_of_nonneg_left hnₓ (inv_nonneg.mpr he.le)).trans_eq (by field_simp)
    · change r⁻¹ • (y₀-x₀)∈closedBall (0:E) Bmax
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left hmax' (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
    · change 2*Rloc+γ≤‖r⁻¹ • (y₀-x₀)‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm]
      exact hsep.trans ((show sep=r⁻¹*(sep*r) by field_simp).trans_le
        (mul_le_mul_of_nonneg_left hsep' (inv_nonneg.mpr hr.le)))
  have hscale : (κ.1*κ.2.1)⁻¹=r⁻¹ := by
    change (e*(r/e))⁻¹=_
    rw [mul_div_cancel₀ _ he.ne']
  let F := actualLowPhysicalLeftCoord κ (by rw [hκ₁]; exact he.ne') hκ₂.ne'
  let G := actualLowPhysicalRightCoord κ (by rw [hκ₁]; exact he.ne') hκ₂.ne'
  have hF (u:E) : F u=x₀+r • u := by
    rw [actualLowPhysicalLeftCoord_apply]
    change e • (e⁻¹ • x₀+(r/e) • u)=_
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ he.ne',one_smul,mul_div_cancel₀ _ he.ne']
  have hG (v:E) : G v=y₀+r • v := by
    rw [actualLowPhysicalRightCoord_apply]
    change e • (e⁻¹ • x₀+(r/e) • (r⁻¹ • (y₀-x₀)+v))=_
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ he.ne',one_smul,mul_div_cancel₀ _ he.ne',
      smul_add,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    abel
  have hinv (x:E) : F.symm x=r⁻¹ • (x-x₀) := by
    apply F.injective
    rw [F.apply_symm_apply,hF,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    abel
  have hinv' (y:E) : G.symm y=r⁻¹ • (y-y₀) := by
    apply G.injective
    rw [G.apply_symm_apply,hG,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    abel
  have hPsub : F.symm '' X⊆closedBall (0:E) Rloc := by
    rintro u ⟨x,hx,rfl⟩
    rw [hinv,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm]
    have hh := mem_closedBall.mp (hX hx)
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  have hQsub : G.symm '' Y⊆closedBall (0:E) Rloc := by
    rintro v ⟨y,hy,rfl⟩
    rw [hinv',mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm]
    have hh := mem_closedBall.mp (hY hy)
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)).trans_eq (by field_simp)
  have hframe (u v:E) : shellCellFrame κ (u,v)=smoothPatchPhysicalMorseParameter e (F u,G v) := by
    simpa only [F,G,actualLowPhysicalLeftCoord_apply,actualLowPhysicalRightCoord_apply,hκ₁] using
      smoothPatch_shellCellFrame_eq_physical κ u v (by rwa [hκ₁]) hκ₂
  refine ⟨κ,hκmem,hκ₁,hκ₂,hscale,hPsub,hQsub,?_,?_⟩
  · intro u hu v hv
    have hnu : ‖u‖≤Rloc := by simpa [mem_closedBall,dist_zero_right] using hu
    have hnv : ‖v‖≤Rloc := by simpa [mem_closedBall,dist_zero_right] using hv
    have hFu : F u∈closedBall (0:E) (e/80) := by
      rw [hF,mem_closedBall,dist_zero_right]
      have hh := norm_add_le x₀ (r•u)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hh
      linarith [mul_le_mul_of_nonneg_left hnu hr.le]
    have hGv : G v∈closedBall (0:E) (e/80) := by
      rw [hG,mem_closedBall,dist_zero_right]
      have hh := norm_add_le y₀ (r•v)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hh
      linarith [mul_le_mul_of_nonneg_left hnv hr.le]
    have hne : F u≠G v := by
      intro hEq
      have huv : y₀-x₀=r • (u-v) := by
        rw [hF,hG] at hEq
        have hEq' : y₀=x₀+r•u-r•v := eq_sub_of_add_eq hEq.symm
        rw [hEq',smul_sub]
        abel
      have hh := hsep'
      rw [dist_eq_norm,huv,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hh
      have hh' := (le_of_mul_le_mul_left (by simpa only [mul_comm sep r] using hh) hr : sep≤‖u-v‖)
      have hsub := norm_sub_le u v
      linarith
    refine ⟨hFu,hGv,hne,?_⟩
    rw [hframe]
    exact smoothPatchPhysicalMorseParameter_mem e he (1/80) (F u) (G v)
      (by convert hFu using 1 <;> ring) (by convert hGv using 1 <;> ring) hne
  · intro x y
    rw [hframe,F.apply_symm_apply,G.apply_symm_apply]
end
end Falconer
