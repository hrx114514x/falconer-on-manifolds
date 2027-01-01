import Falconer.SmoothPatchActualPartitionTouching
import Falconer.ActualLowNamedNormalizedABridge
import Falconer.ActualSuffixCubeGeometry
open Set MeasureTheory Metric
open scoped ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fixed compact true normalized parent-pair parameter set. The
depth variable can approach zero but both normalized parent centers
are separated by a fixed positive margin. -/
def actualLiteralHighPtest (Rloc γ Bmax:ℝ) : Set (ℝ×ℝ×E×E) :=
    (Icc (0:ℝ) 1) ×ˢ (Icc 0 1 ×ˢ
      (closedBall (0:E) (1/160) ×ˢ (closedBall (0:E) Bmax ∩ {v | 2*Rloc+γ≤‖v‖})))

theorem actualLiteralHighPtest_compact (Rloc γ Bmax:ℝ) :
    IsCompact (actualLiteralHighPtest (E:=E) Rloc γ Bmax) := by
  unfold actualLiteralHighPtest
  exact isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))))

/-- Each actual original separated positive D parent pair at
arbitrary depth chooses its own literal affine cell parameter in
the one fixed Ptest. Both inverse parent maps land inside the
same local normalized ball, and every possible local pair (not
only the measured support) lies in the actual fixed segment
parameter set used by signed stationary phase. -/
theorem actualLiteral_high_geometry_packet {d:ℕ}
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (e Rloc γ sep Bmax:ℝ) (he:0<e) (he1:e≤1) (hγ:0<γ) (hsep:2*Rloc+γ≤sep)
    (hRloc:Real.sqrt d*C.side≤Rloc)
    (hroot:suffixPhysicalCube b o C⊆closedBall (0:E) (e/160))
    (a:ℕ) (hrlarge:((2:ℝ)^a)⁻¹≤e) (hsmall:((2:ℝ)^a)⁻¹*Rloc≤e/160)
    (P Q:List (Fin d→Bool)) (hP:P.length=a) (hQ:Q.length=a)
    (hsepPQ:∀ x∈SuffixParent b o C P,∀ y∈SuffixParent b o C Q,
      sep*(2:ℝ)^(-(a:ℝ))≤dist y x)
    (hmaxPQ:∀ x∈SuffixParent b o C P,∀ y∈SuffixParent b o C Q,
      dist y x≤Bmax*(2:ℝ)^(-(a:ℝ))) :
    ∃ κ∈actualLiteralHighPtest (E:=E) Rloc γ Bmax,
      ∃ hκ₁:κ.1=e, ∃ hκ₂:0<κ.2.1,
      (κ.1*κ.2.1)⁻¹=(2:ℝ)^a ∧
      let F := actualLowPhysicalLeftCoord κ (by rw [hκ₁]; exact he.ne') hκ₂.ne'
      let G := actualLowPhysicalRightCoord κ (by rw [hκ₁]; exact he.ne') hκ₂.ne'
      F.symm '' SuffixParent b o C P⊆closedBall (0:E) Rloc ∧
      G.symm '' SuffixParent b o C Q⊆closedBall (0:E) Rloc ∧
      (∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
        F u∈closedBall (0:E) (e/80) ∧ G v∈closedBall (0:E) (e/80) ∧ F u≠G v ∧
        (shellCellFrame κ (u,v)).2∈retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))) ∧
      (∀ x y:E,shellCellFrame κ (F.symm x,G.symm y)=smoothPatchPhysicalMorseParameter e (x,y)) := by
  let x₀ := suffixPhysicalCentre b o (C.descend P)
  let y₀ := suffixPhysicalCentre b o (C.descend Q)
  let r := ((2:ℝ)^a)⁻¹
  have hr : 0<r := by positivity
  have hr1 : r≤1 := (inv_le_one₀ (by positivity : 0<(2:ℝ)^a)).mpr (one_le_pow₀ (by norm_num))
  let κ : ℝ×ℝ×E×E := (e,(r/e,e⁻¹ • x₀,r⁻¹ • (y₀-x₀)))
  have hκ₁ : κ.1=e := rfl
  have hκ₂ : 0<κ.2.1 := div_pos hr he
  have hx₀ : x₀∈SuffixParent b o C P := suffixPhysicalCentre_mem b o _
  have hy₀ : y₀∈SuffixParent b o C Q := suffixPhysicalCentre_mem b o _
  have hxRoot : x₀∈closedBall (0:E) (e/160) := hroot (C.descend_subset P hx₀)
  have hyRoot : y₀∈closedBall (0:E) (e/160) := hroot (C.descend_subset Q hy₀)
  have hnₓ : ‖x₀‖≤e/160 := by simpa [mem_closedBall,dist_zero_right] using hxRoot
  have hnᵧ : ‖y₀‖≤e/160 := by simpa [mem_closedBall,dist_zero_right] using hyRoot
  have hsep' : sep*r≤dist y₀ x₀ := by
    simpa [r,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast] using hsepPQ x₀ hx₀ y₀ hy₀
  have hmax' : dist y₀ x₀≤Bmax*r := by
    simpa [r,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast] using hmaxPQ x₀ hx₀ y₀ hy₀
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
  have hscale : (κ.1*κ.2.1)⁻¹=(2:ℝ)^a := by
    change (e*(r/e))⁻¹=_
    rw [mul_div_cancel₀ _ he.ne',show r=((2:ℝ)^a)⁻¹ from rfl,inv_inv]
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
  have hPsub : F.symm '' SuffixParent b o C P⊆closedBall (0:E) Rloc := by
    rintro u ⟨x,hx,rfl⟩
    rw [hinv,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm]
    have hh := suffixPhysicalCube_diam b o (C.descend P) hx hx₀
    rw [FrostmanCube.descend_side,hP,div_eq_mul_inv] at hh
    exact ((mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)).trans_eq (by dsimp [r];field_simp)).trans hRloc
  have hQsub : G.symm '' SuffixParent b o C Q⊆closedBall (0:E) Rloc := by
    rintro v ⟨y,hy,rfl⟩
    rw [hinv',mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm]
    have hh := suffixPhysicalCube_diam b o (C.descend Q) hy hy₀
    rw [FrostmanCube.descend_side,hQ,div_eq_mul_inv] at hh
    exact ((mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)).trans_eq (by dsimp [r];field_simp)).trans hRloc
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
