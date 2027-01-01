import Falconer.ActualLiteralPhysicalPtest
import Falconer.ActualLiteralBorelRoot

open Set Metric MeasureTheory
namespace Falconer
noncomputable section
set_option maxHeartbeats 50000
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

/-- A single positive physical A test within the fixed metric root,
independent of the later original measures. It witnesses
nonemptiness of the actual word-tag carrier through the complete
named high inequality. -/
theorem actualLiteral_positive_physical_test
    (e sep Rloc γ Bmax m : ℝ) (he:0<e) (he1:e≤1)
    (hsep:0<sep) (hR:0<Rloc) (hγ:0<γ) (hmargin:2*Rloc+γ≤sep)
    (hBmax:sep≤Bmax) (hm:0 < m) (pole:DirectionSphere E)
    (D:E×E→ℝ)
    (hmetric:∀ x∈closedBall (0:E) (e/80),∀ y∈closedBall (0:E) (e/80),m*dist x y≤D (x,y)) :
    ∃ p∈actualLiteralPhysicalPtest (actualLiteralHighPtest (E:=E) Rloc γ Bmax) e Rloc (closedBall (0:E) (e/80)),
      p.1=e ∧ 0<p.2.1 ∧
      (∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
        (shellCellFrame p (u,v)).2∈retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))) ∧
      0<actualLiteralBorelFrameDistance D (shellCellFrame p (0,0)) := by
  let z := sep • (pole:E)
  have hz : ‖z‖=sep := by
    dsimp [z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hsep,mem_sphere_zero_iff_norm.mp pole.property,mul_one]
  let lam0 := min (1:ℝ) ((1/80)/(sep+Rloc+1))
  have hlam0 : 0<lam0 := lt_min zero_lt_one (by positivity)
  have hlam01 : lam0≤1 := min_le_left _ _
  have hlam0B : lam0*(sep+Rloc)≤1/80 := by
    have H := (le_div_iff₀ (show 0<sep+Rloc+1 by positivity)).mp (min_le_right (1:ℝ) ((1/80)/(sep+Rloc+1)))
    change lam0*(sep+Rloc+1)≤1/80 at H
    nlinarith only [H,hlam0.le]
  let p : ℝ×ℝ×E×E := (e,(lam0,0,z))
  have hp : p∈actualLiteralHighPtest (E:=E) Rloc γ Bmax := by
    refine ⟨⟨he.le,he1⟩,⟨⟨hlam0.le,hlam01⟩,⟨?_,?_⟩⟩⟩
    · change (0:E)∈closedBall 0 (1/160)
      exact mem_closedBall_self (by norm_num)
    · change z∈closedBall (0:E) Bmax ∧ 2*Rloc+γ≤‖z‖
      rw [mem_closedBall,dist_zero_right,hz]
      exact ⟨hBmax,hmargin⟩
  let Z := closedBall (0:E) (e/80)
  let X := fun u:E=>e • (lam0 • u)
  let Y := fun v:E=>e • (lam0 • (z+v))
  have hgeom (u:E) (hu:u∈closedBall (0:E) Rloc) (v:E) (hv:v∈closedBall (0:E) Rloc) :
      X u∈Z ∧ Y v∈Z ∧ X u≠Y v := by
    have Hnu : ‖u‖≤Rloc := by simpa [mem_closedBall,dist_zero_right] using hu
    have Hnv : ‖v‖≤Rloc := by simpa [mem_closedBall,dist_zero_right] using hv
    refine ⟨?_,?_,?_⟩
    · dsimp [X,Z]
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos he,norm_smul,Real.norm_eq_abs,abs_of_pos hlam0]
      exact (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (show ‖u‖≤sep+Rloc by linarith) hlam0.le).trans hlam0B) he.le).trans_eq (by ring)
    · dsimp [Y,Z]
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos he,norm_smul,Real.norm_eq_abs,abs_of_pos hlam0]
      have H := norm_add_le z v
      rw [hz] at H
      exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (H.trans (add_le_add_left Hnv sep)) hlam0.le).trans hlam0B) he.le).trans_eq (by ring)
    · intro hEq
      dsimp [X,Y] at hEq
      rw [smul_smul,smul_smul] at hEq
      have H := congrArg (fun x:E=>(e*lam0)⁻¹ • x) hEq
      simp only [smul_smul,inv_mul_cancel₀ (mul_pos he hlam0).ne',one_smul] at H
      have hzEq : z=u-v := by rw [H]; abel
      have H := norm_sub_le u v
      rw [←hzEq,hz] at H
      linarith only [H,hmargin,hγ,Hnu,Hnv]
  have hPhysical : p∈actualLiteralPhysicalPtest (actualLiteralHighPtest (E:=E) Rloc γ Bmax) e Rloc Z := by
    refine ⟨hp,rfl,?_⟩
    intro u hu v hv
    simpa only [p,zero_add,X,Y] using hgeom u hu v hv
  have hframe (u v:E) : shellCellFrame p (u,v)=smoothPatchPhysicalMorseParameter e (X u,Y v) := by
    simpa only [p,zero_add,X,Y] using smoothPatch_shellCellFrame_eq_physical p u v he hlam0
  refine ⟨p,hPhysical,rfl,hlam0,?_,?_⟩
  · intro u hu v hv
    obtain ⟨hx,hy,hne⟩ := hgeom u hu v hv
    rw [hframe]
    exact smoothPatchPhysicalMorseParameter_mem e he (1/80) (X u) (Y v)
      (by simpa only [Z,show e*(1/80:ℝ)=e/80 by ring] using hx)
      (by simpa only [Z,show e*(1/80:ℝ)=e/80 by ring] using hy) hne
  · have hzero : (0:E)∈closedBall 0 Rloc := mem_closedBall_self hR.le
    obtain ⟨hx,hy,hne⟩ := hgeom 0 hzero 0 hzero
    rw [hframe,actualLiteralBorelFrameDistance_canonical D e he _ _ hne]
    exact (mul_pos hm (dist_pos.mpr hne)).trans_le (hmetric _ hx _ hy)

end
end Falconer
