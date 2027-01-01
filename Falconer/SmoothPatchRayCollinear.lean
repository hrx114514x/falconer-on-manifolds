import Falconer.MetricLogRayShift
import Falconer.SmoothPatchTwoPointCaps

/-! Use the longer of two positive metric radii to stay within the same
signed-ray collar. The backwards logarithm gives the antipodal center
without a separate parallel-transport, frame or speed-conservation
assumption. -/
open Set
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The same local log gives both the shifted and backwards logarithm.
This includes b=a, when the shifted log is zero and no normalization of
that intermediate log is needed. -/
theorem smoothPatch_rayLog_collinear
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (S T : Set (E × E)) (Exp Log : E × E → E)
    (hRay : ∀ p ∈ S, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (hExp : ∀ p ∈ S, (Ray (1,p)).1 = Exp p)
    (hLog : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (y u : E) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let h := max a b
    let p := (y,h • u)
    let α := a/h
    let β := b/h
    p ∈ S → scaleSprayVelocity α p ∈ S → scaleSprayVelocity β p ∈ S →
    scaleSprayVelocity (β-α) (Ray (α,p)) ∈ S →
    scaleSprayVelocity (-α) (Ray (α,p)) ∈ S →
    let x := Exp (y,a • u)
    let z := Exp (y,b • u)
    (x,z) ∈ T ∧ (x,y) ∈ T ∧ Log (x,z) = ((a-b)/a) • Log (x,y) := by
  dsimp only
  let h := max a b
  let p := (y,h • u)
  let α := a/h
  let β := b/h
  intro hpS haS hbS hq hback
  change p ∈ S at hpS
  change scaleSprayVelocity α p ∈ S at haS
  change scaleSprayVelocity β p ∈ S at hbS
  change scaleSprayVelocity (β-α) (Ray (α,p)) ∈ S at hq
  change scaleSprayVelocity (-α) (Ray (α,p)) ∈ S at hback
  have hh : 0 < h := ha.trans_le (le_max_left _ _)
  have hα : 0 < α := div_pos ha hh
  have hβ : 0 < β := div_pos hb hh
  have hα1 : α ≤ 1 := (div_le_one hh).mpr (le_max_left _ _)
  have hβ1 : β ≤ 1 := (div_le_one hh).mpr (le_max_right _ _)
  have hαI : α ∈ Ioo (-2:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hβI : β ∈ Ioo (-2:ℝ) 2 := ⟨by linarith,by linarith⟩
  have hsα : scaleSprayVelocity α p = (y,a • u) := by
    simp only [scaleSprayVelocity,p,smul_smul,α]
    rw [div_mul_cancel₀ a hh.ne']
  have hsβ : scaleSprayVelocity β p = (y,b • u) := by
    simp only [scaleSprayVelocity,p,smul_smul,β]
    rw [div_mul_cancel₀ b hh.ne']
  have H := metricLog_same_exp_ray_shift hU hG hp Ray S T Exp Log hRay hExp hLog p hpS
    α β hαI hβI haS hbS hq hback
  dsimp only at H
  rw [hsα,hsβ] at H
  change (Exp (y,a • u), Exp (y,b • u)) ∈ T ∧
    Log (Exp (y,a • u),Exp (y,b • u)) = (β-α) • (Ray (α,p)).2 ∧
    (Exp (y,a • u),y) ∈ T ∧
    Log (Exp (y,a • u),y) = (-α) • (Ray (α,p)).2 at H
  refine ⟨H.1,H.2.2.1,?_⟩
  rw [H.2.1,H.2.2.2,smul_smul]
  congr 1
  dsimp only [α,β]
  field_simp
  ring

/-- Re-express the backward ray logarithm by its actual unit metric
direction. The coefficient has either sign and can be exactly zero. -/
theorem smoothPatch_rayMetricCollinear
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (S T : Set (E × E)) (Exp Log : E × E → E)
    (hRay : ∀ p ∈ S, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (hExp : ∀ p ∈ S, (Ray (1,p)).1 = Exp p)
    (hLog : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (x y x' : E)
    (hposA : 0 < coordinateMetricSpeed G y (Log (y,x)))
    (hposB : 0 < coordinateMetricSpeed G y (Log (y,x')))
    (hposD : 0 < coordinateMetricSpeed G x (Log (x,y)))
    (hinv : Exp (y,Log (y,x)) = x) :
    let a := coordinateMetricSpeed G y (Log (y,x))
    let b := coordinateMetricSpeed G y (Log (y,x'))
    let u := a⁻¹ • Log (y,x)
    let h := max a b
    let p := (y,h • u)
    let α := a/h
    let β := b/h
    p ∈ S → scaleSprayVelocity α p ∈ S → scaleSprayVelocity β p ∈ S →
    scaleSprayVelocity (β-α) (Ray (α,p)) ∈ S →
    scaleSprayVelocity (-α) (Ray (α,p)) ∈ S →
    let z := Exp (y,b • u)
    let d := coordinateMetricSpeed G x (Log (x,y))
    (x,z) ∈ T ∧ (x,y) ∈ T ∧
    Log (x,z) = (((a-b)/a)*d) • (d⁻¹ • Log (x,y)) := by
  dsimp only
  let a := coordinateMetricSpeed G y (Log (y,x))
  let b := coordinateMetricSpeed G y (Log (y,x'))
  let u := a⁻¹ • Log (y,x)
  let h := max a b
  let p := (y,h • u)
  let α := a/h
  let β := b/h
  let d := coordinateMetricSpeed G x (Log (x,y))
  intro hpS haS hbS hq hback
  have hcol := smoothPatch_rayLog_collinear hU hG hp Ray S T Exp Log hRay hExp hLog
    y u a b hposA hposB hpS haS hbS hq hback
  dsimp only at hcol
  have hxu : Exp (y,a • u) = x := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hposA.ne',one_smul,hinv]
  rw [hxu] at hcol
  refine ⟨hcol.1,hcol.2.1,?_⟩
  change Log (x,Exp (y,b • u)) = (((a-b)/a)*d) • (d⁻¹ • Log (x,y))
  rw [hcol.2.2,smul_smul,mul_assoc,mul_inv_cancel₀ hposD.ne',mul_one]

/-- Actual same-signed-ray collar version of the pointwise proximity
bound, with explicit local uniform bounds and source memberships.
No standalone signed-ray collinearity assumption remains. -/
theorem smoothPatch_twoPoint_sameCollar
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (Ray : ℝ × (E × E) → E × E) (S T : Set (E × E)) (Exp Log : E × E → E)
    (hRay : ∀ p ∈ S, Ray (0,p) = p ∧
      ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,p)).1 ∈ U ∧
        HasDerivAt (fun s => (Ray (s,p)).1) (Ray (t,p)).2 t ∧
        HasDerivAt (fun s => (Ray (s,p)).2)
          (-metricSprayCoefficient G (Ray (t,p)).1 (Ray (t,p)).2 (Ray (t,p)).2) t)
    (hExp : ∀ p ∈ S, (Ray (1,p)).1 = Exp p)
    (hLog : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (x y x' : E) (hxU : x ∈ U)
    (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    (hhi : ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (r L B C R : ℝ) (hx : 0 < dist x x') (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 < C)
    (hposA : 0 < coordinateMetricSpeed G y (Log (y,x)))
    (hposB : 0 < coordinateMetricSpeed G y (Log (y,x')))
    (hposD : 0 < coordinateMetricSpeed G x (Log (x,y)))
    (hbR : coordinateMetricSpeed G y (Log (y,x')) ≤ R)
    (hinv : Exp (y,Log (y,x)) = x)
    (hy' : Exp (y,Log (y,x')) = x')
    (hx0 : Exp (x,0) = x) (hix' : Exp (x,Log (x,x')) = x')
    (hExpX : dist (Exp (x,Log (x,x'))) (Exp (x,0)) ≤ C*‖Log (x,x')‖) :
    let a := coordinateMetricSpeed G y (Log (y,x))
    let b := coordinateMetricSpeed G y (Log (y,x'))
    let u := a⁻¹ • Log (y,x)
    let u' := b⁻¹ • Log (y,x')
    let h := max a b
    let p := (y,h • u)
    let α := a/h
    let β := b/h
    let z := Exp (y,b • u)
    let w := (coordinateMetricSpeed G x (Log (x,y)))⁻¹ • Log (x,y)
    p ∈ S → scaleSprayVelocity α p ∈ S → scaleSprayVelocity β p ∈ S →
    scaleSprayVelocity (β-α) (Ray (α,p)) ∈ S →
    scaleSprayVelocity (-α) (Ray (α,p)) ∈ S →
    ‖u-u'‖ ≤ r →
    dist z (Exp (y,b • u')) ≤ L*‖b • u-b • u'‖ →
    ‖Log (x,x')-Log (x,z)‖ ≤ B*dist x' z →
    ‖(coordinateMetricSpeed G x (Log (x,x')))⁻¹ • Log (x,x')-w‖ ≤
        ((1+M/m)*B*(L*R)/(m*C⁻¹))*r/dist x x' ∨
    ‖(coordinateMetricSpeed G x (Log (x,x')))⁻¹ • Log (x,x')-(-w)‖ ≤
        ((1+M/m)*B*(L*R)/(m*C⁻¹))*r/dist x x' := by
  dsimp only
  intro hpS haS hbS hq hback hdir hEY hLZ
  have hcol := smoothPatch_rayMetricCollinear hU hG hp Ray S T Exp Log hRay hExp hLog
    x y x' hposA hposB hposD hinv hpS haS hbS hq hback
  exact smoothPatch_twoPoint_metric_expLog G x x' y Exp Log (hp x hxU) (hsym x hxU)
    m M hm hM hlo hhi r L B C R _ hx hr hL hB hC hposA hposB hbR hposD
    hy' hx0 hix' hExpX hdir hEY hLZ hcol.2.2

end Falconer
