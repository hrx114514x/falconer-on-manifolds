import Falconer.ActualLiteralNamedNearReached
import Falconer.ActualLiteralNamedFarRetained
import Falconer.ActualShellNamedNearOccupied
import Falconer.ActualLiteralCanonicalSupport

open Set MeasureTheory Metric
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- Actual near rule. Its chosen angular child has the same original
phase, measures and spatial multipliers, with the reached masks removed
and the actual maximal angular energy. The only grid identification
input is equality with actual original dyadic descendants. -/
theorem actualLiteralRawNear_transfer_class_occupied
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (a₀ t₀ a b v i : ℕ) (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<b) (hb : b=actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
    (hbv : b≤v)
    (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    (hmb₁ : ∀ x, ‖m₁ x‖≤1) (hmb₂ : ∀ x, ‖m₂ x‖≤1) (hΦ : Measurable ctx.phase)
    (hM : 0<ctx.mass a) (hm : 0<ctx.mass b)
    {S : Set E} (hS : MeasurableSet S) (F G : E≃ᵐ E)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (c : ℝ)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(c,(w,x))∈U)
    (Kclass : Set E) (hKclass : MeasurableSet Kclass) (hclass : ∀ᵐ x ∂ctx.measure,x∈Kclass)
    (o₁ o₂ : E) {h : ℝ} (hh : 0<h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ)) (hne₁ : s₁.Nonempty) (hne₂ : s₂.Nonempty)
    (path₁ path₂ : (Fin d→ℤ)→List (Fin d→Bool))
    (R₀ I A₀ dstep loss₁ loss₂ : ℝ) (hR₀ : 0<R₀)
    (hscale : ((2:ℝ)^v/(2:ℝ)^a)^d=R₀^dstep*((2:ℝ)^v/(2:ℝ)^b)^d)
    (hratio : (ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a)=R₀^(-2*I))
    (hA₀ : A₀=I-dstep/2)
    (hcard₁ : (s₁.card:ℝ)≤R₀^(I+loss₁))
    (hcard₂ : (s₂.card:ℝ)≤R₀^(I+loss₂)) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P∩Kclass
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q∩Kclass
    let B₁ := ctx.angularSymbol a₀ t₀ a i m₁
    let B₂ := ctx.angularSymbol a₀ t₀ a i m₂
    let R := (2:ℝ)^v
    let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
    let C := fun (j : NearShellGridPair d) z => actualGraphChild Ψ c R
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o₁ h X j.1))
        (shellGraphCellMeasure S G ctx.measure (nearShellCell ctx.basis o₂ h Y j.2))
        (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S G B₂) z/
          ((ctx.mass b*ctx.mass b:ℝ):ℂ)
    ∀ (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
      (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,ctx.phase (w,x)=c*Ψ (c,(w,F x)))
      (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,ctx.phase (w,y)=c*Ψ (c,(w,G y)))
      (hs₁ : ctx.measure.restrict X=ctx.measure.restrict (⋃ j∈s₁,nearShellCell ctx.basis o₁ h X j))
      (hs₂ : ctx.measure.restrict Y=ctx.measure.restrict (⋃ j∈s₂,nearShellCell ctx.basis o₂ h Y j))
      (hp₁ : ∀ j∈s₁, (path₁ j).length=b ∧ (path₁ j).take a=P ∧
        nearShellCell ctx.basis o₁ h X j=SuffixParent ctx.basis ctx.origin ctx.cube (path₁ j)∩Kclass)
      (hp₂ : ∀ j∈s₂, (path₂ j).length=b ∧ (path₂ j).take a=Q ∧
        nearShellCell ctx.basis o₂ h Y j=SuffixParent ctx.basis ctx.origin ctx.cube (path₂ j)∩Kclass),
      ∃ j∈s₁×ˢs₂,
        let child := ActualLiteralNamedState.angular a₀ t₀ b v i (path₁ j.1) (path₂ j.2) m₁ m₂
        ActualLiteralNamedState.valid child ∧ (path₁ j.1).take a=P ∧ (path₂ j.2).take a=Q ∧
        ActualNamedStep ctx.profile ctx.q ctx.s N
          (ActualLiteralNamedState.frame (.angular a₀ t₀ a v i P Q m₁ m₂ : ActualLiteralNamedState E d))
          child.frame .near ∧
        ctx.angularEnergy a₀ t₀ a v i P Q m₁ m₂ ≤ ENNReal.ofReal
          ((((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R₀^(-2*A₀+loss₁+loss₂)*ctx.energy child+
          (R/(2:ℝ)^a)^d*((ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a))^2*
            ‖∫ z,farShellTerm ctx.basis o₁ o₂ h k s₁ s₂ (fun j=>C j z) ∂ρ‖) := by
  dsimp only
  intro hXS hYS hP₁ hP₂ hs₁ hs₂ hp₁ hp₂
  let X : Set E := SuffixParent ctx.basis ctx.origin ctx.cube P∩Kclass
  let Y : Set E := SuffixParent ctx.basis ctx.origin ctx.cube Q∩Kclass
  let R := (2:ℝ)^v
  let L := (R/(2:ℝ)^b)^d
  let B₁ := ctx.angularSymbol a₀ t₀ a i m₁
  let B₂ := ctx.angularSymbol a₀ t₀ a i m₂
  let B₁' := ctx.angularSymbol a₀ t₀ b i m₁
  let B₂' := ctx.angularSymbol a₀ t₀ b i m₂
  let C := fun (j : NearShellGridPair d) z => actualGraphChild Ψ c R
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o₁ h X j.1))
        (shellGraphCellMeasure S G ctx.measure (nearShellCell ctx.basis o₂ h Y j.2))
        (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S G B₂) z/
          ((ctx.mass b*ctx.mass b:ℝ):ℂ)
  let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
  let Echild := fun j : NearShellGridPair d=>ctx.energy (.angular a₀ t₀ b v i (path₁ j.1) (path₂ j.2) m₁ m₂)
  obtain ⟨j,hj,hmax⟩ := (s₁×ˢs₂).exists_max_image Echild (hne₁.product hne₂)
  have hreal : ∀ l ∈ s₁×ˢs₂, L*(∫ z,‖C l z‖^2 ∂ρ) ≤ Echild l := by
    intro l hl
    have hl' := Finset.mem_product.mp hl
    let X' := nearShellCell ctx.basis o₁ h X l.1
    let Y' := nearShellCell ctx.basis o₂ h Y l.2
    have hX' : MeasurableSet X' := nearShellCell_measurable _ _ hh ((suffixPhysicalCube_measurable _ _ _).inter hKclass) _
    have hY' : MeasurableSet Y' := nearShellCell_measurable _ _ hh ((suffixPhysicalCube_measurable _ _ _).inter hKclass) _
    have hXS' : ∀ x∈X',F x∈S := fun x hx=>hXS x hx.1
    have hYS' : ∀ x∈Y',G x∈S := fun x hx=>hYS x hx.1
    have hP₁' : ∀ w : DirectionSphere E, ∀ x∈X',ctx.phase (w,x)=c*Ψ (c,(w,F x)) := fun w x hx=>hP₁ w x hx.1
    have hP₂' : ∀ w : DirectionSphere E, ∀ x∈Y',ctx.phase (w,x)=c*Ψ (c,(w,G x)) := fun w x hx=>hP₂ w x hx.1
    have H := shellNamedH_eq_actualGraph_real hS F G ctx.measure ctx.measure X' Y' hX' hY' hXS' hYS'
      hU hΨ c (ctx.mass b) (ctx.mass b) hdom ctx.phase ctx.phase B₁ B₂ hΦ hΦ
      (ctx.angularSymbol_measurable a₀ t₀ a i m₁ hm₁) (ctx.angularSymbol_measurable a₀ t₀ a i m₂ hm₂)
      hP₁' hP₂' (ctx.angularSymbol_sphere_bound a₀ t₀ a i m₁ hmb₁)
      (ctx.angularSymbol_sphere_bound a₀ t₀ a i m₂ hmb₂) d (R:=R) (P:=(2:ℝ)^b) (by positivity) (by positivity)
    have H' := shellNamedH_eq_actualGraph_real hS F G ctx.measure ctx.measure X' Y' hX' hY' hXS' hYS'
      hU hΨ c (ctx.mass b) (ctx.mass b) hdom ctx.phase ctx.phase B₁' B₂' hΦ hΦ
      (ctx.angularSymbol_measurable a₀ t₀ b i m₁ hm₁) (ctx.angularSymbol_measurable a₀ t₀ b i m₂ hm₂)
      hP₁' hP₂' (ctx.angularSymbol_sphere_bound a₀ t₀ b i m₁ hmb₁)
      (ctx.angularSymbol_sphere_bound a₀ t₀ b i m₂ hmb₂) d (R:=R) (P:=(2:ℝ)^b) (by positivity) (by positivity)
    change shellNamedH ctx.measure ctx.measure X' Y' (ctx.mass b) (ctx.mass b) ctx.phase ctx.phase B₁ B₂ d ((2:ℝ)^b) R = ENNReal.ofReal (L*(∫ z,‖C l z‖^2 ∂ρ)) at H
    have hdrop := ctx.angularEnergy_reached a₀ t₀ a b v i hsplit.le (hbv.trans hv)
      (path₁ l.1) (path₂ l.2) (hp₁ _ hl'.1).1 (hp₂ _ hl'.2).1 m₁ m₂
    have hxe : X'=SuffixParent ctx.basis ctx.origin ctx.cube (path₁ l.1)∩Kclass := (hp₁ _ hl'.1).2.2
    have hye : Y'=SuffixParent ctx.basis ctx.origin ctx.cube (path₂ l.2)∩Kclass := (hp₂ _ hl'.2).2.2
    rw [shellNamedH_original_class_inter ctx.measure ctx.measure _ _ Kclass Kclass hclass hclass,←hxe,←hye] at hdrop
    rw [H] at hdrop
    have hfinite : ctx.angularEnergy a₀ t₀ b v i (path₁ l.1) (path₂ l.2) m₁ m₂ ≠ ⊤ := by
      unfold ActualLiteralNamedContext.angularEnergy
      rw [shellNamedH_original_class_inter ctx.measure ctx.measure _ _ Kclass Kclass hclass hclass,←hxe,←hye]
      exact H'.trans_ne ENNReal.ofReal_ne_top
    have H'' := ENNReal.toReal_mono hfinite hdrop
    rw [ENNReal.toReal_ofReal (by positivity)] at H''
    exact H''
  have hc : ∀ l∈s₁×ˢs₂, L*(∫ z,‖C l z‖^2 ∂ρ) ≤ 1*Echild j :=
    fun l hl=>(hreal l hl).trans (by simpa only [one_mul] using hmax l hl)
  have hj' := Finset.mem_product.mp hj
  refine ⟨j,hj,⟨(hp₁ _ hj'.1).1,(hp₂ _ hj'.2).1,hbv⟩,(hp₁ _ hj'.1).2.1,(hp₂ _ hj'.2).2.1,?_,?_⟩
  · subst b
    exact ActualNamedStep.near hwidth hv ha₀ hvt hslack hsplit
  · have H := shellNamedH_physical_near_occupied hS F G ctx.measure ctx.measure X Y
      ((suffixPhysicalCube_measurable _ _ _).inter hKclass) ((suffixPhysicalCube_measurable _ _ _).inter hKclass) hXS hYS
      hU hΨ c (ctx.mass a) (ctx.mass a) (ctx.mass b*ctx.mass b) hM hM (mul_pos hm hm) hdom
      ctx.phase ctx.phase B₁ B₂ hΦ hΦ
      (ctx.angularSymbol_measurable a₀ t₀ a i m₁ hm₁) (ctx.angularSymbol_measurable a₀ t₀ a i m₂ hm₂)
      hP₁ hP₂ (ctx.angularSymbol_sphere_bound a₀ t₀ a i m₁ hmb₁)
      (ctx.angularSymbol_sphere_bound a₀ t₀ a i m₂ hmb₂) d (R:=R) (P:=(2:ℝ)^a)
      (by positivity) (by positivity) ctx.basis o₁ o₂ hh k s₁ s₂ hs₁ hs₂ 1 (Echild j) L R₀ I A₀ dstep loss₁ loss₂
      zero_le_one (ctx.energy_nonneg _) (by positivity) hR₀ hscale hratio hA₀ hcard₁ hcard₂ hc
    unfold ActualLiteralNamedContext.angularEnergy
    rw [shellNamedH_original_class_inter ctx.measure ctx.measure _ _ Kclass Kclass hclass hclass]
    simpa only [mul_one] using H

end
end Falconer
