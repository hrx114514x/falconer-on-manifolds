import Falconer.ActualLiteralNamedNearProfile
import Falconer.ActualLiteralNamedFullSelectPair

open Set MeasureTheory Metric
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- The lifted angular near/far split produces a genuine global local
witness. Both inputs use the *same exact* original physical far
remainder with identical graph, masks, measure, grid and model
normalization; the selected near and far children carry their own
actual profile increments. This is the last local assembly step,
after the proven analytic near and finite far-band bounds. -/
theorem actualLiteralLiftedNearFar_witness
    (ctx : ActualLiteralNamedContext E d N) (good : ActualLiteralFullState E V d→Prop)
    (a₀ t₀ a v i b : ℕ) (P Q P' Q' : List (Fin d→Bool))
    (u₁ u₂ w₁ w₂ : ActualLiteralLiftedEndpoint E V)
    (hP : P.length=a) (hQ : Q.length=a) (hav : a≤v)
    (hP' : P'.length=b) (hQ' : Q'.length=b) (hbv : b≤v)
    (hx : good (.lifted a₀ t₀ a v i P Q u₁ u₂))
    (hy : good (.lifted a₀ t₀ b v i P' Q' w₁ w₂))
    (z : ActualLiteralAdmissible E V d good)
    (hnear : ActualNamedStep ctx.profile ctx.q ctx.s N
      (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u₁ u₂))
      (ActualLiteralFullState.frame (.lifted a₀ t₀ b v i P' Q' w₁ w₂)) .near)
    (hfar : ActualNamedStep ctx.profile ctx.q ctx.s N
      (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u₁ u₂)) z.val.frame .far)
    {S : Set E} (F G : E≃ᵐ E) (Ψ : ℝ×(E×E)→ℝ)
    (e m : ℝ) (o₁ o₂ : E) (h : ℝ) (k : ℕ) (s₁ s₂ : Finset (Fin d→ℤ))
    (C₁ C₂ : ℝ≥0∞) (R₀ loss₁ loss₂ lossPoly lossFar η err common expensive : ℝ)
    (hR₀ : 0<R₀) (hLossN : 0≤loss₁+loss₂+lossPoly) (hLossF : 0≤lossFar)
    (hη : 0≤η) (htwo : 2≤R₀^η) (herr : 0≤err)
    (hcostN : loss₁+loss₂+lossPoly+η≤common+expensive)
    (hcostF : lossFar+η≤common+expensive)
    (hpoly : (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*(actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal≤R₀^lossPoly) :
    let parent : ActualLiteralFullState E V d := .lifted a₀ t₀ a v i P Q u₁ u₂
    let child : ActualLiteralFullState E V d := .lifted a₀ t₀ b v i P' Q' w₁ w₂
    let x : ActualLiteralAdmissible E V d good := ⟨parent,⟨hP,hQ,hav⟩,hx⟩
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let R := (2:ℝ)^v
    let B₁ := u₁.symbol ctx a₀ t₀ a i
    let B₂ := u₂.symbol ctx a₀ t₀ a i
    let α := (volume : Measure E).toSphere
    let C := fun (j : NearShellGridPair d) z=>actualGraphChild Ψ e R
      (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o₁ h X j.1))
      (shellGraphCellMeasure S G ctx.measure (nearShellCell ctx.basis o₂ h Y j.2))
      (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S G B₂) z/(m:ℂ)
    let Far := (R/(2:ℝ)^a)^d*(m/(ctx.mass a*ctx.mass a))^2*
        ‖∫ z,farShellTerm ctx.basis o₁ o₂ h k s₁ s₂ (fun j=>C j z) ∂actualGraphParameterMeasure (α.prod α)‖
    let Near := (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R₀^(-2*(ctx.profile b-ctx.profile a)+loss₁+loss₂)*
        (actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal
    ∀ (hNear : shellNamedH ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a)
      ctx.phase ctx.phase B₁ B₂ d ((2:ℝ)^a) R ≤ ENNReal.ofReal (Near*ctx.fullEnergy child+Far))
      (hFar : Far≤R₀^(actualLiteralRawExponent ctx parent z.val .far lossFar)*ctx.fullEnergy z.val+err),
      Nonempty (ActualLiteralLocalWitness ctx good R₀ err common expensive x) := by
  dsimp only
  intro hNear hFar
  let x : ActualLiteralAdmissible E V d good := ⟨.lifted a₀ t₀ a v i P Q u₁ u₂,⟨hP,hQ,hav⟩,hx⟩
  let y : ActualLiteralAdmissible E V d good := ⟨.lifted a₀ t₀ b v i P' Q' w₁ w₂,⟨hP',hQ',hbv⟩,hy⟩
  let Near := (((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R₀^(-2*(ctx.profile b-ctx.profile a)+loss₁+loss₂)*
        (actualLiteralLiftedSplitCost u₁ u₂ C₁ C₂).toReal
  have hN0 : 0≤Near := by dsimp [Near]; positivity
  have hF0 : 0≤(R₀^(actualLiteralRawExponent ctx x.val z.val .far lossFar)*ctx.fullEnergy z.val+err) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hR₀.le _) (ctx.fullEnergy_nonneg _)) herr
  have hNear' := hNear.trans (ENNReal.ofReal_le_ofReal
    (add_le_add_left hFar (Near*ctx.fullEnergy y.val)))
  have HH := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNear'
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hN0 (ctx.fullEnergy_nonneg _)) hF0)] at HH
  have hNcoef : Near≤R₀^(actualLiteralRawExponent ctx x.val y.val .near (loss₁+loss₂+lossPoly)) :=
    actualLiteralNear_raw_coefficient ctx a₀ t₀ a b v i P Q P' Q' u₁ u₂ w₁ w₂ C₁ C₂ k hR₀ hpoly
  have hpay : ctx.fullEnergy x.val≤R₀^(actualLiteralRawExponent ctx x.val y.val .near (loss₁+loss₂+lossPoly))*ctx.fullEnergy y.val+
      R₀^(actualLiteralRawExponent ctx x.val z.val .far lossFar)*ctx.fullEnergy z.val+err := by
    calc
      _ ≤ Near*ctx.fullEnergy y.val+(R₀^(actualLiteralRawExponent ctx x.val z.val .far lossFar)*ctx.fullEnergy z.val+err) := HH
      _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hNcoef (ctx.fullEnergy_nonneg _)) _
  exact actualLiteralLocalWitness.select_pair ctx good R₀ err common expensive hR₀ x y z .near .far
    (loss₁+loss₂+lossPoly) lossFar η hLossN hLossF hη htwo hnear hfar hpay
    (fun h=>by cases h) (fun _=>hcostN) (fun h=>by cases h) (fun _=>hcostF)

end
end Falconer
