import Falconer.ActualNamedShellGraphParameter
import Falconer.ActualGraphShellEnergyBridge

open Set MeasureTheory Metric Filter
open scoped ENNReal InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The original cell restricted measure transported to normalized
parent coordinates and then to the same compact domain used by B. -/
def shellGraphCellMeasure (S : Set E) (F : E≃ᵐ E) (μ : Measure E) (X : Set E) : Measure S :=
  Measure.comap Subtype.val (Measure.map F (μ.restrict X))

def shellGraphCellSymbol (S : Set E) (F : E≃ᵐ E) (b : E×E→ℂ) :
    DirectionSphere E→S→ℂ :=
  fun w x => b (F.symm x,w)

theorem shellGraphCellMeasure_finite (S : Set E) (hS : MeasurableSet S)
    (F : E≃ᵐ E) (μ : Measure E) [IsFiniteMeasure μ] (X : Set E) :
    IsFiniteMeasure (shellGraphCellMeasure S F μ X) := by
  constructor
  rw [shellGraphCellMeasure,comap_subtype_coe_apply hS]
  exact measure_lt_top _ _

/-- No change in phase or symbol is permitted in passing from A's
positive normalized endpoint to B's original cell integral. -/
theorem shellGraphCell_endpoint_exact {S : Set E} (hS : MeasurableSet S)
    (F : E≃ᵐ E) (μ : Measure E) (X : Set E) (hX : MeasurableSet X)
    (hXS : ∀ x∈X, F x∈S)
    (Ψ : ℝ×(E×E)→ℝ) (a R M : ℝ)
    (Φ : E×E→ℝ) (b : E×E→ℂ)
    (hΦ : ∀ w : DirectionSphere E, ∀ x∈X, Φ (w,x)=a*Ψ (a,(w,F x)))
    (q : DirectionSphere E) (t : ℝ) :
    nearShellTransform μ X M
      (fun z : (ℝ×DirectionSphere E)×E => z.1.1*Φ (z.1.2,z.2))
      (fun z : (ℝ×DirectionSphere E)×E => b (z.2,z.1.2)) (R*t,q) =
    (M:ℂ)⁻¹ * (∫ x, actualGraphEndpoint Ψ a R (shellGraphCellSymbol S F b) q t x
      ∂shellGraphCellMeasure S F μ X) := by
  unfold nearShellTransform
  apply congrArg (fun z => (M:ℂ)⁻¹*z)
  let g : E→ℂ := fun x => Complex.exp ((((R*t*(a*Ψ (a,(q,x))):ℝ):ℂ)*Complex.I)) *
    b (F.symm x,q)
  change _ = ∫ x:S, g x ∂Measure.comap Subtype.val (Measure.map F (μ.restrict X))
  rw [integral_subtype_comap hS,F.restrict_map,Measure.restrict_restrict (F.measurable hS),
    show (F ⁻¹' S) ∩ X = X from inter_eq_right.mpr hXS,F.measurableEmbedding.integral_map]
  apply setIntegral_congr_fun hX
  intro x hx
  change Complex.exp ((((R*t*Φ (q,x):ℝ):ℂ)*Complex.I))*b (x,q) = g (F x)
  simp [g,hΦ q x hx]

/-- A's exact named angular H is B's positive parameter measure
energy of the same transported endpoint measures and symbols. No
new model normalization or angular distribution is introduced. -/
theorem shellNamedH_eq_actualGraphChild {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X, F x∈S) (hYS : ∀ y∈Y,G y∈S)
    (Ψ : ℝ×(E×E)→ℝ) (a M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X, Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y, Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    (d : ℕ) {R P : ℝ} (hR : 0<R) (hP : 0<P) :
    let α := (volume : Measure E).toSphere
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      ENNReal.ofReal ((R/P)^d) *
      (∫⁻ z, ‖actualGraphChild Ψ a R (shellGraphCellMeasure S F μ X) (shellGraphCellMeasure S G ν Y)
        (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z / ((M₁*M₂:ℝ):ℂ)‖ₑ^2
        ∂actualGraphParameterMeasure (α.prod α)) := by
  dsimp only
  rw [shellNamedH_eq_graph_parameter μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ d hR hP]
  congr 1
  apply lintegral_congr
  intro z
  rw [shellGraphCell_endpoint_exact hS F μ X hX hXS Ψ a R M₁ Φ₁ b₁ hP₁ z.1.1 z.2,
    shellGraphCell_endpoint_exact hS G ν Y hY hYS Ψ a R M₂ Φ₂ b₂ hP₂ z.1.2 z.2,
    ←mul_pow,←enorm_mul]
  congr 2
  unfold actualGraphChild
  push_cast
  rw [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Falconer
