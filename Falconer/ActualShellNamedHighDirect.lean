import Falconer.ActualNamedShellGraphChild
import Falconer.ActualGraphChildExactSplit
import Falconer.ActualGraphModelNormalization

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem shellGraphCellSymbol_measurable (S : Set E) (F : E≃ᵐ E) (b : E×E→ℂ) (hb : Measurable b) :
    Measurable (fun z : DirectionSphere E×S => shellGraphCellSymbol S F b z.1 z.2) := by
  exact hb.comp ((F.symm.measurable.comp (measurable_subtype_coe.comp measurable_snd)).prodMk
    (measurable_subtype_coe.comp measurable_fst))

/-- Named H equals the actual graph's real quadratic energy, including
all affine transport and the original model masses. The graph
measure is the exact positive radial-shell/both-sphere measure. -/
theorem shellNamedH_eq_actualGraph_real {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a M₁ M₂ : ℝ) (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (d : ℕ) {R P : ℝ} (hR : 0<R) (hP : 0<P) :
    let α := (volume : Measure E).toSphere
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      ENNReal.ofReal (((R/P)^d) *
        (∫ z, ‖actualGraphChild Ψ a R
          (shellGraphCellMeasure S F μ X) (shellGraphCellMeasure S G ν Y)
          (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/((M₁*M₂:ℝ):ℂ)‖^2
          ∂actualGraphParameterMeasure (α.prod α))) := by
  dsimp only
  letI := shellGraphCellMeasure_finite S hS F μ X
  letI := shellGraphCellMeasure_finite S hS G ν Y
  rw [shellNamedH_eq_actualGraphChild hS F G μ ν X Y hX hY hXS hYS Ψ a M₁ M₂
    Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hP₁ hP₂ d hR hP,
    actualGraphChild_energy_ofReal hU hΨ a R M₁ M₂ hdom _ _ _ _
      (shellGraphCellSymbol_measurable S F b₁ hb₁) (shellGraphCellSymbol_measurable S G b₂ hb₂)
      (fun q x => hB₁ (F.symm x) q) (fun q x => hB₂ (G.symm x) q),
    ← ENNReal.ofReal_mul (by positivity)]

/-- Named angular rule on any original parent pair, including
coincident cells. The actual B estimate is given in its
actual-parent-mass convention; the exact model ratio is absorbed
only in the residual. This is the direct rule and the angular part
of high frequency. -/
theorem shellNamedH_high_direct_actual {S : Set E} {I : Type} (s : Finset I)
    (hS : MeasurableSet S) (F G : E≃ᵐ E) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a M₁ M₂ : ℝ) (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (d : ℕ) {R P P' : ℝ} (hR : 0<R) (hP : 0<P) (hP' : 0<P')
    (μc νc : I→Measure S) (f g : I→DirectionSphere E→S→ℂ)
    {A m m' coeff H err K : ℝ}
    (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hA : 0<A) (hm : 0 < m) (hm' : 0 < m')
    (hcoeff : 0≤coeff) (hH : 0≤H) (herr : 0≤err) (hK : 0≤K)
    (hratio : A/(M₁*M₂)=m'/m) (hKrat : A/(M₁*M₂)≤K)
    (hChild : ∀ i∈s,
      ((R/P')^d)*(∫ z, ‖actualGraphChild Ψ a R (μc i) (νc i) (f i) (g i) z/(m:ℂ)‖^2
        ∂actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)))≤H)
    (hB : ∀ B≥(0:ℝ), (∀ i∈s,
      ((R/P')^d)*(∫ z, ‖actualGraphChild Ψ a R (μc i) (νc i) (f i) (g i) z/(m':ℂ)‖^2
        ∂actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere)))≤B) →
      ((R/P)^d)*(∫ z, ‖actualGraphChild Ψ a R
        (shellGraphCellMeasure S F μ X) (shellGraphCellMeasure S G ν Y)
        (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/(A:ℂ)‖^2
        ∂actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))) ≤ coeff*B+err) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R ≤ ENNReal.ofReal (coeff*H+K^2*err) := by
  rw [shellNamedH_eq_actualGraph_real hS F G μ ν X Y hX hY hXS hYS hU hΨ a M₁ M₂ hdom
    Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hP₁ hP₂ hB₁ hB₂ d hR hP]
  exact ENNReal.ofReal_le_ofReal (actualGraph_high_direct_model_transfer s Ψ a R
    (shellGraphCellMeasure S F μ X) (shellGraphCellMeasure S G ν Y)
    (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂)
    μc νc f g _ (mul_pos hM₁ hM₂) hA hm hm' (by positivity) (by positivity)
    hcoeff hH herr hK hratio hKrat hChild hB)
end
end Falconer
