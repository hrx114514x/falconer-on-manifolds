import Falconer.ActualNamedFarNormalize
import Falconer.ActualNamedFarGrouping

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- The literal original spatial support of the named far contribution,
before separating its actual internal-distance bands. -/
def actualNamedFarFineUnion (b : OrthonormalBasis (Fin d) ℝ E)
    (o₁ o₂ : E) (h : ℝ) (k : ℕ) (X Y : Set E) (s₁ s₂ : Finset (Fin d→ℤ)) :
    Set ((E×E)×(E×E)) :=
  ⋃ z∈actualNamedFarFineQuads b o₁ o₂ h k s₁ s₂,actualNamedFarFineRect b o₁ o₂ h X Y z

/-- The exact integrated far term of the named angular state is bounded
by the absolute original physical internal kernel on its literal far
support, with the original parent normalization and no fine count loss. -/
theorem shellNamedFar_original_bound {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a R P m M₁ M₂ : ℝ) (hm : 0 < m) (hR : 0<R) (hP : 0<P)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0<h) (k : ℕ)
    (s₁ s₂ : Finset (Fin d→ℤ)) :
    let α := (volume : Measure E).toSphere
    let C := fun (i : NearShellGridPair d) z => actualGraphChild Ψ a R
      (shellGraphCellMeasure S F μ (nearShellCell b o₁ h X i.1))
      (shellGraphCellMeasure S G ν (nearShellCell b o₂ h Y i.2))
      (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/(m:ℂ)
    ENNReal.ofReal ((R/P)^d*(m/(M₁*M₂))^2*‖∫ z,farShellTerm b o₁ o₂ h k s₁ s₂ (fun i=>C i z)
      ∂actualGraphParameterMeasure (α.prod α)‖) ≤
      ENNReal.ofReal ((R/P)^d/(M₁*M₂)^2) *
      ∫⁻ p in actualNamedFarFineUnion b o₁ o₂ h k X Y s₁ s₂,
        ‖shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ R α α p‖ₑ ∂(μ.prod μ).prod (ν.prod ν) := by
  dsimp only
  rw [shellNamedFar_model_cancel hS F G μ ν X Y hU hΨ a R P m M₁ M₂ hm hM₁ hM₂ hdom b₁ b₂ hb₁ hb₂ hB₁ hB₂ b o₁ o₂ h k s₁ s₂,
    ENNReal.ofReal_mul (by positivity : 0≤(R/P)^d/(M₁*M₂)^2),ofReal_norm_eq_enorm]
  apply mul_le_mul_left'
  simp_rw [shellNamedFarRaw_originalIntegral hS F G μ ν X Y hX hY hXS hYS hU hΨ a R hdom
    Φ₁ Φ₂ b₁ b₂ hb₁ hb₂ hB₁ hB₂ hP₁ hP₂ b o₁ o₂ hh]
  exact actualNamedFar_fineGroup_bound b o₁ o₂ hh X Y hX hY μ ν _
    (actualNamedFarFineUnion b o₁ o₂ h k X Y s₁ s₂) _ (fun z hz p hp=>mem_iUnion₂.mpr ⟨z,hz,hp⟩)

end
end Falconer
