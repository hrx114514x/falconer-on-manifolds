import Falconer.ActualShellNamedHighDirect
import Falconer.ActualBCanonicalGridAssembly

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Pull a true normalized graph child back to its original parent
coordinates before changing model mass. Restriction commutes exactly
with affine transport and subtype measure. -/
def shellGraphOriginalChild (S : Set E) (F : E≃ᵐ E) (X : Set E) (A : Set S) : Set E :=
  X∩F ⁻¹' (((↑):S→E) '' A)

theorem shellGraphOriginalChild_measurable {S : Set E} (hS : MeasurableSet S)
    (F : E≃ᵐ E) {X : Set E} (hX : MeasurableSet X) {A : Set S} (hA : MeasurableSet A) :
    MeasurableSet (shellGraphOriginalChild S F X A) :=
  hX.inter (F.measurable (MeasurableSet.subtype_image hS hA))

theorem shellGraphCellMeasure_restrict_original {S : Set E} (hS : MeasurableSet S)
    (F : E≃ᵐ E) (μ : Measure E) (X : Set E) {A : Set S} (hA : MeasurableSet A) :
    (shellGraphCellMeasure S F μ X).restrict A =
      shellGraphCellMeasure S F μ (shellGraphOriginalChild S F X A) := by
  unfold shellGraphCellMeasure shellGraphOriginalChild
  rw [(MeasurableEmbedding.subtype_coe hS).restrict_comap,F.restrict_map,
    Measure.restrict_restrict (F.measurable (MeasurableSet.subtype_image hS hA)),inter_comm]

/-- The original parent restriction itself is carried by its
true normalized parent set. No original class mass is conditioned. -/
def shellGraphNormalizedParent (S : Set E) (F : E≃ᵐ E) (X : Set E) : Set S :=
  {z | F.symm (z:E)∈X}

theorem shellGraphNormalizedParent_measurable {S : Set E}
    (F : E≃ᵐ E) {X : Set E} (hX : MeasurableSet X) :
    MeasurableSet (shellGraphNormalizedParent S F X) :=
  (F.symm.measurable.comp measurable_subtype_coe) hX

theorem shellGraphOriginalChild_parent {S : Set E} (F : E≃ᵐ E) (X : Set E)
    (hXS : ∀ x∈X,F x∈S) :
    shellGraphOriginalChild S F X (shellGraphNormalizedParent S F X)=X := by
  apply inter_eq_left.mpr
  intro x hx
  exact ⟨⟨F x,hXS x hx⟩,by change F.symm (F x)∈X; simpa using hx,rfl⟩

theorem shellGraphCellMeasure_parent_restrict {S : Set E} (hS : MeasurableSet S)
    (F : E≃ᵐ E) (μ : Measure E) {X : Set E} (hX : MeasurableSet X)
    (hXS : ∀ x∈X,F x∈S) :
    (shellGraphCellMeasure S F μ X).restrict (shellGraphNormalizedParent S F X) =
      shellGraphCellMeasure S F μ X := by
  rw [shellGraphCellMeasure_restrict_original hS F μ X (shellGraphNormalizedParent_measurable F hX),
    shellGraphOriginalChild_parent F X hXS]

/-- The mass of the transported normalized parent is exactly the
original restriction's mass, not a second normalization. -/
theorem shellGraphCellMeasure_parent_mass {S : Set E} (hS : MeasurableSet S)
    (F : E≃ᵐ E) (μ : Measure E) {X : Set E} (hX : MeasurableSet X)
    (hXS : ∀ x∈X,F x∈S) :
    (shellGraphCellMeasure S F μ X).real (shellGraphNormalizedParent S F X)=μ.real X := by
  have he : (shellGraphCellMeasure S F μ X) (shellGraphNormalizedParent S F X)=μ X := by
    rw [←Measure.restrict_apply_univ,shellGraphCellMeasure_parent_restrict hS F μ hX hXS,
      shellGraphCellMeasure,comap_subtype_coe_apply hS,Set.image_univ,Subtype.range_coe,
      Measure.map_apply F.measurable hS, Measure.restrict_apply (F.measurable hS)]
    rw [show F ⁻¹' S∩X=X from inter_eq_right.mpr hXS]
  rw [Measure.real_def,Measure.real_def,he]

/-- A genuine positive child H computed in original coordinates
equals the actual graph integral on that child, with its own model
normalization. The parent phase and symbols have not changed. -/
theorem shellNamedH_original_graph_child_real {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXS : ∀ x∈X,F x∈S) (hYS : ∀ y∈Y,G y∈S)
    (A B : Set S) (hA : MeasurableSet A) (hB : MeasurableSet B)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a m₁ m₂ : ℝ) (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X,Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y,Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    (d : ℕ) {R P : ℝ} (hR : 0<R) (hP : 0<P) :
    shellNamedH μ ν (shellGraphOriginalChild S F X A) (shellGraphOriginalChild S G Y B)
      m₁ m₂ Φ₁ Φ₂ b₁ b₂ d P R =
      ENNReal.ofReal (((R/P)^d) *
        (∫ z, ‖actualGraphChild Ψ a R
          ((shellGraphCellMeasure S F μ X).restrict A) ((shellGraphCellMeasure S G ν Y).restrict B)
          (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) z/((m₁*m₂:ℝ):ℂ)‖^2
          ∂actualGraphParameterMeasure (((volume:Measure E).toSphere).prod ((volume:Measure E).toSphere)))) := by
  rw [shellGraphCellMeasure_restrict_original hS F μ X hA,shellGraphCellMeasure_restrict_original hS G ν Y hB]
  exact shellNamedH_eq_actualGraph_real hS F G μ ν _ _
    (shellGraphOriginalChild_measurable hS F hX hA) (shellGraphOriginalChild_measurable hS G hY hB)
    (fun x hx=>hXS x hx.1) (fun y hy=>hYS y hy.1) hU hΨ a m₁ m₂ hdom
    Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ (fun w x hx=>hP₁ w x hx.1) (fun w y hy=>hP₂ w y hy.1)
    hB₁ hB₂ d hR hP

end
end Falconer
