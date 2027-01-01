import Falconer.ActualNamedShellPhysicalNearCells
import Falconer.ActualShellNamedHighDirect
import Falconer.ActualFarAngularInternalPairs

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators ComplexConjugate
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 250000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def shellGraphOriginalEmbedding (S X : Set E) (F : E≃ᵐ E)
    (hXS : ∀ x∈X,F x∈S) : X→S := fun x=>⟨F x,hXS x x.property⟩

theorem shellGraphOriginalEmbedding_measurableEmbedding
    (S X : Set E) (hS : MeasurableSet S) (hX : MeasurableSet X) (F : E≃ᵐ E)
    (hXS : ∀ x∈X,F x∈S) :
    MeasurableEmbedding (shellGraphOriginalEmbedding S X F hXS) := by
  let f := shellGraphOriginalEmbedding S X F hXS
  have he : MeasurableEmbedding (fun x : X => F x) :=
    F.measurableEmbedding.comp (MeasurableEmbedding.subtype_coe hX)
  refine ⟨?_,?_,?_⟩
  · intro x y h
    exact he.injective (congrArg Subtype.val h)
  · exact he.measurable.subtype_mk
  · intro T hT
    apply (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mp
    rw [← Set.image_comp]
    exact he.measurableSet_image.mpr hT

theorem shellGraphCellMeasure_original_map (S X : Set E) (hS : MeasurableSet S)
    (hX : MeasurableSet X) (F : E≃ᵐ E) (μ : Measure E)
    (hXS : ∀ x∈X,F x∈S) :
    shellGraphCellMeasure S F μ X =
      (μ.comap ((↑):X→E)).map (shellGraphOriginalEmbedding S X F hXS) := by
  let f := shellGraphOriginalEmbedding S X F hXS
  have hf := shellGraphOriginalEmbedding_measurableEmbedding S X hS hX F hXS
  let e : S→E := Subtype.val
  have he := MeasurableEmbedding.subtype_coe hS
  have H : (shellGraphCellMeasure S F μ X).map e = ((μ.comap ((↑):X→E)).map f).map e := by
    unfold shellGraphCellMeasure
    change (Measure.comap ((↑):S→E) (Measure.map F (μ.restrict X))).map ((↑):S→E) =
      ((μ.comap ((↑):X→E)).map f).map ((↑):S→E)
    rw [map_comap_subtype_coe hS,F.restrict_map,Measure.restrict_restrict (F.measurable hS),
      show (F ⁻¹' S)∩X=X from inter_eq_right.mpr hXS,Measure.map_map measurable_subtype_coe hf.measurable]
    change (μ.restrict X).map F = (μ.comap ((↑):X→E)).map (F ∘ ((↑):X→E))
    rw [← Measure.map_map F.measurable measurable_subtype_coe,map_comap_subtype_coe hX]
  have H' := congrArg (Measure.comap e) H
  rw [he.comap_map,he.comap_map] at H'
  exact H'

/-- The original ambient physical angular integral (source pair
order), retaining both original endpoint symbols. -/
def shellOriginalInternalAngular (Φ : E×E→ℝ) (b : E×E→ℂ) (R t : ℝ)
    (α : Measure (DirectionSphere E)) (p : E×E) : ℂ :=
  ∫ w, Complex.exp ((((R*t*(Φ (w,p.1)-Φ (w,p.2)):ℝ):ℂ)*Complex.I)) *
    b (p.1,w)*conj (b (p.2,w)) ∂α

def shellOriginalInternalKernel (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ) (R : ℝ)
    (α₁ α₂ : Measure (DirectionSphere E)) (p : (E×E)×(E×E)) : ℂ :=
  ∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
    (shellOriginalInternalAngular Φ₁ b₁ R t α₁ p.1 * shellOriginalInternalAngular Φ₂ b₂ R t α₂ p.2)

/-- Original physical pair laws after exact transport through the
same normalized graph domain. No original source measure is replaced
by an ambient reference density. -/
theorem actualGraphFourTransforms_original_internal_pairs {S : Set E} (hS : MeasurableSet S)
    (F G : E≃ᵐ E) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X X' Y Y' : Set E)
    (hX : MeasurableSet X) (hX' : MeasurableSet X') (hY : MeasurableSet Y) (hY' : MeasurableSet Y')
    (hXS : ∀ x∈X,F x∈S) (hX'S : ∀ x∈X',F x∈S)
    (hYS : ∀ y∈Y,G y∈S) (hY'S : ∀ y∈Y',G y∈S)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (a R : ℝ) (hdom : ∀ w∈sphere (0:E) 1, ∀ x∈S,(a,(w,x))∈U)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (hB₁ : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
    (hB₂ : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
    (hP₁ : ∀ w : DirectionSphere E, ∀ x∈X∪X',Φ₁ (w,x)=a*Ψ (a,(w,F x)))
    (hP₂ : ∀ w : DirectionSphere E, ∀ y∈Y∪Y',Φ₂ (w,y)=a*Ψ (a,(w,G y)))
    (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂] :
    actualGraphFourTransforms Ψ a R (α₁.prod α₂)
      (shellGraphCellMeasure S F μ X) (shellGraphCellMeasure S G ν Y)
      (shellGraphCellMeasure S F μ X') (shellGraphCellMeasure S G ν Y')
      (fun _=>1) (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂)
      (shellGraphCellSymbol S F b₁) (shellGraphCellSymbol S G b₂) =
      ∫ p, shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ R α₁ α₂ p
      ∂(((μ.restrict X).prod (μ.restrict X')).prod ((ν.restrict Y).prod (ν.restrict Y'))) := by
  let μX := shellGraphCellMeasure S F μ X
  let μX' := shellGraphCellMeasure S F μ X'
  let νY := shellGraphCellMeasure S G ν Y
  let νY' := shellGraphCellMeasure S G ν Y'
  letI : IsFiniteMeasure μX := shellGraphCellMeasure_finite S hS F μ X
  letI : IsFiniteMeasure μX' := shellGraphCellMeasure_finite S hS F μ X'
  letI : IsFiniteMeasure νY := shellGraphCellMeasure_finite S hS G ν Y
  letI : IsFiniteMeasure νY' := shellGraphCellMeasure_finite S hS G ν Y'
  let u := shellGraphCellSymbol S F b₁
  let v := shellGraphCellSymbol S G b₂
  have hu := shellGraphCellSymbol_measurable S F b₁ hb₁
  have hv := shellGraphCellSymbol_measurable S G b₂ hb₂
  have huB : ∀ q x, ‖u q x‖≤1 := fun q x => hB₁ (F.symm x) q
  have hvB : ∀ q x, ‖v q x‖≤1 := fun q x => hB₂ (G.symm x) q
  have h := actualGraphFourTransforms_radial_internal_pairs hU hΨ a R hdom α₁ α₂ μX νY μX' νY'
    (fun _=>1) (fun _=>1) u v u v measurable_const measurable_const hu hv hu hv
    (fun _=>by simp) (fun _=>by simp) huB hvB huB hvB
  simp only [one_mul] at h
  change actualGraphFourTransforms Ψ a R (α₁.prod α₂) μX νY μX' νY' (fun _=>1) u v u v = _
  rw [h]
  let eX := shellGraphOriginalEmbedding S X F hXS
  let eX' := shellGraphOriginalEmbedding S X' F hX'S
  let eY := shellGraphOriginalEmbedding S Y G hYS
  let eY' := shellGraphOriginalEmbedding S Y' G hY'S
  have heX := shellGraphOriginalEmbedding_measurableEmbedding S X hS hX F hXS
  have heX' := shellGraphOriginalEmbedding_measurableEmbedding S X' hS hX' F hX'S
  have heY := shellGraphOriginalEmbedding_measurableEmbedding S Y hS hY G hYS
  have heY' := shellGraphOriginalEmbedding_measurableEmbedding S Y' hS hY' G hY'S
  let mX := μ.comap ((↑):X→E)
  let mX' := μ.comap ((↑):X'→E)
  let nY := ν.comap ((↑):Y→E)
  let nY' := ν.comap ((↑):Y'→E)
  have heq : (μX.prod μX').prod (νY.prod νY') =
      ((mX.prod mX').prod (nY.prod nY')).map (Prod.map (Prod.map eX eX') (Prod.map eY eY')) := by
    rw [← Measure.map_prod_map _ _ (heX.measurable.prodMap heX'.measurable) (heY.measurable.prodMap heY'.measurable),
      ← Measure.map_prod_map _ _ heX.measurable heX'.measurable,
      ← Measure.map_prod_map _ _ heY.measurable heY'.measurable]
    rw [show mX.map eX=μX from (shellGraphCellMeasure_original_map S X hS hX F μ hXS).symm,
      show mX'.map eX'=μX' from (shellGraphCellMeasure_original_map S X' hS hX' F μ hX'S).symm,
      show nY.map eY=νY from (shellGraphCellMeasure_original_map S Y hS hY G ν hYS).symm,
      show nY'.map eY'=νY' from (shellGraphCellMeasure_original_map S Y' hS hY' G ν hY'S).symm]
  rw [heq,( (heX.prodMap heX').prodMap (heY.prodMap heY')).integral_map]
  let f := Prod.map (Prod.map ((↑):X→E) ((↑):X'→E)) (Prod.map ((↑):Y→E) ((↑):Y'→E))
  have hf : MeasurableEmbedding f := ((MeasurableEmbedding.subtype_coe hX).prodMap (MeasurableEmbedding.subtype_coe hX')).prodMap
    ((MeasurableEmbedding.subtype_coe hY).prodMap (MeasurableEmbedding.subtype_coe hY'))
  have hmap : ((mX.prod mX').prod (nY.prod nY')).map f =
       ((μ.restrict X).prod (μ.restrict X')).prod ((ν.restrict Y).prod (ν.restrict Y')) := by
    rw [← Measure.map_prod_map _ _ (measurable_subtype_coe.prodMap measurable_subtype_coe)
      (measurable_subtype_coe.prodMap measurable_subtype_coe),← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
      ← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe]
    exact congrArg₂ Measure.prod (congrArg₂ Measure.prod (map_comap_subtype_coe hX μ) (map_comap_subtype_coe hX' μ))
        (congrArg₂ Measure.prod (map_comap_subtype_coe hY ν) (map_comap_subtype_coe hY' ν))
  rw [← hmap,hf.integral_map]
  apply integral_congr_ae
  filter_upwards [] with p
  unfold shellOriginalInternalKernel
  apply intervalIntegral.integral_congr
  intro t ht
  change (graphShellBump t:ℂ)*((∫ w, actualGraphAngularPair Ψ a R t (fun _=>1) u u (eX p.1.1) (eX' p.1.2) w ∂α₁) *
      (∫ w, actualGraphAngularPair Ψ a R t (fun _=>1) v v (eY p.2.1) (eY' p.2.2) w ∂α₂)) =
    (graphShellBump t:ℂ)*(shellOriginalInternalAngular Φ₁ b₁ R t α₁ (p.1.1,p.1.2) *
      shellOriginalInternalAngular Φ₂ b₂ R t α₂ (p.2.1,p.2.2))
  apply congrArg (fun z : ℂ=>(graphShellBump t:ℂ)*z)
  apply congrArg₂ (·*·)
  · unfold shellOriginalInternalAngular
    apply integral_congr_ae
    filter_upwards [] with w
    have hp := hP₁ w p.1.1 (Or.inl p.1.1.property)
    have hp' := hP₁ w p.1.2 (Or.inr p.1.2.property)
    simp [actualGraphAngularPair,actualGraphPhysicalScalar,u,eX,eX',shellGraphOriginalEmbedding,
      shellGraphCellSymbol,f,hp,hp']
  · unfold shellOriginalInternalAngular
    apply integral_congr_ae
    filter_upwards [] with w
    have hp := hP₂ w p.2.1 (Or.inl p.2.1.property)
    have hp' := hP₂ w p.2.2 (Or.inr p.2.2.property)
    simp [actualGraphAngularPair,actualGraphPhysicalScalar,v,eY,eY',shellGraphOriginalEmbedding,
      shellGraphCellSymbol,f,hp,hp']

end
end Falconer
