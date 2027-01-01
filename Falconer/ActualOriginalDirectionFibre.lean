import Falconer.ActualSameAngleFamily
import Falconer.OriginalFibreDeletion
import Falconer.ActualOuterChargedGood

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Direction law of the actual original cap-good fibre, on the very
same common stationary angular sphere used by both outer masks.
No conditional normalization by the fibre or opposite class mass. -/
def originalSphereFibre (ν : Measure E) (G : Set (E×E))
    (w : E×E→DirectionSphere E) (x : E) : Measure (DirectionSphere E) :=
  OriginalFibreDeletion.directionLaw ν G w x

theorem originalSphereFibre_finite (ν : Measure E) [IsFiniteMeasure ν] (G : Set (E×E))
    (w : E×E→DirectionSphere E) (x : E) :
    IsFiniteMeasure (originalSphereFibre ν G w x) := by
  unfold originalSphereFibre OriginalFibreDeletion.directionLaw
  infer_instance

theorem originalSphereFibre_univ_le (ν : Measure E) [IsProbabilityMeasure ν] (G : Set (E×E))
    (w : E×E→DirectionSphere E) (hw : Measurable w) (x : E) :
    originalSphereFibre ν G w x univ≤1 := by
  unfold originalSphereFibre OriginalFibreDeletion.directionLaw
  have hcur : Measurable (fun y:E=>w (x,y)) := hw.comp measurable_prodMk_left
  rw [Measure.map_apply hcur MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ]
  simpa using measure_mono (μ:=ν) (subset_univ (OriginalFibreDeletion.fibre G x))

/-- Convert between the actual sphere law and ambient angle cap in the
radial bootstrap exactly, using induced metric on the unit sphere. -/
theorem originalSphereFibre_cap_eq
    (μ ν : Measure E) (G : Set (E×E)) (hG : MeasurableSet G)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (x : E) (u : DirectionSphere E) (r : ℝ) :
    originalSphereFibre ν G w x (closedBall u r)=
      radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E)) G
        (Sum.inl (x,(u:E))) r := by
  unfold originalSphereFibre OriginalFibreDeletion.directionLaw
  have hcur : Measurable (fun y:E=>w (x,y)) := hw.comp measurable_prodMk_left
  rw [Measure.map_apply hcur isClosed_closedBall.measurableSet,
    Measure.restrict_apply (hcur isClosed_closedBall.measurableSet)]
  unfold radialOriginalPinTest OriginalFibreDeletion.fibre
  congr 1
  ext y
  simp only [mem_inter_iff,mem_preimage,mem_closedBall,mem_setOf_eq]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₂,h₁⟩

theorem originalSphereFibre_reverse_cap_eq
    (μ ν : Measure E) (G : Set (E×E)) (hG : MeasurableSet G)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (y : E) (u : DirectionSphere E) (r : ℝ) :
    originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) y (closedBall u r)=
      radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E)) G
        (Sum.inr (y,(u:E))) r := by
  rw [originalSphereFibre_cap_eq ν μ (Prod.swap ⁻¹' G) (measurable_swap hG)
    (fun p=>w p.swap) (hw.comp measurable_swap)]
  rfl

/-- Simultaneous original first- and second-endpoint sphere cap laws
obtained from the true same-parameter finite-scale radial cap test. -/
theorem originalSphereFibre_two_sided_cap
    (μ ν : Measure E) (G : Set (E×E)) (hG : MeasurableSet G)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (N : ℕ) (τ σ : ℝ)
    (hcap : radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) G τ σ N) :
    (∀ x u r, radialDepthRadius N ≤ r → r ≤ 1 →
      originalSphereFibre ν G w x (closedBall u r)≤ENNReal.ofReal ((2:ℝ)^(σ*N)*r^τ)) ∧
    (∀ y u r, radialDepthRadius N ≤ r → r ≤ 1 →
      originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) y (closedBall u r)≤
        ENNReal.ofReal ((2:ℝ)^(σ*N)*r^τ)) := by
  constructor
  · intro x u r hr hr1
    rw [originalSphereFibre_cap_eq μ ν G hG w hw x u r]
    exact hcap _ _ hr hr1
  · intro y u r hr hr1
    rw [originalSphereFibre_reverse_cap_eq μ ν G hG w hw y u r]
    exact hcap _ _ hr hr1

/-- An actual original angular bad test mass directly bounds the
corresponding original fibre rejection; no restriction to the
opposite class is introduced here. -/
theorem originalSphereFibre_bad_eq
    (ν : Measure E) (G : Set (E×E)) (hG : MeasurableSet G)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (x : E)
    (good : Set (DirectionSphere E)) (hgood : MeasurableSet good) :
    ν {y | (x,y)∈G ∧ w (x,y)∉good}=originalSphereFibre ν G w x goodᶜ := by
  unfold originalSphereFibre OriginalFibreDeletion.directionLaw
  have hcur : Measurable (fun y:E=>w (x,y)) := hw.comp measurable_prodMk_left
  rw [Measure.map_apply hcur hgood.compl,
    Measure.restrict_apply (hcur hgood.compl)]
  congr 1
  ext y
  simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,OriginalFibreDeletion.fibre,mem_compl_iff]
  exact and_comm

end
end Falconer
