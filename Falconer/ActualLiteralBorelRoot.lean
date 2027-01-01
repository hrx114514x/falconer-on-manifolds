import Falconer.ActualSuffixTestMeasurability
import Falconer.ActualAffineIntrinsicInversePartition
open Set MeasureTheory Metric ChartedSpace
open scoped Manifold
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Total Borel sphere representative of the genuine actual root:
outside the normalized off-diagonal collar choose the fixed pole.
Every original off-diagonal point keeps its exact stationary root. -/
def actualLiteralBorelRoot (e:ℝ) (w₀:FixedFrameMorseParameter E→E)
    (pole:DirectionSphere E) (z:E×E) : DirectionSphere E :=
  if h:‖w₀ (smoothPatchPhysicalMorseParameter e z)‖=1 then
    ⟨w₀ (smoothPatchPhysicalMorseParameter e z),by simpa [mem_sphere,dist_zero_right] using h⟩
  else pole

theorem actualLiteralBorelRoot_coe (e:ℝ) (w₀:FixedFrameMorseParameter E→E)
    (pole:DirectionSphere E) (z:E×E) (h:‖w₀ (smoothPatchPhysicalMorseParameter e z)‖=1) :
    (actualLiteralBorelRoot e w₀ pole z:E)=w₀ (smoothPatchPhysicalMorseParameter e z) := by
  simp [actualLiteralBorelRoot,h]

theorem actualLiteralBorelRoot_measurable (e:ℝ) (w₀:FixedFrameMorseParameter E→E)
    (hw₀:Measurable w₀) (pole:DirectionSphere E) :
    Measurable (actualLiteralBorelRoot e w₀ pole) := by
  have hw:Measurable (fun z:E×E=>w₀ (smoothPatchPhysicalMorseParameter e z)) :=
    hw₀.comp (smoothPatchPhysicalMorseParameter_measurable e)
  have hs:MeasurableSet {z:E×E | ‖w₀ (smoothPatchPhysicalMorseParameter e z)‖=1} :=
    measurableSet_eq_fun hw.norm measurable_const
  have hcoe:(fun z:E×E=>(actualLiteralBorelRoot e w₀ pole z:E))=
      {z:E×E | ‖w₀ (smoothPatchPhysicalMorseParameter e z)‖=1}.piecewise
        (fun z:E×E=>w₀ (smoothPatchPhysicalMorseParameter e z)) (fun _=> (pole:E)) := by
    funext z
    by_cases hz:‖w₀ (smoothPatchPhysicalMorseParameter e z)‖=1
    · simp [actualLiteralBorelRoot,hz,Set.piecewise]
    · simp [actualLiteralBorelRoot,hz,Set.piecewise]
  have hm:Measurable (fun z:E×E=>(actualLiteralBorelRoot e w₀ pole z:E)) := by
    rw [hcoe]
    exact hw.piecewise hs measurable_const
  exact hm.subtype_mk

/-- The Borel physical distance representative on normalized
parameters is simply the actual physical distance at its endpoints. -/
def actualLiteralBorelFrameDistance (D:E×E→ℝ) (p:FixedFrameMorseParameter E) : ℝ :=
  D (p.1 • p.2.1,p.1 • (p.2.1+p.2.2.1 • p.2.2.2))

theorem actualLiteralBorelFrameDistance_measurable (D:E×E→ℝ) (hD:Measurable D) :
    Measurable (actualLiteralBorelFrameDistance D) := by
  unfold actualLiteralBorelFrameDistance
  fun_prop

theorem actualLiteralBorelFrameDistance_canonical (D:E×E→ℝ) (e:ℝ) (he:0<e)
    (x y:E) (hxy:x≠y) :
    actualLiteralBorelFrameDistance D (smoothPatchPhysicalMorseParameter e (x,y))=D (x,y) := by
  obtain ⟨h₁,_,_,h₂,h₃⟩:=smoothPatchPhysicalMorseParameter_endpoints e he x y hxy
  unfold actualLiteralBorelFrameDistance
  rw [h₁,h₂,h₃]

end
end Falconer
