import Falconer.SmoothPatchDirectionActual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Measurable extension of the genuine angular direction, agreeing
exactly on its open off-diagonal collar and zero outside. No global
smoothness or arbitrary measurable choices of logarithms are assumed. -/
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Falconer
set_option linter.unusedSectionVars false
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def smoothPatchBorelDirection (G : E → E →L[ℝ] E) (Log : E × E → E)
    (T : Set (E × E)) : E × E → E := by
  classical
  exact (T ∩ {p : E × E | p.1 ≠ p.2}).piecewise
    (smoothPatchMetricDirection G Log) (fun _ => 0)

theorem smoothPatchBorelDirection_eq (G : E → E →L[ℝ] E) (Log : E × E → E)
    (T : Set (E × E)) (x y : E) (hxy : (x,y) ∈ T) (hne : x ≠ y) :
    smoothPatchBorelDirection G Log T (x,y) = smoothPatchMetricDirection G Log (x,y) := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ ⟨hxy,hne⟩

theorem smoothPatchBorelDirection_measurable
    {G : E → E →L[ℝ] E} {Exp Log : E × E → E} {T : Set (E × E)} {U : Set E}
    (hT : IsOpen T) (hG : ContDiffOn ℝ ∞ G U)
    (hLog : ContDiffOn ℝ ∞ Log T)
    (hbase : MapsTo Prod.fst T U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hRight : ∀ p ∈ T, Exp (p.1,Log p) = p.2)
    (hzero : ∀ p ∈ T, Exp (p.1,0) = p.1) :
    Measurable (smoothPatchBorelDirection G Log T) := by
  classical
  obtain ⟨ho,hc⟩ := smoothPatch_metricDirection_smooth_offdiag hT hG hLog hbase hp hRight hzero
  exact hc.continuousOn.measurable_piecewise continuous_const.continuousOn ho.measurableSet

end
end Falconer
