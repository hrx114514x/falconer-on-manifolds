import Falconer.PlateTransverseRows
import Falconer.PlateTransverseCount
import Falconer.RenPlaneNets
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The actual free block is the projection onto the first tangent
plane intersected with the orthogonal complement to the selected
unit tangent. Its dimension is exactly k-1. -/
open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

def plateActualFreeMap (V : Submodule ℝ E) (w : E) : E →L[ℝ] E :=
  plateOrthProj V - ((innerSL ℝ w).smulRight w).comp (plateOrthProj V)

theorem plateActualFreeMap_range (V : Submodule ℝ E) (w : E)
    (hw : ‖w‖ = 1) (hwV : w ∈ V) :
    LinearMap.range (plateActualFreeMap V w).toLinearMap = (ℝ ∙ w)ᗮ ⊓ V := by
  let P := plateOrthProj V
  have hp (x : E) : P x ∈ V := (V.orthogonalProjection x).property
  have hfix (x : E) (hx : x ∈ V) : P x = x := by
    change (V.orthogonalProjection x : E) = x
    exact Submodule.orthogonalProjection_eq_self_iff.mpr hx
  ext x
  simp only [LinearMap.mem_range, Submodule.mem_inf]
  constructor
  · rintro ⟨v,rfl⟩
    change (P v - ⟪w,P v⟫_ℝ • w) ∈ (ℝ ∙ w)ᗮ ∧ P v - ⟪w,P v⟫_ℝ • w ∈ V
    refine ⟨?_, V.sub_mem (hp _) (V.smul_mem _ hwV)⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hw]
    ring
  · rintro ⟨hx,hxV⟩
    refine ⟨x,?_⟩
    change P x - ⟪w,P x⟫_ℝ • w = x
    rw [hfix x hxV, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx, zero_smul,sub_zero]

theorem plateActualFreeMap_finrank (V : Submodule ℝ E) (w : E)
    (hw : ‖w‖ = 1) (hwV : w ∈ V) :
    Module.finrank ℝ (LinearMap.range (plateActualFreeMap V w).toLinearMap) =
      Module.finrank ℝ V - 1 := by
  rw [plateActualFreeMap_range V w hw hwV]
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have hle : (ℝ ∙ w) ≤ V := (Submodule.span_singleton_le_iff_mem w V).mpr hwV
  have hd := Submodule.finrank_add_inf_finrank_orthogonal hle
  rw [finrank_span_singleton hn] at hd
  omega

/-- A bounded actual free image is covered by a net in its genuine
range. Only that range dimension appears in the cardinal estimate.
Any inverse-image piece has the stated Frostman mass under the local
diameter implication already proved for frozen plate boxes. -/
theorem plateActualFreeCover_mass [MeasurableSpace E] [BorelSpace E]
    (V : Submodule ℝ E) (w : E) (hw : ‖w‖ = 1) (hwV : w ∈ V)
    (μ : Measure E) (S : Set E) {M r ρ H : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hrho : 0 ≤ ρ) (hH : 0 ≤ H)
    (hbound : ∀ y ∈ S, ‖plateActualFreeMap V w y‖ ≤ M)
    (hdiam : ∀ y ∈ S, ∀ z ∈ S,
      dist (plateActualFreeMap V w y) (plateActualFreeMap V w z) ≤ r → dist y z ≤ ρ)
    (hF : ∀ y, μ (closedBall y ρ) ≤ ENNReal.ofReal H) :
    μ S ≤ ENNReal.ofReal ((4*M/r+1)^(Module.finrank ℝ V - 1)) * ENNReal.ofReal H := by
  classical
  let Z := plateActualFreeMap V w
  let W := LinearMap.range Z.toLinearMap
  let g : E → W := fun y => ⟨Z y, ⟨y,rfl⟩⟩
  letI : MeasurableSpace W := borel W
  letI : BorelSpace W := ⟨rfl⟩
  let η : Measure W := (stdOrthonormalBasis ℝ W).toBasis.addHaar
  letI : η.IsAddHaarMeasure := inferInstance
  obtain ⟨F,hFcard,hcover⟩ := ren_bounded_test_net η (closedBall (0:W) M) M (r/2)
    hM (by positivity) subset_rfl
  let P := fun a : (closedBall (0:W) M) => S ∩ g ⁻¹' closedBall (a : W) (r/2)
  have hcov : S ⊆ ⋃ a ∈ F, P a := by
    intro y hy
    have hg : g y ∈ closedBall (0:W) M := by simpa [dist_eq_norm,g,Z] using hbound y hy
    obtain ⟨a,ha,hd⟩ := hcover ⟨g y,hg⟩
    exact mem_iUnion₂.mpr ⟨a,ha,hy,mem_closedBall.mpr hd⟩
  have hpm : ∀ a ∈ F, μ (P a) ≤ ENNReal.ofReal H := by
    intro a ha
    apply plate_diameter_measure_le μ (P a) hH _ hF
    intro y hy z hz
    apply hdiam y hy.1 z hz.1
    have h := dist_triangle (g y) (a : W) (g z)
    have hy' := mem_closedBall.mp hy.2
    have hz' := mem_closedBall.mp hz.2
    rw [dist_comm (g z)] at hz'
    change dist (g y) (g z) ≤ r
    linarith
  have hc : (F.card : ℝ) ≤ (4*M/r+1)^(Module.finrank ℝ V-1) := by
    rw [show Module.finrank ℝ V-1 = Module.finrank ℝ W by
      exact (plateActualFreeMap_finrank V w hw hwV).symm]
    convert hFcard using 1
    congr 1 <;> field_simp <;> ring
  calc
    μ S ≤ μ (⋃ a ∈ F,P a) := measure_mono hcov
    _ ≤ ∑ a ∈ F, μ (P a) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ F, ENNReal.ofReal H := Finset.sum_le_sum hpm
    _ = (F.card : ℝ≥0∞)*ENNReal.ofReal H := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_right' (by simpa using ENNReal.ofReal_le_ofReal hc) _


end
end Falconer
