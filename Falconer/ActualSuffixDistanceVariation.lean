import Falconer.ActualSuffixPhysicalCellTaylor

open Set Metric
open scoped ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform genuine distance variation from the very same compact smooth
phase and its positive stationary maximizers. No external chart-distance
Lipschitz axiom and no differentiation of the stationary selector. -/
theorem actual_suffix_distance_variation
    (Φ : E×E→ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U)
    (hunit : ∀w : E, ‖w‖=1 → w∈O) (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU))
    (D : E×E→ℝ)
    (hmax : ∀ x∈Z, ∀ y∈Z, ∀ w:E, ‖w‖=1 → Φ (w,y)-Φ (w,x)≤D (x,y))
    (htouch : ∀ x∈Z, ∀ y∈Z, x≠y → ∃ w:E, ‖w‖=1 ∧ Φ (w,y)-Φ (w,x)=D (x,y)) :
    ∃ K>0, ∀ x∈Z, ∀ y∈Z, ∀ x'∈Z, ∀ y'∈Z,
      x≠y → x'≠y' →
      |D (x,y)-D (x',y')|≤K*(dist x x'+dist y y') := by
  let S := sphere (0:E) 1
  have hSO : S⊆O := fun w hw => hunit w (by simpa [S,mem_sphere,dist_zero_right] using hw)
  obtain ⟨K,hK,HK⟩ := smoothPatch_compact_open_lipschitz (S×ˢZ) (O×ˢU)
    ((isCompact_sphere (0:E) 1).prod hZ) (hO.prod hU) (Set.prod_mono hSO hZU) Φ (hΦ.of_le (by simp))
  refine ⟨K,hK,?_⟩
  intro x hx y hy x' hx' y' hy' hxy hxy'
  have H (w:E) (hw:‖w‖=1) (z : E) (hz : z∈Z) (z' : E) (hz' : z'∈Z) : |Φ (w,z)-Φ (w,z')|≤K*dist z z' := by
    have h := HK (w,z) ⟨mem_sphere_zero_iff_norm.mpr hw, hz⟩ (w,z')
      ⟨mem_sphere_zero_iff_norm.mpr hw, hz'⟩
    simpa [Prod.dist_eq,Real.dist_eq,max_eq_right dist_nonneg] using h
  obtain ⟨w,hw,hwt⟩ := htouch x hx y hy hxy
  obtain ⟨v,hv,hvt⟩ := htouch x' hx' y' hy' hxy'
  have hxw := abs_le.mp (H w hw x hx x' hx')
  have hyw := abs_le.mp (H w hw y hy y' hy')
  have hxv := abs_le.mp (H v hv x hx x' hx')
  have hyv := abs_le.mp (H v hv y hy y' hy')
  have hMw := hmax x' hx' y' hy' w hw
  have hMv := hmax x hx y hy v hv
  apply abs_le.mpr
  constructor <;> linarith
end
end Falconer
