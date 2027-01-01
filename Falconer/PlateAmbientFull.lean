import Falconer.PlateAmbientFamily

/-! The even-dimensional preparation can use the full original local
product, with no spurious plate deletion. At coarse exponent zero
there is exactly one rectangular section; its band bound is trivial. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def plateAmbientFull
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E → E) (R : Set (E×E)) (k : ℕ)
    (hR : 0<(μ.prod ν) (R ∩ ((coord ⁻¹' C.carrier) ×ˢ (coord ⁻¹' D.carrier)))) :
    PlateAmbientFamily C D coord μ ν Log R k 0 0 := by
  classical
  let grid := fun j => (frontier (d:=d) j []).product (frontier (d:=d) j [])
  let A := (coord ⁻¹' C.carrier) ×ˢ (coord ⁻¹' D.carrier)
  have hdepth : ∀ j, plateDepth j (grid j) := by
    intro j p hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨a,ha,rfl⟩ := (frontier_spec _).mp hp₁
    obtain ⟨b,hb,rfl⟩ := (frontier_spec _).mp hp₂
    exact ⟨by simpa using ha,by simpa using hb⟩
  have hexact (N : ℕ) : A = plateAmbientCoarse C D coord grid 0 N := by
    ext p
    simp [A,plateAmbientCoarse,plateCoarseSet,plateCoarseDepth,grid,frontier,plateTable_mem,descend,Prod.map]
  have hAm : MeasurableSet A := by rw [hexact 0]; exact plateAmbientCoarse_measurable C D coord grid 0 0
  have hconst : A = ⋂ _ : ℕ, A := by
    ext p
    exact ⟨fun hp => mem_iInter.mpr (fun _ => hp),fun hp => mem_iInter.mp hp 0⟩
  refine {
    grid := grid
    depth := hdepth
    ΓN := fun _ => A
    Γ := A
    ΓN_exact := hexact
    Γ_exact := ?_
    measurable_N := fun _ => hAm
    measurable_limit := hAm
    antitone_N := fun _ _ _ => Subset.rfl
    subset_N := fun _ => Subset.rfl
    positive_intersection := hR
    positive_limit := hR.trans_le (measure_mono inter_subset_right)
    mass_N := ?_
    mass_limit := ?_
    tail_exp := 1
    tail_exp_pos := by norm_num
    tail_const := 0
    tail_const_fin := by simp
    tail_depth := 0
    tail := ?_
    rectangles := ?_
    cap_const := 1
    cap_const_pos := by norm_num
    cap := ?_ }
  · exact hconst
  · intro N
    rw [hexact N]
    exact plateAmbientCoarse_mass C D coord μ ν grid 0 N
  · have he : A = ⋂ N, plateAmbientCoarse C D coord grid 0 N := by
      simp_rw [← hexact]
      exact hconst
    rw [he]
    exact plateAmbientCoarse_limit_mass C D coord μ ν grid 0
  · intro N hN
    simp
  · intro N
    rw [hexact N]
    exact plateAmbientCoarse_grouped_rectangles C D coord grid 0 (by norm_num) (by norm_num) hdepth N
  · intro N r hr hr1
    constructor <;> intro x H <;> simp only [zero_mul,Real.rpow_zero,mul_one,ENNReal.ofReal_one]
    · exact (measure_mono (subset_univ _)).trans (by simp)
    · exact (measure_mono (subset_univ _)).trans (by simp)

end
end FrostmanCube
end Falconer
