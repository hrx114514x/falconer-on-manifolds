import Falconer.PlateActualCoarseCaps
import Falconer.PlateActualDiffuseParameters

/-! Actual coarse fibre estimates at every finite depth pass to the
one positive limiting relation, with no N-dependent constant. -/
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem plateActualDiffuse_limit_caps
    (C D : FrostmanCube d) (μ ν : Measure (Fin d → ℝ))
    (Log revLog : (Fin d → ℝ) × (Fin d → ℝ) → E)
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω b A : ℝ)
    (k : ℕ)
    (hcap : ∀ N : ℕ, ∀ u : ℝ, plateScale N ≤ u → u ≤ 1 →
      (∀ x ∈ C.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
        ν ({y | (x,y) ∈ plateCoarseSet C D G ω N} ∩ plateGridDirectionBand Log x H.1 u) ≤
          ENNReal.ofReal (A*u^(ω*b))) ∧
      (∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
        μ ({x | (x,y) ∈ plateCoarseSet C D G ω N} ∩ plateGridDirectionBand revLog y H.1 u) ≤
          ENNReal.ofReal (A*u^(ω*b)))) :
    ∀ u : ℝ, 0 < u → u ≤ 1 →
      (∀ x ∈ C.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
        ν ({y | (x,y) ∈ ⋂ N, plateCoarseSet C D G ω N} ∩ plateGridDirectionBand Log x H.1 u) ≤
          ENNReal.ofReal (A*u^(ω*b))) ∧
      (∀ y ∈ D.carrier, ∀ H : {H : Submodule ℝ E // Module.finrank ℝ H = k},
        μ ({x | (x,y) ∈ ⋂ N, plateCoarseSet C D G ω N} ∩ plateGridDirectionBand revLog y H.1 u) ≤
          ENNReal.ofReal (A*u^(ω*b))) := by
  intro u hu hu1
  obtain ⟨N,hN⟩ := (plateScale_eventual_below hu).exists
  obtain ⟨hf,hr⟩ := hcap N u hN hu1
  constructor
  · intro x hx H
    apply (measure_mono ?_).trans (hf x hx H)
    intro y hy
    exact ⟨mem_iInter.mp hy.1 N,hy.2⟩
  · intro y hy H
    apply (measure_mono ?_).trans (hr y hy H)
    intro x hx
    exact ⟨mem_iInter.mp hx.1 N,hx.2⟩

end
end FrostmanCube
end Falconer
