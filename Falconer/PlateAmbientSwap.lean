import Falconer.PlateAmbientFamily
import Falconer.PlateTransverseEvents

/-! The same actual near-full ambient coarse family can be used with
the other endpoint as source. Its original grid is swapped exactly,
not independently re-selected, and the grouped rectangle count is
re-established at the original coarse resolution. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem plateAmbient_swap_coarse
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (G : ℕ → Finset (PlateAddr d × PlateAddr d)) (ω : ℝ) (N : ℕ) :
    plateAmbientCoarse D C coord (fun j => plateSwap (G j)) ω N =
      Prod.swap ⁻¹' plateAmbientCoarse C D coord G ω N := by
  ext p
  obtain ⟨y,x⟩ := p
  change (coord y,coord x) ∈ plateTableSet D C (plateSwap (G (plateCoarseDepth ω N))) ↔
    (coord x,coord y) ∈ plateTableSet C D (G (plateCoarseDepth ω N))
  rw [← plateTable_swap_preimage C D]
  rfl

theorem plateAmbient_swap_mass_original (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (A : Set (E×E)) : (ν.prod μ) (Prod.swap ⁻¹' A) = (μ.prod ν) A := by
  rw [← Measure.prod_swap (μ:=ν) (ν:=μ)]
  change (ν.prod μ) ((MeasurableEquiv.prodComm : (E×E) ≃ᵐ (E×E)) ⁻¹' A) =
    (Measure.map (MeasurableEquiv.prodComm : (E×E) ≃ᵐ (E×E)) (ν.prod μ)) A
  exact ((MeasurableEquiv.prodComm : (E×E) ≃ᵐ (E×E)).measurableEmbedding.map_apply _ _).symm

def PlateAmbientFamily.swap
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E → E) (R : Set (E×E)) (k : ℕ) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R k omegaVal b)
    (hω : 0≤omegaVal) (hω1 : omegaVal≤1) :
    PlateAmbientFamily D C coord ν μ Log (Prod.swap ⁻¹' R) k omegaVal b := by
  classical
  let grid := fun j => plateSwap (P.grid j)
  have hdepth : ∀ j, plateDepth j (grid j) := by
    intro j p hp
    have hp' := P.depth j p.swap (mem_plateSwap.mp hp)
    exact ⟨hp'.2,hp'.1⟩
  have hexact (N : ℕ) : Prod.swap ⁻¹' P.ΓN N = plateAmbientCoarse D C coord grid omegaVal N := by
    rw [P.ΓN_exact N]
    exact (plateAmbient_swap_coarse C D coord P.grid omegaVal N).symm
  have hlimit : Prod.swap ⁻¹' P.Γ = ⋂ N, plateAmbientCoarse D C coord grid omegaVal N := by
    rw [P.Γ_exact]
    ext p
    simp only [mem_preimage,mem_iUnion,mem_iInter]
    exact forall_congr' fun N => by rw [← hexact N]; rfl
  refine {
    grid := grid
    depth := hdepth
    ΓN := fun N => Prod.swap ⁻¹' P.ΓN N
    Γ := Prod.swap ⁻¹' P.Γ
    ΓN_exact := hexact
    Γ_exact := ?_
    measurable_N := fun N => measurable_swap (P.measurable_N N)
    measurable_limit := measurable_swap P.measurable_limit
    antitone_N := fun i j hij => preimage_mono (P.antitone_N hij)
    subset_N := fun N => preimage_mono (P.subset_N N)
    positive_intersection := ?_
    positive_limit := ?_
    mass_N := ?_
    mass_limit := ?_
    tail_exp := P.tail_exp
    tail_exp_pos := P.tail_exp_pos
    tail_const := P.tail_const
    tail_const_fin := P.tail_const_fin
    tail_depth := P.tail_depth
    tail := ?_
    rectangles := ?_
    cap_const := P.cap_const
    cap_const_pos := P.cap_const_pos
    cap := ?_ }
  · rw [P.Γ_exact,preimage_iInter]
  · rw [← preimage_inter,plateAmbient_swap_mass_original]
    exact P.positive_intersection
  · rw [plateAmbient_swap_mass_original]
    exact P.positive_limit
  · intro N
    rw [hexact N]
    exact plateAmbientCoarse_mass D C coord ν μ grid omegaVal N
  · rw [hlimit]
    exact plateAmbientCoarse_limit_mass D C coord ν μ grid omegaVal
  · intro N hN
    rw [← preimage_diff,plateAmbient_swap_mass_original]
    exact P.tail N hN
  · intro N
    rw [hexact N]
    exact plateAmbientCoarse_grouped_rectangles D C coord grid omegaVal hω hω1 hdepth N
  · intro N r hr hr1
    exact ⟨(P.cap N r hr hr1).2,(P.cap N r hr hr1).1⟩

end
end FrostmanCube
end Falconer
