import Falconer.ActualLiteralFarActiveWitnessCells
import Falconer.ActualLiteralFarWitnessSep
import Falconer.ActualLiteralNamedNearGrid

open Set Metric MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}
  {I J : Type} [Fintype I] [Fintype J]

/-- For a nonzero active original coarse pair law, the accepted class
witness and actual coarse geometric witness belong to the very same
true original descendants. The first gives lower distance; the
second gives upper distance. No full-parent occupation is assumed. -/
theorem actualLiteralFar_active_geometry
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a b v i : ℕ) (P Q : List (Fin d→Bool)) (R c S B₁ B₂ L : ℝ)
    (ord₁ : I→ℕ) (ord₂ : J→ℕ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (s₁ s₂ : Finset (Fin d→ℤ)) (z : FarCoarseQuad d)
    (K : Set E) (hclass : ∀ᵐ x ∂ctx.measure,x∈K) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
    let h := ctx.cube.side/(2:ℝ)^b
    let α := actualNamedFarCoarseSource ctx.measure ctx.basis o h X z
    let β := actualNamedFarCoarseTarget ctx.measure ctx.basis o h Y z
    ∀ (hz : z∈actualNamedFarCoarseQuads ctx.basis o o h L X Y s₁ s₂)
      (D : ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q R ((2:ℝ)^b) c S B₁ B₂ ord₁ ord₂ a₁ a₂ α β)
      (hact : (α.restrict D.Z₁).prod (β.restrict D.Z₂)≠0),
      (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₁∩K ∧
        p.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₁∩K ∧ c/(2:ℝ)^b≤ctx.distance p) ∧
      (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₂∩K ∧
        p.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₂∩K ∧ c/(2:ℝ)^b≤ctx.distance p) ∧
      (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₁ ∧
        p.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₁ ∧ dist p.1 p.2≤L*h) ∧
      (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube D.P₂ ∧
        p.2∈SuffixParent ctx.basis ctx.origin ctx.cube D.Q₂ ∧ dist p.1 p.2≤L*h) := by
  dsimp only
  intro hz D hact
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^b
  let α := actualNamedFarCoarseSource ctx.measure ctx.basis o h X z
  let β := actualNamedFarCoarseTarget ctx.measure ctx.basis o h Y z
  let S₁ := nearShellCell ctx.basis o h X z.1.1×ˢnearShellCell ctx.basis o h X z.2.1
  let S₂ := nearShellCell ctx.basis o h Y z.1.2×ˢnearShellCell ctx.basis o h Y z.2.2
  haveI : IsFiniteMeasure α := by dsimp [α,actualNamedFarCoarseSource]; infer_instance
  haveI : IsFiniteMeasure β := by dsimp [β,actualNamedFarCoarseTarget]; infer_instance
  have hα : α≤ctx.measure.prod ctx.measure := finite_measure_prod_monotone Measure.restrict_le_self Measure.restrict_le_self
  have hβ : β≤ctx.measure.prod ctx.measure := finite_measure_prod_monotone Measure.restrict_le_self Measure.restrict_le_self
  have hh : 0<h := div_pos ctx.cube.pos (by positivity)
  have hXm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend P)
  have hYm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend Q)
  have hS₁ : ∀ᵐ p ∂α,p∈S₁ := by
    dsimp [α,actualNamedFarCoarseSource,S₁]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((nearShellCell_measurable _ _ hh hXm _).prod (nearShellCell_measurable _ _ hh hXm _))
  have hS₂ : ∀ᵐ p ∂β,p∈S₂ := by
    dsimp [β,actualNamedFarCoarseTarget,S₂]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((nearShellCell_measurable _ _ hh hYm _).prod (nearShellCell_measurable _ _ hh hYm _))
  obtain ⟨⟨p,hp₁,hp₂,hpD,hpS⟩,⟨q,hq₁,hq₂,hqD,hqS⟩⟩ :=
    actualLiteralFar_active_pair_witness_with_cells ctx a b v i P Q R ((2:ℝ)^b) c S B₁ B₂ ord₁ ord₂ a₁ a₂ α β hα hβ D K hclass S₁ S₂ hS₁ hS₂ hact
  obtain ⟨_,r,hr,hcl⟩ := Finset.mem_filter.mp hz
  have hpaddr₁ := (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.P₁ b D.lengths.1 p.1).mpr hp₁.1
  have hpaddr₂ := (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.Q₁ b D.lengths.2.1 p.2).mpr hp₂.1
  have hqaddr₁ := (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.P₂ b D.lengths.2.2.1 q.1).mpr hq₁.1
  have hqaddr₂ := (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.Q₂ b D.lengths.2.2.2 q.2).mpr hq₂.1
  refine ⟨⟨p,hp₁,hp₂,hpD⟩,⟨q,hq₁,hq₂,hqD⟩,⟨r.1,?_,?_,hcl.1⟩,⟨r.2,?_,?_,hcl.2⟩⟩
  · exact (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.P₁ b D.lengths.1 r.1.1).mp
      (hr.1.1.2.trans (hpS.1.2.symm.trans hpaddr₁))
  · exact (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.Q₁ b D.lengths.2.1 r.1.2).mp
      (hr.1.2.2.trans (hpS.2.2.symm.trans hpaddr₂))
  · exact (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.P₂ b D.lengths.2.2.1 r.2.1).mp
      (hr.2.1.2.trans (hqS.1.2.symm.trans hqaddr₁))
  · exact (suffixCanonicalFloor_address_iff ctx.basis ctx.origin ctx.cube D.Q₂ b D.lengths.2.2.2 r.2.2).mp
      (hr.2.2.2.trans (hqS.2.2.symm.trans hqaddr₂))

end
end Falconer
