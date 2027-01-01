import Falconer.ActualSuffixCanonicalGrid
import Falconer.Frostman
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Both original marginal laws supported in one sufficiently small
normalized convex ball fit a single half-open original dyadic root.
All points of that root remain in a controlled larger metric chart
ball; this is the exact cube used by both endpoint label families. -/
theorem actual_common_small_root
    {d:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) {r:ℝ} (hr:0<r)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:μ (closedBall o (r/2))ᶜ=0) (hν:ν (closedBall o (r/2))ᶜ=0) :
    ∃ C:FrostmanCube d,C.side=2*r ∧ suffixPhysicalCentre b o C=o ∧
      closedBall o (r/2)⊆suffixPhysicalCube b o C ∧
      suffixPhysicalCube b o C⊆closedBall o (2*Real.sqrt d*r) ∧
      μ (suffixPhysicalCube b o C)=1 ∧ ν (suffixPhysicalCube b o C)=1 := by
  let C:FrostmanCube d := ⟨fun _=> -r,2*r,by positivity⟩
  have hcent : suffixPhysicalCentre b o C=o := by
    unfold suffixPhysicalCentre
    have he : (fun i:Fin d=>C.origin i+C.side/2)=0 := by funext i; dsimp [C]; ring
    simp [he]
  have hsub : closedBall o (r/2)⊆suffixPhysicalCube b o C := by
    intro x hx i
    have hh : ‖b.repr (x-o) i‖≤‖x-o‖ :=
      (PiLp.norm_apply_le (b.repr (x-o)) i).trans_eq (b.repr.norm_map _)
    rw [Real.norm_eq_abs,abs_le] at hh
    have hdist : ‖x-o‖≤r/2 := by simpa [mem_closedBall,dist_eq_norm] using hx
    change -r≤b.repr (x-o) i ∧ b.repr (x-o) i< -r+2*r
    constructor <;> linarith [hh.1,hh.2]
  have hsub' : suffixPhysicalCube b o C⊆closedBall o (2*Real.sqrt d*r) := by
    intro x hx
    have hh := suffixPhysicalCube_diam b o C hx (suffixPhysicalCentre_mem b o C)
    rw [hcent] at hh
    apply mem_closedBall.mpr
    simpa [C] using hh.trans_eq (show Real.sqrt d*(2*r)=2*Real.sqrt d*r by ring)
  have hmass (ρ:Measure E) [IsProbabilityMeasure ρ] (hρ:ρ (closedBall o (r/2))ᶜ=0) :
      ρ (suffixPhysicalCube b o C)=1 := by
    have hz : ρ (suffixPhysicalCube b o C)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr hsub) hρ
    have hh := measure_add_measure_compl (μ:=ρ) (suffixPhysicalCube_measurable b o C)
    rwa [hz,add_zero,measure_univ] at hh
  exact ⟨C,rfl,hcent,hsub,hsub',hmass μ hμ,hmass ν hν⟩
end
end Falconer
