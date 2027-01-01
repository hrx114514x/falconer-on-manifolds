import Falconer.ActualLiteralCanonicalSupport
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- Class-supported accepted witness forces a genuinely occupied
original half-open cell. Its fixed mass-profile lower bound is
therefore strictly positive; no inference from geometric nonemptiness
outside the actual class is made. -/
theorem actualLiteral_class_cell_occupied
    (basis : OrthonormalBasis (Fin d) ℝ E) (origin : E) (cube : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (b : ℕ) (hb : b≤N)
    (P : List (Fin d→Bool)) (hP : P.length=b)
    {x : E} (hx : x∈SuffixParent basis origin cube P∩literalCanonicalClassSupport basis origin cube leaves) :
    P∈bCanonicalOccupiedPrefixes leaves b := by
  obtain ⟨j,hj⟩ := bCanonicalParent_covers_original basis origin cube leaves b b le_rfl hb P hP hx.2 hx.1
  have heq : j.val=P := by
    exact cube.descend_eq_of_mem _ _ ((bCanonicalParent_length leaves b b hb P j).trans hP.symm) hj hx.1
  rw [←heq]
  exact (Finset.mem_filter.mp j.property).1

theorem actualLiteral_class_cell_mass_pos
    (μ : Measure E) [IsFiniteMeasure μ]
    (basis : OrthonormalBasis (Fin d) ℝ E) (origin : E) (cube : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (b : ℕ) (hb : b≤N)
    (P : List (Fin d→Bool)) (hP : P.length=b)
    (m : ℕ→ℝ) (err : ℝ)
    (hLower : ∀ u:bCanonicalOccupiedPrefixes leaves b,
        ENNReal.ofReal (((2:ℝ)^N)^(-m b-err))≤μ (SuffixParent basis origin cube u.val))
    {x : E} (hx : x∈SuffixParent basis origin cube P∩literalCanonicalClassSupport basis origin cube leaves) :
    0<μ.real (SuffixParent basis origin cube P) := by
  let u : bCanonicalOccupiedPrefixes leaves b := ⟨P,actualLiteral_class_cell_occupied basis origin cube leaves b hb P hP hx⟩
  have H := hLower u
  have hpos : 0<μ (SuffixParent basis origin cube P) :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0<((2:ℝ)^N)^(-m b-err))).trans_le H
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end
end Falconer
