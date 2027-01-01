import Falconer.ActualSuffixCubeGeometry
import Falconer.ActualRetainedGrid

open Set Metric
open scoped BigOperators
namespace Falconer
noncomputable section
namespace FrostmanCube
variable {d : ℕ}

/-- Binary lattice address is always a genuine nonnegative code
strictly below the number of dyadic cells in that coordinate. -/
theorem code_bounds (p : List (Fin d→Bool)) (i : Fin d) :
    0≤code p i ∧ code p i<(2:ℤ)^p.length := by
  induction p with
  | nil => norm_num [code]
  | cons b p ih =>
    simp only [code,List.length_cons,pow_succ]
    cases h : b i <;> simp [h] <;> omega

theorem code_append_exact (p q : List (Fin d→Bool)) (i : Fin d) :
    code (p++q) i=(2:ℤ)^q.length*code p i+code q i := by
  induction p with
  | nil => simp [code]
  | cons b p ih =>
    simp only [List.cons_append,code,List.length_append,ih]
    cases h : b i <;> simp [h,pow_add] <;> ring

/-- Dividing the fine integer code by the exact power-of-two parent
spacing is literally the original dyadic ancestor prefix code. -/
theorem code_parent_div (p : List (Fin d→Bool)) (g : ℕ) (hg : g≤p.length) (i : Fin d) :
    code p i/(2:ℤ)^(p.length-g)=code (p.take g) i := by
  have hq : (p.drop g).length=p.length-g := List.length_drop
  have hp : p=p.take g++p.drop g := (List.take_append_drop g p).symm
  have hc : code p i=(2:ℤ)^(p.length-g)*code (p.take g) i+code (p.drop g) i := by
    conv_lhs => rw [hp]
    rw [code_append_exact,hq]
  have hpow : 0<(2:ℤ)^(p.length-g) := by positivity
  obtain ⟨hl,hu⟩ := code_bounds (p.drop g) i
  rw [hq] at hu
  rw [hc,add_comm,Int.add_mul_ediv_left _ _ hpow.ne',
    Int.ediv_eq_zero_of_lt_abs hl (by simpa [abs_of_pos hpow] using hu),zero_add]

end FrostmanCube
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- This single translated lattice, with the half-cell midpoint
shift, contains the actual original Frostman cube centers. -/
def suffixCanonicalLatticeOrigin (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (p : ℕ) : E :=
  o+b.repr.symm ((EuclideanSpace.equiv (Fin d) ℝ).symm
    (fun i => C.origin i+(C.side/(2:ℝ)^p)/2))

theorem suffixCanonicalLattice_center (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (C : FrostmanCube d) (path : List (Fin d→Bool)) (p : ℕ) (hp : path.length=p) :
    retainedGridCenter b (suffixCanonicalLatticeOrigin b o C p) (C.side/(2:ℝ)^p) (FrostmanCube.code path) =
      suffixPhysicalCentre b o (C.descend path) := by
  apply b.repr.injective
  ext i
  have hside : (C.descend path).side=C.side/(2:ℝ)^p := by rw [C.descend_side,hp]
  have horig : (C.descend path).origin i=C.origin i+(C.side/(2:ℝ)^p)*(FrostmanCube.code path i:ℝ) := by
    rw [C.descend_origin,hside]
  simp [retainedGridCenter,suffixCanonicalLatticeOrigin,suffixPhysicalCentre,map_add,map_smul,
    hside,horig]
  ring

/-- Actual normalized B point centers have exactly the physical
translated lattice centers of the original half-open cells. -/
theorem suffixCanonicalLattice_normalized_center
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    {a : ℝ} (ha : 0<a) (path : List (Fin d→Bool)) (p : ℕ) (hp : path.length=p) :
    a • (a⁻¹ • suffixPhysicalCentre b o (C.descend path)) =
      retainedGridCenter b (suffixCanonicalLatticeOrigin b o C p) (C.side/(2:ℝ)^p) (FrostmanCube.code path) := by
  rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul,suffixCanonicalLattice_center b o C path p hp]

/-- Same physical child prefix gives all reached descriptor anchors
identically, on the original finest leaves. -/
theorem suffixCanonical_reached_prefix {N p : ℕ} {l l' : FrostmanCube.GridLeaf d N}
    (h : l.val.take p=l'.val.take p) (g : ℕ) (hg : g≤p) :
    l.val.take g=l'.val.take g := by
  simpa only [List.take_take,Nat.min_eq_left hg] using congrArg (List.take g) h

end
end Falconer
