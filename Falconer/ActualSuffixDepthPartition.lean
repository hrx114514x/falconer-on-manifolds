import Falconer.ActualSuffixWitnessPartition
import Falconer.ActualSuffixTestedState
import Mathlib.Data.Vector.Basic

open Set MeasureTheory
namespace Falconer
noncomputable section

/-- Exactly the possible depth-p prefixes of original finest leaves. -/
def SuffixDepthPrefix (d N p : ℕ) :=
  Set.range (fun l : FrostmanCube.GridLeaf d N => l.val.take p)

instance (d N p : ℕ) : Finite (SuffixDepthPrefix d N p) := by
  letI : Finite (FrostmanCube.GridLeaf d N) := Finite.of_injective
    (Equiv.vectorEquivFin (Fin d → Bool) N) (Equiv.vectorEquivFin _ _).injective
  exact Finite.Set.finite_range _

def suffixDepthPrefix {d N p : ℕ} (l : FrostmanCube.GridLeaf d N) :
    SuffixDepthPrefix d N p := Set.rangeFactorization _ l

theorem suffixDepthPrefix_eq {d N p : ℕ} {l m : FrostmanCube.GridLeaf d N} :
    suffixDepthPrefix (p:=p) l=suffixDepthPrefix (p:=p) m ↔ l.val.take p=m.val.take p :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- On the exact witnessed original depth-p products every first
and second prefix agrees with that of its chosen original witness. -/
theorem suffix_depth_witness_anchor
    {X Y : Type*} {d N p : ℕ}
    (leafX : X → FrostmanCube.GridLeaf d N)
    (leafY : Y → FrostmanCube.GridLeaf d N)
    (G : Set (X×Y))
    (j : suffixWitnessIndex (fun x => suffixDepthPrefix (p:=p) (leafX x))
      (fun y => suffixDepthPrefix (p:=p) (leafY y)) G) :
    (∀ x∈suffixWitnessX j,
      (leafX (suffixWitnessPoint j).1).val.take p=(leafX x).val.take p) ∧
    (∀ y∈suffixWitnessY j,
      (leafY (suffixWitnessPoint j).2).val.take p=(leafY y).val.take p) := by
  obtain ⟨_,hx,hy⟩ := suffixWitnessPoint_mem j
  exact ⟨fun x hx' => suffixDepthPrefix_eq.mp (hx.trans hx'.symm),
    fun y hy' => suffixDepthPrefix_eq.mp (hy.trans hy'.symm)⟩

end
end Falconer
