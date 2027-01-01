import Falconer.ActualSuffixOriginalProduct

open Set MeasureTheory
namespace Falconer
noncomputable section

/-- Actual finite label pairs that have at least one witness in the
fine original test relation. The retained products are not reweighted. -/
def suffixWitnessIndex {X Y L M : Type*} (f : X → L) (g : Y → M)
    (G : Set (X×Y)) :=
  {z : L×M // ∃ xy ∈ G, f xy.1=z.1 ∧ g xy.2=z.2}

instance {X Y L M : Type*} [Finite L] [Finite M]
    (f : X → L) (g : Y → M) (G : Set (X×Y)) :
    Finite (suffixWitnessIndex f g G) := by
  unfold suffixWitnessIndex
  infer_instance

noncomputable instance {X Y L M : Type*} [Finite L] [Finite M]
    (f : X → L) (g : Y → M) (G : Set (X×Y)) :
    Fintype (suffixWitnessIndex f g G) := Fintype.ofFinite _

def suffixWitnessX {X Y L M : Type*} {f : X → L} {g : Y → M}
    {G : Set (X×Y)} (i : suffixWitnessIndex f g G) : Set X := {x | f x=i.val.1}

def suffixWitnessY {X Y L M : Type*} {f : X → L} {g : Y → M}
    {G : Set (X×Y)} (i : suffixWitnessIndex f g G) : Set Y := {y | g y=i.val.2}

def suffixWitnessPoint {X Y L M : Type*} {f : X → L} {g : Y → M}
    {G : Set (X×Y)} (i : suffixWitnessIndex f g G) : X×Y := Classical.choose i.property

theorem suffixWitnessPoint_mem {X Y L M : Type*} {f : X → L} {g : Y → M}
    {G : Set (X×Y)} (i : suffixWitnessIndex f g G) :
    suffixWitnessPoint i ∈ G ∧ (suffixWitnessPoint i).1∈suffixWitnessX i ∧
      (suffixWitnessPoint i).2∈suffixWitnessY i :=
  Classical.choose_spec i.property

theorem suffixWitness_partition {X Y L M : Type*} {f : X → L} {g : Y → M}
    {G : Set (X×Y)} :
    G ⊆ ⋃i : suffixWitnessIndex f g G, suffixWitnessX i ×ˢ suffixWitnessY i := by
  intro xy hxy
  refine mem_iUnion.mpr ⟨⟨(f xy.1,g xy.2),⟨xy,hxy,rfl,rfl⟩⟩,?_⟩
  exact ⟨rfl,rfl⟩

theorem suffixWitness_disjoint {X Y L M : Type*} {f : X → L} {g : Y → M}
    {G : Set (X×Y)} :
    Pairwise (Function.onFun Disjoint
      (fun i : suffixWitnessIndex f g G => suffixWitnessX i ×ˢ suffixWitnessY i)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro xy hi hj
  apply hij
  apply Subtype.ext
  apply Prod.ext
  · exact hi.1.symm.trans hj.1
  · exact hi.2.symm.trans hj.2

theorem suffixWitness_measurable {X Y L M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → L} {g : Y → M} {G : Set (X×Y)}
    (hf : ∀l, MeasurableSet {x | f x=l}) (hg : ∀m, MeasurableSet {y | g y=m})
    (i : suffixWitnessIndex f g G) :
    MeasurableSet (suffixWitnessX i) ∧ MeasurableSet (suffixWitnessY i) :=
  ⟨hf _,hg _⟩
end
end Falconer
