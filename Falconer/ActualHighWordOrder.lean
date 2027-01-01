import Falconer.ActualShellWordEnvelope
open scoped BigOperators
namespace Falconer
noncomputable section

/-- All actual angular words generated at the fixed inverse order fit
one fixed persistent word budget; no new word is created in descendants
except ordered subwords. This constant is chosen before the dyadic depth. -/
theorem actualHighWordOrder_exists {I : Type*} {N J : ℕ}
    (S : Fin N→ℕ→Finset (FreeMonoid I)) :
    ∃ m : ℕ, ∀ tag : ShellWordTag S J,
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).1.length ≤ m ∧
      ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]).2.length ≤ m := by
  classical
  let m := ∑ tag : ShellWordTag S J,tag.2.2.1.1.toList.length
  refine ⟨m,?_⟩
  intro tag
  have hlen : tag.2.2.1.1.toList.length ≤ m :=
    Finset.single_le_sum (f:=fun z:ShellWordTag S J=>z.2.2.1.1.toList.length)
      (fun z _=>Nat.zero_le _) (Finset.mem_univ tag)
  have h := endpointWordSplits_order tag.2.2.1.1.toList
    ((endpointWordSplits tag.2.2.1.1.toList)[tag.2.2.2]) (shellWordTag_split_mem S tag)
  omega

end
end Falconer
