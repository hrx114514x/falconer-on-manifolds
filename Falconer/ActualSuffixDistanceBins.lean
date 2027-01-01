import Falconer.ActualSuffixGroupSupport

open Set
namespace Falconer
noncomputable section

/-- The finite coarse group labels are exactly the attained witness
distance bins, not a bin grid containing additional hypothetical cells. -/
def SuffixDistanceBins {I : Type*} (f : I → ℝ) (e : ℝ) :=
  Set.range (fun i => ⌊f i/e⌋)

instance {I : Type*} [Finite I] (f : I → ℝ) (e : ℝ) :
    Finite (SuffixDistanceBins f e) := Finite.Set.finite_range _

noncomputable instance {I : Type*} [Finite I] (f : I → ℝ) (e : ℝ) :
    Fintype (SuffixDistanceBins f e) := Fintype.ofFinite _

def suffixDistanceBin {I : Type*} (f : I → ℝ) (e : ℝ) (i : I) :
    SuffixDistanceBins f e := Set.rangeFactorization _ i

def suffixDistanceBinEmbed {I : Type*} (f : I → ℝ) (e : ℝ) :
    SuffixDistanceBins f e ↪ ℤ := ⟨Subtype.val,Subtype.val_injective⟩

theorem suffixDistanceBin_close {I : Type*} (f : I → ℝ) (e : ℝ) (i : I) :
    |f i/e-(suffixDistanceBinEmbed f e (suffixDistanceBin f e i):ℝ)|≤1 := by
  change |f i/e-(⌊f i/e⌋:ℝ)|≤1
  have hlo := Int.floor_le (f i/e)
  have hhi := Int.lt_floor_add_one (f i/e)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end
end Falconer
