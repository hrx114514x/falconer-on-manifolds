import Falconer.Threshold
import Falconer.PlateGenuineDiffuseRadialEndpoint
open Set
namespace Falconer
/-- The only exceptional rank in odd dimension 2k−1 is the
integer k−1. Every other q in the actual bootstrap interval is
in one of its two immediately adjacent noninteger bands. -/
theorem odd_radial_exact_three_bands (k : ℕ) (hk : 2≤k)
    {s q : ℝ} (hs : (k:ℝ)-1/2<s) (hq : s-1≤q) (hqhi : q<(k:ℝ)-1/2) :
    q=((k-1:ℕ):ℝ) ∨
    (((k-2:ℕ):ℝ)<q ∧ q<((k-1:ℕ):ℝ)) ∨
    (((k-1:ℕ):ℝ)<q ∧ q<(k:ℝ)) := by
  have hk1 : 1≤k := by omega
  have h1 : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by simpa using (Nat.cast_sub (R:=ℝ) hk1)
  have h2 : ((k-2:ℕ):ℝ)=(k:ℝ)-2 := by simpa using (Nat.cast_sub (R:=ℝ) hk)
  rw [h1,h2]
  rcases lt_trichotomy q ((k:ℝ)-1) with h|h|h
  · right; left; constructor <;> linarith
  · exact Or.inl h
  · right; right; constructor <;> linarith
end Falconer
