import Falconer.RenWeakCVFrozen
import Falconer.RenWeakCVActual

namespace Falconer
noncomputable section
open scoped BigOperators RealInnerProductSpace

theorem renWeakCVGraphBound_exists (d m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ d)
    {W η : ℝ} (hW : 1 ≤ W) (hη : 0 < η) :
    ∃ K>0, renWeakCVGraphBound d m W η K := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hm
  have hm' : m=n+2 := by omega
  clear hn
  subst m
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hmd
  subst d
  obtain ⟨K,hK,hCV⟩ := renWeakCV_actual n l hη hW
  refine ⟨K,hK,?_⟩
  intro P T a v δ γ hδ hδ1 hγ hγ1 hv hP hsep hhit
  have H := hCV P T a v hγ hγ1 hδ hδ1 hv hP hsep hhit
  have hγpow : (γ⁻¹)^((n+2+l)*(n+3)) =
      γ^(-(((n+2+l)*(n+2+1):ℕ):ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_neg_one γ,←Real.rpow_mul hγ.le]
    congr 1
    push_cast
    ring
  have hδpow : (δ⁻¹)^η=δ^(-η) := by
    rw [←Real.rpow_neg_one δ,←Real.rpow_mul hδ.le]
    simp
  have hExp : renKakeyaExponent (n+2) = 1/((n:ℝ)+1) := by
    unfold renKakeyaExponent
    push_cast
    ring
  rw [hγpow,hδpow,←hExp] at H
  exact H

end
end Falconer
