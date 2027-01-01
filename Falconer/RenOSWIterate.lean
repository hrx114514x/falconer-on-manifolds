import Falconer.RenOSWEliminate

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
set_option maxHeartbeats 350000
universe u v

/-- Uniform finite dimension reduction in the elementary OSW argument.
All stage and support constants depend only on the number of active
coordinates, the initial bound and the positive projected entropy density.
The original h-separated projected cardinal is maintained unchanged. -/
theorem renOSW_iterate (m : ℕ) {B lam : ℝ} (hB : 0  ≤  B) (hlam : 0  <  lam) :
    ∃ J : ℕ, ∃ C : ℝ, 0  ≤  C ∧
      ∀ (I : Type u) (ι : Type v) [DecidableEq I] [Fintype ι],
      ∀ (T : Finset I) (v : I → ℝ) (x : ι → I → ℝ) (S : Set ℝ) (j : ℕ) (h : ℝ),
      T.card=m+1  →  (∀a∈T,(1/2:ℝ) ≤ v a ∧ v a ≤ 1)  →
      0∈S  →  1∈S  →  0 < h  →  h ≤ 1  →  lam ≤ h*(Fintype.card ι:ℝ)  →
      (∀p a,x p a∈renScalarGenerated S j)  →  (∀p a,|x p a| ≤ B)  →
      (∀p q,p≠q → h ≤ |(∑a∈T,v a*x p a)-(∑a∈T,v a*x q a)|)  →
      ∃ y : ι → ℝ, (∀p,y p∈renScalarGenerated S (j+J)) ∧
        (∀p,|y p| ≤ C) ∧ (∀p q,p≠q → h ≤ |y p-y q|) := by
  induction m generalizing B with
  | zero =>
    refine ⟨0,B,hB,?_⟩
    intro I ι _ _ T v x S j h hc hv h₀ h₁ hh hh1 hmass hxg hx hs
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (by simpa using hc)
    let y := fun p => x p i
    refine ⟨y,by simpa using fun p=>hxg p i,fun p=>hx p i,?_⟩
    intro p q hpq
    have H := hs p q hpq
    rw [hi,Finset.sum_singleton,Finset.sum_singleton,←mul_sub,abs_mul,abs_of_nonneg (by linarith [(hv i (by simp [hi])).1])] at H
    exact H.trans (by simpa [y] using mul_le_mul_of_nonneg_right (hv i (by simp [hi])).2 (abs_nonneg (x p i-x q i)))
  | succ m ih =>
    obtain ⟨L,hL⟩ := exists_nat_ge (4*B+2)
    obtain ⟨M,hM⟩ := exists_nat_gt ((2*((m+2:ℝ)*B+L)+2)/lam)
    let N:=4*L*M
    let B' := 2*B*(2*B+N)
    have hB' : 0 ≤ B' := by positivity
    obtain ⟨J,C,hC,H⟩ := ih hB'
    refine ⟨N+5+J,C,hC,?_⟩
    intro I ι _ _ T v x S j h hc hv h₀ h₁ hh hh1 hmass hxg hx hs
    have hTn : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := hTn
    have hc' : (T.erase i).card=m+1 := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (T.erase i).card by omega)
    have hkT : k∈T := mem_of_mem_erase hk
    have hik : i≠k := Ne.symm (mem_erase.mp hk).1
    have hlarge : 2*((T.card:ℝ)*B+L)/h+2  <  (M:ℝ)*(Fintype.card ι:ℝ) := by
      have HM := (div_lt_iff₀ hlam).mp hM
      have hcR : (T.card:ℝ)=(m+2:ℝ) := by exact_mod_cast (show T.card=m+2 by omega)
      rw [hcR]
      apply lt_of_mul_lt_mul_right _ hh.le
      calc
        _ = 2*((m+2:ℝ)*B+L)+2*h := by field_simp [hh.ne'] <;> ring
        _  ≤  2*((m+2:ℝ)*B+L)+2 := by linarith
        _  <  (M:ℝ)*lam := HM
        _  ≤  _ := by nlinarith only [mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg M)]
    obtain ⟨p,q,a,b,hab,hrel⟩ := renOSW_near_kernel T i k hi hkT hik v hv x L M hh hB hL hx hs hlarge
    dsimp only at hrel
    let t := fun z=>renOSWShift i k v L a z-renOSWShift i k v L b z
    have ht : ∀z,|(t z:ℝ)| ≤ (N:ℝ) := by
      intro z
      unfold N
      push_cast
      exact hrel.2.1 z
    obtain ⟨y,hyg,hyb,hys⟩ := renOSW_eliminate T i hi v x S j N h₀ h₁ hxg hh hB hx p q t ht ⟨hrel.1,hrel.2.2⟩ hs
    obtain ⟨z,hzg,hzb,hzs⟩ := H I ι (T.erase i) v y S (j+N+5) h hc'
      (fun a ha=>hv a (mem_of_mem_erase ha)) h₀ h₁ hh hh1 hmass hyg hyb hys
    exact ⟨z,by simpa only [Nat.add_assoc] using hzg,hzb,hzs⟩

end
end Falconer
