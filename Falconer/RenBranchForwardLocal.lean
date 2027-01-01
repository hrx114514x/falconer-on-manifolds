import Falconer.RenBranchForwardPath
import Falconer.RenBranchRegularMidpoint

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- A forward superlinear segment of the *original branch path*
directly yields the actual point profile in every original parent.
The physical fine depth is T·(B−A). -/
theorem renBranchForward_local_point_profile
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m A B : ℕ) (hT : 0<T) (hAB : A ≤ B) (hBm : B ≤ m)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ q∈G.image (renBranchAddr T (n+1)),
      2^(br n) ≤ (renBranchDescendants G T n (n+1) q).card ∧
      (renBranchDescendants G T n (n+1) q).card ≤ 2^(br n+1))
    (q : Fin d→ℤ) (hq : q∈G.image (renBranchAddr T (m-A)))
    (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (hprefix : ∀ i, A ≤ i → i ≤ B → renBranchForwardPath br m T A+s*((i:ℝ)-A)-E ≤ renBranchForwardPath br m T i) (o : Fin d→ℝ) :
    renGraphPointProfile basis (renDepthRadius (T*(B-A))) o
      (renBranchDescendants G T (m-B) (m-A) q)
      ((4:ℝ)^d*(2:ℝ)^(B-A)*(2:ℝ)^(E*T+s*T)) s := by
  let a := m-B
  let b := m-A
  have hab : a ≤ b := Nat.sub_le_sub_left hAB _
  have hbm' : b ≤ m := Nat.sub_le _ _
  have hba : b-a=B-A := by unfold a b; omega
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have hpref (c : ℕ) (hac : a ≤ c) (hcb : c ≤ b) :
      s*((T*(b-c):ℕ):ℝ)-E*T ≤ (∑ j∈Finset.range (b-c),br (c+j):ℕ) := by
    let i := m-c
    have hAi : A ≤ i := by unfold i b at *; omega
    have hiB : i ≤ B := by unfold i a at *; omega
    have hi : i ≤ m := Nat.sub_le _ _
    have hic : m-i=c := by unfold i; omega
    have hdiff : i-A=b-c := by unfold i b; omega
    have H := renBranchForwardPath_sub br m T A i hAi hi hT
    rw [hic,hdiff] at H
    have hh := hprefix i hAi hiB
    push_cast at *
    have hdifR : (i:ℝ)-A=((b-c:ℕ):ℝ) := by rw [←Nat.cast_sub hAi,hdiff]
    rw [hdifR] at hh
    have hmul := mul_le_mul_of_nonneg_right hh hT'.le
    nlinarith only [H,hmul]
  have H := renBranchDescendants_point_profile basis G T m a b hab hbm' br hbr q hq s (E*T)
    hs (by positivity) hpref o
  rw [hba] at H
  exact H

/-- The true forward upper secant gives the actual regular midpoint
count, on an arbitrary original branch interval of even physical
depth. The same raw point family is used in both profiles. -/
theorem renBranchForward_local_midpoint
    (G : Finset (Fin d→ℤ)) (T m A B : ℕ) (hT : 0<T) (hAB : A ≤ B) (hBm : B ≤ m)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ q∈G.image (renBranchAddr T (n+1)),
      2^(br n) ≤ (renBranchDescendants G T n (n+1) q).card ∧
      (renBranchDescendants G T n (n+1) q).card ≤ 2^(br n+1))
    (q : Fin d→ℤ) (hq : q∈G.image (renBranchAddr T (m-A)))
    (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (hupper : ∀ i, A ≤ i → i ≤ B → renBranchForwardPath br m T i ≤ renBranchForwardPath br m T A+s*((i:ℝ)-A)+E)
    (n : ℕ) (hn : T*(B-A)=2*n) (o : Fin d→ℝ) :
    (((renBranchDescendants G T (m-B) (m-A) q).image
      (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n))).card:ℝ) ≤ (2:ℝ)^(T*d+(B-A))*(2:ℝ)^(E*T)*renDepthRadius n^(-s) := by
  let a := m-B
  let b := m-A
  have hab : a ≤ b := Nat.sub_le_sub_left hAB _
  have hbm' : b ≤ m := Nat.sub_le _ _
  have hba : b-a=B-A := by unfold a b; omega
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  have hupp (c : ℕ) (hac : a ≤ c) (hcb : c ≤ b) :
      (∑ j∈Finset.range (b-c),br (c+j):ℕ) ≤ s*((T*(b-c):ℕ):ℝ)+E*T := by
    let i := m-c
    have hAi : A ≤ i := by unfold i b at *; omega
    have hiB : i ≤ B := by unfold i a at *; omega
    have hi : i ≤ m := Nat.sub_le _ _
    have hic : m-i=c := by unfold i; omega
    have hdiff : i-A=b-c := by unfold i b; omega
    have H := renBranchForwardPath_sub br m T A i hAi hi hT
    rw [hic,hdiff] at H
    have hh := hupper i hAi hiB
    push_cast at *
    have hdifR : (i:ℝ)-A=((b-c:ℕ):ℝ) := by rw [←Nat.cast_sub hAi,hdiff]
    rw [hdifR] at hh
    have hmul := mul_le_mul_of_nonneg_right hh hT'.le
    nlinarith only [H,hmul]
  have H := renBranchDescendants_regular_midpoint G T m a b hab hbm' br hbr q hq s (E*T)
    hs (by positivity) hupp n (by rwa [hba]) o
  rw [hba] at H
  exact H

end
end Falconer
