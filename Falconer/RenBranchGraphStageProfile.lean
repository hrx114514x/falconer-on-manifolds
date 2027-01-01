import Falconer.RenBranchGraphState
import Falconer.RenBranchForwardLocal

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
namespace RenBranchGraphState

local notation "Euc" => EuclideanSpace ℝ (Fin d)

theorem original_parent_mem
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (X : RenBranchGraphState d)
    (hX : X.Valid basis G T m rank q κ) :
    X.parent ∈ G.image (renBranchAddr T X.hi) := by
  obtain ⟨_,_,_,_,_,_,hG,hsub,_,_,_⟩ := hX
  obtain ⟨p,hp⟩ := hG.1
  obtain ⟨z,hz,_⟩ := Finset.mem_image.mp (hsub hp)
  obtain ⟨w,hw,_⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨w,(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩

/-- Actual selected graph state inherits complete local point Frostman
profile from its own original forward secants. -/
theorem forward_point
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (hT : 0<T)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ z∈G.image (renBranchAddr T (n+1)),
      2^(br n) ≤ (renBranchDescendants G T n (n+1) z).card ∧
      (renBranchDescendants G T n (n+1) z).card ≤ 2^(br n+1))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m rank q κ)
    (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (hprefix : ∀ i, m-X.hi ≤ i → i ≤ m-X.lo →
      renBranchForwardPath br m T (m-X.hi)+s*((i:ℝ)-(m-X.hi:ℕ))-E ≤ renBranchForwardPath br m T i) :
    renGraphPointProfile basis (renDepthRadius (T*(X.hi-X.lo))) 0 X.P
      (X.Kp*((4:ℝ)^d*(2:ℝ)^(X.hi-X.lo)*(2:ℝ)^(E*T+s*T))) s := by
  have hp := original_parent_mem basis G T m rank q κ X hX
  obtain ⟨hlo,hhi,_,_,hKp,_,_,hsub,hSize,_,_⟩ := hX
  let A := m-X.hi
  let B := m-X.lo
  have hAB : A ≤ B := Nat.sub_le_sub_left hlo _
  have hBm : B ≤ m := Nat.sub_le _ _
  have hA : m-A=X.hi := by unfold A; omega
  have hB : m-B=X.lo := by unfold B; omega
  have hBA : B-A=X.hi-X.lo := by unfold A B; omega
  let o : Fin d→ℝ := fun i=>-renDepthRadius (T*(X.hi-X.lo))*((2^(T*(X.hi-X.lo)):ℤ)*(X.parent i):ℤ)
  have h := renBranchForward_local_point_profile basis G T m A B hT hAB hBm br hbr X.parent
    (by rw [hA]; exact hp) s E hs hE hprefix o
  rw [hA,hB,hBA] at h
  have hn := renBranchNormalized_point_profile basis G T X.lo X.hi X.parent s
    ((4:ℝ)^d*(2:ℝ)^(X.hi-X.lo)*(2:ℝ)^(E*T+s*T)) h
  have H := renGraph_pointProfile_sub basis _ 0 _ X.P _ s X.Kp
    (renDepthRadius_pos _) (by positivity) hsub hSize hn
  simpa [mul_comm] using H

/-- Actual selected graph midpoint count inherits the original upper
secant of the same branch path, with no additional subset loss. -/
theorem forward_midpoint
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (hT : 0<T)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ z∈G.image (renBranchAddr T (n+1)),
      2^(br n) ≤ (renBranchDescendants G T n (n+1) z).card ∧
      (renBranchDescendants G T n (n+1) z).card ≤ 2^(br n+1))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m rank q κ)
    (s E : ℝ) (hs : 0 ≤ s) (hE : 0 ≤ E)
    (hupper : ∀ i, m-X.hi ≤ i → i ≤ m-X.lo →
      renBranchForwardPath br m T i ≤ renBranchForwardPath br m T (m-X.hi)+s*((i:ℝ)-(m-X.hi:ℕ))+E)
    (n : ℕ) (hn : T*(X.hi-X.lo)=2*n) :
    ((X.P.image (RenGraphNetTube.coarsePoint 0 (renDepthRadius (2*n)) (renDepthRadius n))).card:ℝ) ≤
      (2:ℝ)^(T*d+(X.hi-X.lo))*(2:ℝ)^(E*T)*renDepthRadius n^(-s) := by
  have hp := original_parent_mem basis G T m rank q κ X hX
  obtain ⟨hlo,hhi,_,_,_,_,_,hsub,_,_,_⟩ := hX
  let A := m-X.hi
  let B := m-X.lo
  have hAB : A ≤ B := Nat.sub_le_sub_left hlo _
  have hBm : B ≤ m := Nat.sub_le _ _
  have hA : m-A=X.hi := by unfold A; omega
  have hB : m-B=X.lo := by unfold B; omega
  have hBA : B-A=X.hi-X.lo := by unfold A B; omega
  have h := renBranchForward_local_midpoint G T m A B hT hAB hBm br hbr X.parent
    (by rw [hA]; exact hp) s E hs hE hupper n (by rwa [hBA]) 0
  rw [hA,hB,hBA] at h
  have hm := renBranchNormalized_midpoint_card G T X.lo X.hi n X.parent (by omega)
  rw [hn] at hm
  have hsub' : X.P.image (RenGraphNetTube.coarsePoint (d:=d) 0 (renDepthRadius (2*n)) (renDepthRadius n)) ⊆ (renBranchNormalizedDescendants G T X.lo X.hi X.parent).image (RenGraphNetTube.coarsePoint 0 (renDepthRadius (2*n)) (renDepthRadius n)) := Finset.image_subset_image hsub
  have hc := Finset.card_le_card hsub'
  rw [hm] at hc
  have hc' : ((X.P.image (RenGraphNetTube.coarsePoint 0 (renDepthRadius (2*n)) (renDepthRadius n))).card:ℝ) ≤ ((renBranchDescendants G T X.lo X.hi X.parent).image (RenGraphNetTube.coarsePoint 0 (renDepthRadius (2*n)) (renDepthRadius n))).card := by exact_mod_cast hc
  exact hc'.trans h

end RenBranchGraphState
end
end Falconer
