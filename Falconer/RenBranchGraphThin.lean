import Falconer.RenBranchWeightedThin
import Falconer.RenBranchGraphStageProfile

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
namespace RenBranchGraphState
local notation "Euc" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1000000 in
/-- Select a genuinely reduced original local branch tree while
keeping the actual pointwise tube degrees, rank plate profiles,
physical graph tags and geometry unchanged. The retained selected
point set need not itself be uniformly branching: it retains a
controlled fraction of the new exact reduced raw tree. -/
theorem thin_actual
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ)
    (br red : ℕ→ℕ)
    (hbr : ∀ i < m,∀ z∈G.image (renBranchAddr T (i+1)),
      2^(br i)  ≤  (renBranchDescendants G T i (i+1) z).card ∧
      (renBranchDescendants G T i (i+1) z).card  ≤  2^(br i+1))
    (hred : ∀ i < m,red i ≤ br i)
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m rank q κ) :
    let k := X.hi-X.lo
    ∃ H : Finset (Fin d→ℤ), ∃ Y : RenBranchGraphState d,
      Y.Valid basis H T k rank q κ ∧
      Y.lo=0 ∧ Y.hi=k ∧ Y.parent=X.parent ∧
      Y.P ⊆ X.P ∧ Y.S=X.S ∧ Y.F=X.F ∧ Y.D=X.D ∧
      Y.B=X.B ∧ Y.C=X.C ∧ Y.Kt=X.Kt ∧
      Y.Kp=X.Kp*(2:ℝ)^k ∧
      (∀ i < k,∀ u∈H.image (renBranchAddr T (i+1)),
        2^(red (X.lo+i))  ≤  (renBranchDescendants H T i (i+1) u).card ∧
        (renBranchDescendants H T i (i+1) u).card  ≤  2^(red (X.lo+i)+1)) ∧
      Y.ratio=X.ratio := by
  dsimp only
  let a := X.lo
  let b := X.hi
  let k := b-a
  let R := renBranchDescendants G T a b X.parent
  let norm := renBranchNormalize T a b X.parent
  let f := fun x : Fin d→ℤ=>if norm x∈X.P then (1:ℝ) else 0
  have hf (x) : 0 ≤ f x := by unfold f; split <;> norm_num
  have hp := original_parent_mem basis G T m rank q κ X hX
  obtain ⟨hlo,hhi,hB,hC,hKp,hKt,hGeom,hsub,hSize,hPlate,hPlateM⟩ := hX
  have hak : a+k=b := by unfold a b k; omega
  obtain ⟨H,hHsub,hHn,hHcard,hHbr,hHavg⟩ := renBranch_weighted_thin G T m br red hbr hred f hf a k (by rwa [hak]) X.parent (by rwa [hak])
  rw [hak] at hHsub hHavg
  let P' := (H.image norm)∩X.P
  have hPsub : P' ⊆ X.P := Finset.inter_subset_right
  have hnorm : Function.Injective norm := renBranchNormalize_injective T a b X.parent
  have hmass (S : Finset (Fin d→ℤ)) : ∑ x∈S,f x=((S.image norm∩X.P).card:ℝ) := by
    unfold f
    have he : (∑ x∈S.image norm,(if x∈X.P then (1:ℝ) else 0))=∑ x∈S,if norm x∈X.P then (1:ℝ) else 0 := Finset.sum_image (fun x hx y hy hxy=>hnorm hxy)
    rw [←he,←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj]
    congr 1
  have hRaw : ((R.image norm∩X.P):Finset (Fin d→ℤ))=X.P := Finset.inter_eq_right.mpr hsub
  have hRawMass : ∑ x∈R,f x=(X.P.card:ℝ) := by rw [hmass,hRaw]
  have hHMass : ∑ x∈H,f x=(P'.card:ℝ) := hmass H
  have hHcardR : (H.card:ℝ)=(2:ℝ)^(∑ i∈Finset.range k,red (a+i)) := by exact_mod_cast hHcard
  have hRawLower := (renBranchDescendants_bounds G T m br hbr a k (by rwa [hak]) X.parent (by rwa [hak])).1
  rw [hak] at hRawLower
  have hRawLower' : (2:ℝ)^(∑ i∈Finset.range k,br (a+i)) ≤ R.card := by exact_mod_cast hRawLower
  have hRawSize : (R.card:ℝ) ≤ X.Kp*X.P.card := by
    rw [←renBranchNormalizedDescendants_card G T a b X.parent]
    exact hSize
  have hRmass' : (2:ℝ)^((∑ i∈Finset.range k,br (a+i))+k) ≤ X.Kp*2^k*X.P.card := by
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_right (hRawLower'.trans hRawSize) (by positivity : 0 ≤ (2:ℝ)^k)).trans_eq (by ring)
  have hKeep : (H.card:ℝ) ≤ X.Kp*2^k*P'.card := by
    rw [hHcardR]
    have hPpos : 0 < (X.P.card:ℝ) := by exact_mod_cast hGeom.1.card_pos
    apply (le_of_mul_le_mul_right _ hPpos)
    calc
      _  ≤  (2:ℝ)^((∑ i∈Finset.range k,br (a+i))+k)*(P'.card:ℝ) := by
        rw [←hHMass,←hRawMass]
        exact hHavg
      _  ≤  (X.Kp*2^k*X.P.card)*(P'.card:ℝ) := mul_le_mul_of_nonneg_right hRmass' (Nat.cast_nonneg _)
      _ = _ := by ring
  have hP'n : P'.Nonempty := by
    apply Finset.card_pos.mp
    by_cases hpos : 0 < P'.card
    · exact hpos
    · have hz : P'.card=0 := by omega
      rw [hz,Nat.cast_zero,mul_zero] at hKeep
      exact False.elim ((not_le_of_gt (by exact_mod_cast hHn.card_pos : 0 < (H.card:ℝ))) hKeep)
  have hTop (x) (hx : x∈H) : renBranchAddr T k x=X.parent := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp (hHsub hx)
    rw [renBranchAddr_add,hak]
    exact (Finset.mem_filter.mp hy).2
  have hHraw : renBranchDescendants H T 0 k X.parent=H := by
    unfold renBranchDescendants
    rw [show H.filter (fun x=>renBranchAddr T k x=X.parent)=H from Finset.filter_true_of_mem hTop]
    ext x
    simp [renBranchAddr_zero]
  have hNormLocal : renBranchNormalizedDescendants H T 0 k X.parent=H.image norm := by
    unfold renBranchNormalizedDescendants
    rw [hHraw]
    congr 1
  let Y : RenBranchGraphState d := ⟨0,k,X.parent,P',X.S,X.F,X.D,X.B,X.C,X.Kp*2^k,X.Kt⟩
  have hYP : Y.P  ⊆  renBranchNormalizedDescendants H T Y.lo Y.hi Y.parent := by
    change P' ⊆ renBranchNormalizedDescendants H T 0 k X.parent
    rw [hNormLocal]
    exact Finset.inter_subset_left
  have hYSize : ((renBranchNormalizedDescendants H T Y.lo Y.hi Y.parent).card:ℝ) ≤ Y.Kp*Y.P.card := by
    change ((renBranchNormalizedDescendants H T 0 k X.parent).card:ℝ) ≤ X.Kp*2^k*P'.card
    rw [hNormLocal,Finset.card_image_of_injective _ hnorm]
    exact hKeep
  have hYvalid : Y.Valid basis H T k rank q κ := by
    refine ⟨Nat.zero_le _,le_rfl,hB,hC,one_le_mul_of_one_le_of_one_le hKp (one_le_pow₀ (by norm_num)),hKt,?_,hYP,hYSize,?_,?_⟩
    · exact ⟨hP'n,hGeom.2.1,fun p hp=>hGeom.2.2.1 p (hPsub hp),hGeom.2.2.2.1,fun p hp=>hGeom.2.2.2.2 p (hPsub hp)⟩
    · intro p hp
      exact hPlate p (hPsub hp)
    · intro p hp
      exact hPlateM p (hPsub hp)
  refine ⟨H,Y,hYvalid,rfl,rfl,rfl,hPsub,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro i hi u hu
  change 2^(red (a+i)) ≤ (renBranchDescendants H T i (i+1) u).card ∧ (renBranchDescendants H T i (i+1) u).card ≤ 2^(red (a+i)+1)
  rw [hHbr i hi u hu]
  exact ⟨le_rfl,pow_le_pow_right₀ (by norm_num) (by omega)⟩

end RenBranchGraphState
end
end Falconer
