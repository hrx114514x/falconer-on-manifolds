import Falconer.RegularActualCells
import Falconer.RegularPhysicalBranching

/-! The analytic class profile is the logarithm of the branching product
from a fixed mesh node to the actual depth-zero spatial root. It is not
the original radial ancestry profile. -/
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Falconer
noncomputable section

def regularMeshProfile (b : ℕ → ℕ) (J i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (J-i), b (i+j)

theorem regularMeshProfile_root (b : ℕ → ℕ) (J : ℕ) :
    regularMeshProfile b J J = 0 := by simp [regularMeshProfile]

theorem regularMeshProfile_branch_product (b : ℕ → ℕ) (J i : ℕ) :
    (∏ j ∈ Finset.range (J-i), (2:ℝ)^(b (i+j))) =
      (2:ℝ)^(regularMeshProfile b J i) := by
  rw [regularMeshProfile,Finset.prod_pow_eq_pow_sum]

theorem regularMeshProfile_split (b : ℕ → ℕ) (J i k : ℕ) (h : i+k ≤ J) :
    regularMeshProfile b J i =
      (∑ j ∈ Finset.range k,b (i+j)) + regularMeshProfile b J (i+k) := by
  unfold regularMeshProfile
  rw [show J-i = k+(J-(i+k)) by omega, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_assoc]

theorem regularMeshProfile_diff (b : ℕ → ℕ) (J i k : ℕ) (h : i+k ≤ J) :
    (regularMeshProfile b J i : ℝ)-(regularMeshProfile b J (i+k) : ℝ) =
      ∑ j ∈ Finset.range k, (b (i+j):ℝ) := by
  rw [regularMeshProfile_split b J i k h,Nat.cast_add,Nat.cast_sum]
  ring

theorem regularMeshProfile_ratio_bounds (b : ℕ → ℕ) (J i k : ℕ)
    (h : i+k ≤ J) {v : ℝ}
    (hlo : ((2:ℝ)^(i+k+1)*(∏ j ∈ Finset.range k, (2:ℝ)^(b (i+j))))⁻¹ ≤ v)
    (hhi : v ≤ (2:ℝ)^(i+1)/(∏ j ∈ Finset.range k, (2:ℝ)^(b (i+j)))) :
    (2:ℝ)^(-(regularMeshProfile b J i:ℝ)+(regularMeshProfile b J (i+k):ℝ)-(J+1)) ≤ v ∧
    v ≤ (2:ℝ)^(-(regularMeshProfile b J i:ℝ)+(regularMeshProfile b J (i+k):ℝ)+(J+1)) := by
  have he := regularMeshProfile_diff b J i k h
  rw [Finset.prod_pow_eq_pow_sum] at hlo hhi
  have he' : (regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+k):ℝ) =
      ((∑ j ∈ Finset.range k,b (i+j) : ℕ):ℝ) := by exact_mod_cast he
  push_cast at he'
  have he'' : (-(regularMeshProfile b J i:ℝ)+(regularMeshProfile b J (i+k):ℝ)) =
      - (∑ j ∈ Finset.range k, (b (i+j):ℝ)) := by linarith
  rw [he'']
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hlo
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_sub (by norm_num : (0:ℝ)<2)] at hhi
  push_cast at hlo hhi
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hh : (i:ℝ)+(k:ℝ) ≤ J := by exact_mod_cast h
      linarith)).trans hlo
  · exact hhi.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have hh : (i:ℝ)+(k:ℝ) ≤ J := by exact_mod_cast h
      linarith [Nat.cast_nonneg (α:=ℝ) k]))

namespace FrostmanCube

variable {d N : ℕ}

def actualMeshBranchBin (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M : ℕ) (ref : GridLeaf d N)
    (j : ℕ) : ℕ :=
  Nat.log 2 (regularLabelChildren s (meshNode depth (j+1)) (meshNode depth j)
    (regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) j) ref).card

theorem actual_mesh_profile_ratio
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)
    (h0 : depth 0 = N) (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l ≤ 1)
    (i k : ℕ) (p r : List (Fin d → Bool)) (hrJ : i+k ≤ J)
    (hi : depth i ≤ N) (hik : depth (i+k) ≤ N)
    (hp : p.length = depth i) (hr : r.length = depth (i+k))
    (hx : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref i p).Nonempty)
    (hy : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref (i+k) r).Nonempty) :
    let b := C.actualMeshBranchBin μ s depth M ref
    let ν := C.actualRegularClassLaw μ s depth M J ref
    let v := (ν (C.descend p).carrier).toReal/(ν (C.descend r).carrier).toReal
    (2:ℝ)^(-(regularMeshProfile b J i:ℝ)+(regularMeshProfile b J (i+k):ℝ)-(J+1)) ≤ v ∧
    v ≤ (2:ℝ)^(-(regularMeshProfile b J i:ℝ)+(regularMeshProfile b J (i+k):ℝ)+(J+1)) := by
  dsimp only
  obtain ⟨hl,hu⟩ := C.actualRegularClassLaw_normalized_mass μ s depth M J ref h0 hdepth hw i k p r hrJ hi hik hp hr hx hy
  exact regularMeshProfile_ratio_bounds (C.actualMeshBranchBin μ s depth M ref) J i k hrJ hl hu

theorem actualMeshBranchBin_physical (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M : ℕ) (ref : GridLeaf d N) (j : ℕ)
    (hmono : depth (j+1) ≤ depth j) (hj : depth j ≤ N) :
    C.actualMeshBranchBin μ s depth M ref j ≤ d*(depth j-depth (j+1)) := by
  unfold actualMeshBranchBin
  apply regular_dyadic_mesh_bin_le
  exact dyadic_labelChildren_card_bound s _ ref hmono hj

/-- Physical branch-count bounds telescope along each descending mesh
segment. The analytic profile has genuine slope between 0 and d. -/
theorem mesh_branch_log_gap (b depth : ℕ → ℕ) (dim i k : ℕ)
    (hmono : ∀ j, depth (j+1) ≤ depth j)
    (hbin : ∀ j, b j ≤ dim*(depth j-depth (j+1))) :
    (∑ j ∈ Finset.range k,b (i+j)) ≤ dim*(depth i-depth (i+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hh := hbin (i+k)
    have hm : depth (i+k+1) ≤ depth (i+k) := hmono _
    have hm' : depth (i+k) ≤ depth i := (antitone_nat_of_succ_le hmono) (by omega)
    calc
      _ ≤ dim*(depth i-depth (i+k)) + dim*(depth (i+k)-depth (i+k+1)) := Nat.add_le_add ih hh
      _ = _ := by rw [← Nat.mul_add, ← Nat.add_assoc]; congr 1; omega


theorem actual_mesh_profile_physical_gap
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)
    (h0 : depth 0 = N) (hmono : ∀ j, depth (j+1) ≤ depth j)
    (i k : ℕ) (h : i+k ≤ J) :
    let b := C.actualMeshBranchBin μ s depth M ref
    0 ≤ (regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+k):ℝ) ∧
    (regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+k):ℝ) ≤
      (d:ℝ)*((depth i:ℝ)-(depth (i+k):ℝ)) := by
  dsimp only
  rw [regularMeshProfile_diff _ J i k h]
  constructor
  · positivity
  · have hh : depth (i+k) ≤ depth i := (antitone_nat_of_succ_le hmono) (by omega)
    have hcap := mesh_branch_log_gap (C.actualMeshBranchBin μ s depth M ref)
      depth d i k hmono (fun j => C.actualMeshBranchBin_physical μ s depth M ref j
        (hmono j) (by
          rw [← h0]
          exact (antitone_nat_of_succ_le hmono) (Nat.zero_le j)))
    exact_mod_cast hcap


/-- Root normalization uses the original full class mass. The root
is occupied because all terminal prefixes at the depth-zero mesh are
empty and the reference leaf is retained. -/
theorem actual_mesh_profile_root_mass
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref : GridLeaf d N)
    (h0 : depth 0 = N) (hJ : depth J = 0)
    (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l ≤ 1)
    (href : ref ∈ s) (i : ℕ) (p : List (Fin d → Bool)) (hiJ : i ≤ J)
    (hp : p.length = depth i)
    (hx : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref i p).Nonempty) :
    let b := C.actualMeshBranchBin μ s depth M ref
    let ν := C.actualRegularClassLaw μ s depth M J ref
    let v := (ν (C.descend p).carrier).toReal/(ν C.carrier).toReal
    (2:ℝ)^(-(regularMeshProfile b J i:ℝ)-(J+1)) ≤ v ∧
    v ≤ (2:ℝ)^(-(regularMeshProfile b J i:ℝ)+(J+1)) := by
  dsimp only
  have hb (j : ℕ) : depth j ≤ N := by
    induction j with
    | zero => rw [h0]
    | succ j ih => exact (hdepth j).trans ih
  have he : i+(J-i)=J := by omega
  have hy : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref (i+(J-i)) []).Nonempty := by
    refine ⟨ref, ?_⟩
    simp [regularFinalLeaves, href, meshNode, he, hJ]
  have hr : ([] : List (Fin d → Bool)).length = depth (i+(J-i)) := by simp [he,hJ]
  have h := C.actual_mesh_profile_ratio μ s depth M J ref h0 hdepth hw i (J-i) p []
    (by omega) (hb i) (hb _) hp hr hx hy
  simpa [he,regularMeshProfile_root,FrostmanCube.descend] using h


/-- Intermediate occupied prefixes have a profile bound for their
actual root-normalized class mass, with one physical mesh-gap loss. -/
theorem actual_mesh_profile_intermediate_mass
    (C : FrostmanCube d) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (s : Finset (GridLeaf d N)) (depth : ℕ → ℕ) (M J : ℕ) (ref l : GridLeaf d N)
    (h0 : depth 0 = N) (hJ : depth J = 0)
    (hdepth : ∀ j, depth (j+1) ≤ depth j)
    (hw : ∀ l ∈ s, ((2:ℝ)^M)⁻¹ ≤ C.originalLeafWeight μ l ∧ C.originalLeafWeight μ l ≤ 1)
    (href : ref ∈ s) (hl : l ∈ s)
    (hlabel : regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J l =
      regularTreeLabel s (fun n => meshNode depth (n+1)) (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref)
    (i t : ℕ) (hi : i+1 ≤ J) (hgap : depth (i+1) < depth i)
    (hlo : depth (i+1) ≤ t) (hhi : t ≤ depth i) :
    let b := C.actualMeshBranchBin μ s depth M ref
    let ν := C.actualRegularClassLaw μ s depth M J ref
    let m := (regularMeshProfile b J (i+1) : ℝ)
    let B := (regularMeshProfile b J i : ℝ)-m
    let e := (J:ℝ)+1+(d:ℝ)*((depth i:ℝ)-(depth (i+1):ℝ))
    let line := regularMeshLine (depth (i+1):ℝ) (depth i:ℝ) m B (t:ℝ)
    let v := (ν (C.descend (l.val.take t)).carrier).toReal/(ν C.carrier).toReal
    (2:ℝ)^(-line-e) ≤ v ∧ v ≤ (2:ℝ)^(-line+e) := by
  dsimp only
  let ν := C.actualRegularClassLaw μ s depth M J ref
  letI : IsFiniteMeasure ν := by dsimp [ν,actualRegularClassLaw]; infer_instance
  let b := C.actualMeshBranchBin μ s depth M ref
  have hd (j : ℕ) : depth j ≤ N := by
    rw [← h0]
    exact (antitone_nat_of_succ_le hdepth) (Nat.zero_le j)
  have hlens (j : ℕ) : (l.val.take (depth j)).length = depth j := meshNode_length depth j l (hd j)
  have hocc (j : ℕ) : (regularFinalLeaves s (meshNode depth)
      (fun l => regularMassBin M (C.originalLeafWeight μ l)) J ref j (l.val.take (depth j))).Nonempty :=
    ⟨l, by simp [regularFinalLeaves,hl,hlabel,meshNode]⟩
  have h1 := C.actual_mesh_profile_root_mass μ s depth M J ref h0 hJ hdepth hw href i
    (l.val.take (depth i)) (by omega) (hlens i) (hocc i)
  have h2 := C.actual_mesh_profile_root_mass μ s depth M J ref h0 hJ hdepth hw href (i+1)
    (l.val.take (depth (i+1))) hi (hlens (i+1)) (hocc (i+1))
  have hB := C.actual_mesh_profile_physical_gap μ s depth M J ref h0 hdepth i 1 hi
  dsimp only at h1 h2 hB
  have hlow : (ν (C.descend (l.val.take (depth i))).carrier).toReal/(ν C.carrier).toReal ≤
      (ν (C.descend (l.val.take t)).carrier).toReal/(ν C.carrier).toReal :=
    div_le_div_of_nonneg_right (C.original_prefix_mass_antitone ν l hhi) ENNReal.toReal_nonneg
  have hhigh : (ν (C.descend (l.val.take t)).carrier).toReal/(ν C.carrier).toReal ≤
      (ν (C.descend (l.val.take (depth (i+1)))).carrier).toReal/(ν C.carrier).toReal :=
    div_le_div_of_nonneg_right (C.original_prefix_mass_antitone ν l hlo) ENNReal.toReal_nonneg
  have he : (regularMeshProfile b J (i+1) : ℝ) +
      ((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)) =
      (regularMeshProfile b J i:ℝ) := by ring
  have hlim := regularMeshLine_intermediate
    (x:=(depth (i+1):ℝ)) (y:=(depth i:ℝ)) (m:=(regularMeshProfile b J (i+1):ℝ))
    (b:=((regularMeshProfile b J i:ℝ)-(regularMeshProfile b J (i+1):ℝ)))
    (d:=(d:ℝ)) (R:=2) (e:=(J:ℝ)+1) (t:=(t:ℝ))
    (by exact_mod_cast hgap) (by norm_num) hB.1 hB.2
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    (by rw [he]; exact h1.1) h2.2 hlow hhigh
  exact hlim


end FrostmanCube
end
end Falconer
