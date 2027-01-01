import Falconer.RegularTreeLabels
import Falconer.RenGraphZoomGeometry

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators

/-- Bottom-up bin selection keeps a large original leaf class and
simultaneously controls occupied child counts in every original
selected parent. No new leaf is introduced. -/
theorem renUniformBranching_select {L K : Type*} [DecidableEq L] [DecidableEq K]
    (S : Finset L) (hS : S.Nonempty) (P D : ℕ→L→K) (m B : ℕ)
    (hnest : ∀ n x y, P n x=P n y → ∀ i ≥ n,P i x=P i y)
    (hB : ∀ n x, x∈S → Nat.log 2
      (regularLabelChildren S (P n) (D n) (regularTreeLabel S P D (fun _=>0) n) x).card≤B) :
    ∃ G⊆S, G.Nonempty ∧ S.card≤(B+1)^m*G.card ∧
      ∃ a∈G, ∀ n < m, ∀ x∈G,
        let k := Nat.log 2 (regularLabelChildren S (P n) (D n)
          (regularTreeLabel S P D (fun _=>0) n) a).card
        2^k≤((G.filter fun y=>P n y=P n x).image (D n)).card ∧
        ((G.filter fun y=>P n y=P n x).image (D n)).card<2^(k+1) ∧ k≤B := by
  let f := regularTreeLabel S P D (fun _=>0) m
  let F := S.image f
  let C := fun z : List ℕ=>S.filter (fun x=>f x=z)
  have hF : F.Nonempty := hS.image _
  have hFc : F.card≤(B+1)^m := by
    simpa [F,f] using regularTreeLabel_count_le S P D (fun _=>0) 0 B (fun _ _=>le_rfl) hB m
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image F (fun z=>(C z).card) hF
  let G := C z
  obtain ⟨a,haS,haz⟩ := Finset.mem_image.mp hz
  have haG : a∈G := Finset.mem_filter.mpr ⟨haS,haz⟩
  have hGc : S.card≤(B+1)^m*G.card := by
    calc
      _ = ∑ x∈F,(C x).card := by
        have he := Finset.sum_fiberwise_of_maps_to (show ∀ x∈S, f x∈F from fun x hx=>Finset.mem_image_of_mem _ hx)
          (fun _=>1: L→ℕ)
        simpa [C] using he.symm
      _ ≤ ∑ _x∈F,G.card := Finset.sum_le_sum (fun x hx=>hmax x hx)
      _ = F.card*G.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hFc
  refine ⟨G,Finset.filter_subset _ _,⟨a,haG⟩,hGc,a,haG,?_⟩
  intro n hn x hx
  obtain ⟨hxS,hxz⟩ := Finset.mem_filter.mp hx
  have hlabel : f a=f x := haz.trans hxz.symm
  have hh := regularTreeLabel_final_branching_bin S P D (fun _=>0) (show n+1 ≤ m by omega)
    (fun x y hp i hi _=>hnest n x y hp i hi) hxS hlabel
  have hchildren : (G.filter fun y=>P n y=P n x).image (D n)=
      regularLabelChildren S (P n) (D n) f x := by
    unfold regularLabelChildren regularLabelGroup
    congr 1
    ext y
    simp only [G,C,Finset.mem_filter]
    rw [hxz]
    tauto
  rw [hchildren]
  exact ⟨hh.1,hh.2,hB n a haS⟩

/-- Exact bottom-up dyadic graph addresses. Increasing n means wider
actual point cells. -/
def renBranchAddr {d : ℕ} (T n : ℕ) (p : Fin d→ℤ) : Fin d→ℤ :=
  fun i=>p i/(2^(T*n):ℤ)

theorem renBranchAddr_zero {d : ℕ} (T : ℕ) (p : Fin d→ℤ) : renBranchAddr T 0 p=p := by
  ext i
  simp [renBranchAddr]

theorem renBranchAddr_add {d : ℕ} (T n k : ℕ) (p : Fin d→ℤ) :
    renBranchAddr T k (renBranchAddr T n p)=renBranchAddr T (n+k) p := by
  ext i
  unfold renBranchAddr
  rw [Int.ediv_ediv_eq_ediv_mul _ (by positivity : 0≤(2^(T*n):ℤ)),←pow_add,Nat.mul_add]

theorem renBranchAddr_nested {d : ℕ} (T n i : ℕ) (hni : n ≤ i) (p z : Fin d→ℤ)
    (h : renBranchAddr T n p=renBranchAddr T n z) :
    renBranchAddr T i p=renBranchAddr T i z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hni
  rw [←renBranchAddr_add,←renBranchAddr_add,h]

/-- A width 2^T parent has at most 2^(Td) actual child addresses. -/
theorem renBranchAddr_child_card {d : ℕ} (T : ℕ) (S : Finset (Fin d→ℤ)) (q : Fin d→ℤ)
    (hS : ∀ p∈S,renBranchAddr T 1 p=q) : S.card≤2^(T*d) := by
  let M := (2^T:ℕ)
  have hm : 0<M := by positivity
  let f : Fin d→ℤ → Fin M := fun _ z=>⟨(z%(M:ℤ)).toNat,by
    have hh := Int.emod_lt_of_pos z (by exact_mod_cast hm : 0<(M:ℤ))
    exact (Int.toNat_lt'' hm.ne').2 hh⟩
  let g := fun p : Fin d→ℤ=>fun i=>f i (p i)
  have hInj : Set.InjOn g S := by
    intro p hp z hz he
    ext i
    have hq : p i/(M:ℤ)=z i/(M:ℤ) := by
      have hh := congrFun ((hS p hp).trans (hS z hz).symm) i
      simpa [renBranchAddr,M] using hh
    have hm1 := congrArg Fin.val (congrFun he i)
    have hpmod : 0≤p i%(M:ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    have hzmod : 0≤z i%(M:ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
    change (p i%(M:ℤ)).toNat=(z i%(M:ℤ)).toNat at hm1
    have hmod : p i%(M:ℤ)=z i%(M:ℤ) := by
      have H := congrArg (fun n:ℕ=>(n:ℤ)) hm1
      simpa [Int.toNat_of_nonneg hpmod,Int.toNat_of_nonneg hzmod] using H
    have hp' := Int.emod_add_ediv (p i) (M:ℤ)
    have hz' := Int.emod_add_ediv (z i) (M:ℤ)
    rw [hq,hmod] at hp'
    exact hp'.symm.trans hz'
  calc
    _ = (S.image g).card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ (Finset.univ : Finset (Fin d→Fin M)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = _ := by simp [M,←pow_mul]

/-- Exact occupied address hierarchy admits the generic original
regularization with no more than dT+1 bins at each block. -/
theorem renBranchAddr_uniform_select {d : ℕ} (T m : ℕ) (S : Finset (Fin d→ℤ)) (hS : S.Nonempty) :
    ∃ G⊆S,G.Nonempty ∧ S.card≤(d*T+1)^m*G.card ∧
      ∃ b : ℕ→ℕ, ∀ n < m, b n≤d*T ∧
        ∀ q∈G.image (renBranchAddr T (n+1)),
          2^(b n)≤((G.filter fun p=>renBranchAddr T (n+1) p=q).image (renBranchAddr T n)).card ∧
          ((G.filter fun p=>renBranchAddr T (n+1) p=q).image (renBranchAddr T n)).card<2^(b n+1) := by
  let P := fun n=>renBranchAddr (d:=d) T (n+1)
  let D := renBranchAddr (d:=d) T
  have hn : ∀ n x y, P n x=P n y → ∀ i ≥ n,P i x=P i y := by
    intro n x y h i hi
    exact renBranchAddr_nested T (n+1) (i+1) (by omega) x y h
  have hB : ∀ n x, x∈S → Nat.log 2
      (regularLabelChildren S (P n) (D n) (regularTreeLabel S P D (fun _=>0) n) x).card≤d*T := by
    intro n x hx
    have hcap := renBranchAddr_child_card T
      (regularLabelChildren S (P n) (D n) (regularTreeLabel S P D (fun _=>0) n) x) (P n x) (by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      have hparent := (Finset.mem_filter.mp hp).2.1
      unfold D P at *
      rw [renBranchAddr_add]
      simpa using hparent)
    rw [Nat.mul_comm T d] at hcap
    exact (Nat.log_mono_right hcap).trans_eq (Nat.log_pow (by decide : 1<2) _)
  obtain ⟨G,hG,hGn,hsize,a,ha,hbranch⟩ := renUniformBranching_select S hS P D m (d*T) hn hB
  let b := fun n=>Nat.log 2 (regularLabelChildren S (P n) (D n)
        (regularTreeLabel S P D (fun _=>0) n) a).card
  refine ⟨G,hG,hGn,hsize,b,?_⟩
  intro n hn
  refine ⟨hB n a (hG ha),?_⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  exact ⟨(hbranch n hn x hx).1,(hbranch n hn x hx).2.1⟩

end
end Falconer
