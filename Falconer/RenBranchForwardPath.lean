import Falconer.RenBranchLocalPointProfile

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}

/-- The original bottom-up child bins read in forward depth order.
The path is kept constant after its actual terminal level. -/
def renBranchForwardPath (br : ℕ→ℕ) (m T i : ℕ) : ℝ :=
  (∑ j∈Finset.range (min i m),(br (m-1-j):ℝ))/(T:ℝ)

theorem renBranchForwardPath_zero (br : ℕ→ℕ) (m T : ℕ) :
    renBranchForwardPath br m T 0=0 := by simp [renBranchForwardPath]

theorem renBranchForwardPath_step (br : ℕ→ℕ) (m T i : ℕ) (hT : 0<T)
    (hbr : ∀ j < m,br j≤d*T) :
    0≤renBranchForwardPath br m T (i+1)-renBranchForwardPath br m T i ∧
    renBranchForwardPath br m T (i+1)-renBranchForwardPath br m T i≤d := by
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  by_cases hi : i < m
  · have he1 : min (i+1) m=i+1 := min_eq_left (by omega)
    have he2 : min i m=i := min_eq_left hi.le
    unfold renBranchForwardPath
    rw [he1,he2,Finset.sum_range_succ]
    rw [add_div,add_sub_cancel_left]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hT'.le,?_⟩
    apply (div_le_iff₀ hT').mpr
    exact_mod_cast hbr (m-1-i) (by omega)
  · have he1 : min (i+1) m=m := min_eq_right (by omega)
    have he2 : min i m=m := min_eq_right (by omega)
    simp [renBranchForwardPath,he1,he2]

theorem renBranchForwardPath_Lip (br : ℕ→ℕ) (m T : ℕ) (hT : 0<T)
    (hbr : ∀ j < m,br j≤d*T) :
    ∀ a b:ℕ,a ≤ b → 0≤renBranchForwardPath br m T b-renBranchForwardPath br m T a ∧
      renBranchForwardPath br m T b-renBranchForwardPath br m T a≤(d:ℝ)*((b:ℝ)-a) := by
  intro a b hab
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
      have hh := renBranchForwardPath_step br m T (a+k) hT hbr
      rw [Nat.add_succ]
      have hih := ih (by omega)
      push_cast at hih ⊢
      constructor <;> linarith only [hih.1,hih.2,hh.1,hh.2]

/-- Forward path secants are exactly the original descendant
branch-product exponent, no averaging over different parents. -/
theorem renBranchForwardPath_sub (br : ℕ→ℕ) (m T a b : ℕ)
    (hab : a≤b) (hbm : b ≤ m) (hT : 0<T) :
    (renBranchForwardPath br m T b-renBranchForwardPath br m T a)*(T:ℝ)=
      (∑ j∈Finset.range (b-a),br (m-b+j):ℕ) := by
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  unfold renBranchForwardPath
  rw [min_eq_left hbm,min_eq_left (hab.trans hbm),←sub_div]
  field_simp [hT'.ne']
  have he : b=a+(b-a) := by omega
  conv_lhs => rw [he,Finset.sum_range_add]
  rw [add_sub_cancel_left]
  norm_cast
  have hh := Finset.sum_range_reflect (fun j=>br (m-b+j)) (b-a)
  rw [←hh]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  congr 1
  omega

/-- Original point cube profile gives a lower bound for actual
occupied coarse cells: every fine original cell is assigned to its
unique true coarse parent. -/
theorem renBranch_coarse_card_lower (basis : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (o : Fin d→ℝ) (N n : ℕ) (hn : n≤N) (G : Finset (Fin d→ℤ)) (hG : G.Nonempty)
    (K t : ℝ) (hpoint : renGraphPointProfile basis (renDepthRadius N) o G K t) :
    1≤K*((G.image (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n))).card:ℝ)*
      renDepthRadius n^t := by
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let π := RenGraphNetTube.coarsePoint o δ Δ
  let Q := G.image π
  have hδ : 0<δ := renDepthRadius_pos N
  have hΔ : 0<Δ := renDepthRadius_pos n
  have hδΔ : δ≤Δ := renDepthRadius_anti hn
  have hΔ1 : Δ≤1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hGpos : 0<(G.card:ℝ) := by exact_mod_cast hG.card_pos
  have hF (q : Fin d→ℤ) (hq : q∈Q) :
      ((G.filter fun p=>π p=q).card:ℝ)≤K*G.card*Δ^t := by
    let c := RenGraphNetTube.gridPoint o Δ q
    have hsub : G.filter (fun p=>π p=q)⊆G.filter (fun p=>
        (renPhysicalCell basis o δ p ∩ {x | ∀ i,c i≤basis.repr x i ∧ basis.repr x i<c i+Δ}).Nonempty) := by
      intro p hp
      obtain ⟨hpG,hq⟩ := Finset.mem_filter.mp hp
      let x := renSampleCellCorner basis o δ p
      have hx : x∈renPhysicalCell basis o δ p := by
        apply (renPhysicalCell_iff basis o hδ p x).mpr
        intro i
        rw [show basis.repr x i=RenGraphNetTube.gridPoint o δ p i from renGraphLift_coord _ _ _]
        exact ⟨le_rfl,by linarith⟩
      have hh := renBranch_physical_cell_subset basis hn o p hx
      change x∈renPhysicalCell basis o Δ (π p) at hh
      rw [hq] at hh
      exact Finset.mem_filter.mpr ⟨hpG,x,hx,(renPhysicalCell_iff basis o hΔ q x).mp hh⟩
    have hh := hpoint c Δ hδΔ hΔ1
    exact (by exact_mod_cast Finset.card_le_card hsub : ((G.filter fun p=>π p=q).card:ℝ)≤_).trans hh
  have hsum : (G.card:ℝ)=∑ q∈Q,((G.filter fun p=>π p=q).card:ℝ) := by
    have hh := Finset.sum_fiberwise_of_maps_to (show ∀ p∈G,π p∈Q from fun p hp=>Finset.mem_image_of_mem _ hp)
      (fun _=>1:(Fin d→ℤ)→ℝ)
    simpa using hh.symm
  apply (le_of_mul_le_mul_right _ hGpos)
  calc
    _ = (G.card:ℝ) := one_mul _
    _ = _ := hsum
    _ ≤ ∑ _q∈Q,K*G.card*Δ^t := Finset.sum_le_sum hF
    _ = _ := by simp [Q,nsmul_eq_mul]; ring

/-- Global original point Frostman law forces the original uniform
branching path above its linear lower slope. One bit per block and
the original profile exponent are the only losses. -/
theorem renBranchForwardPath_prefix (basis : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (o : Fin d→ℝ) (G : Finset (Fin d→ℤ)) (hG : G.Nonempty)
    (m T : ℕ) (hT : 0<T) (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ q∈G.image (renBranchAddr T (n+1)),
      2^(br n)≤(renBranchDescendants G T n (n+1) q).card ∧
      (renBranchDescendants G T n (n+1) q).card≤2^(br n+1))
    (q : Fin d→ℤ) (hroot : ∀ p∈G,renBranchAddr T m p=q)
    (K t E : ℝ) (hK : 1≤K) (ht : 0≤t) (hE : K≤(2:ℝ)^E)
    (hpoint : renGraphPointProfile basis (renDepthRadius (T*m)) o G K t) :
    ∀ i ≤ m,t*(i:ℝ)-(E+(i:ℝ))/(T:ℝ)≤renBranchForwardPath br m T i := by
  intro i hi
  let c := m-i
  have hcm : c ≤ m := Nat.sub_le _ _
  have hci : c+i=m := Nat.sub_add_cancel hi
  let N := T*m
  let n := T*i
  have hn : n≤N := Nat.mul_le_mul_left T hi
  have hQ : G.image (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n))=
    renBranchDescendants G T c m q := by
    rw [show RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n)=renBranchAddr T c by
      funext p
      rw [renBranch_coarsePoint_eq hn]
      have he : N-n=T*c := by unfold N n c; exact (Nat.mul_sub _ _ _).symm
      rw [he]
      ext j; simp [renBranchAddr]]
    unfold renBranchDescendants
    rw [show G.filter (fun p=>renBranchAddr T m p=q)=G from Finset.filter_eq_self.mpr hroot]
  have hGn := hG
  obtain ⟨p,hp⟩ := hG
  have hq : q∈G.image (renBranchAddr T m) := Finset.mem_image.mpr ⟨p,hp,hroot p hp⟩
  have hC := renBranchDescendants_bounds G T m br hbr c i (by rw [hci]) q (by rwa [hci])
  rw [hci] at hC
  have hUpper : ((renBranchDescendants G T c m q).card:ℝ)≤(2:ℝ)^((∑ j∈Finset.range i,br (c+j))+i) := by exact_mod_cast hC.2
  have hLower := renBranch_coarse_card_lower basis o N n hn G hGn K t hpoint
  rw [hQ] at hLower
  have hδ : 0<renDepthRadius n := renDepthRadius_pos _
  have hpow : 1≤(2:ℝ)^E*(2:ℝ)^((∑ j∈Finset.range i,br (c+j))+i)*renDepthRadius n^t :=
    hLower.trans (mul_le_mul_of_nonneg_right (mul_le_mul hE hUpper (Nat.cast_nonneg _) (by positivity)) (Real.rpow_nonneg hδ.le _))
  rw [renBranch_depth_rpow n t,←Real.rpow_natCast,
    ←Real.rpow_add (by norm_num : 0<(2:ℝ)),←Real.rpow_add (by norm_num : 0<(2:ℝ))] at hpow
  have hExp : 0≤E+(((∑ j∈Finset.range i,br (c+j))+i:ℕ):ℝ)+(-(n:ℝ)*t) := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
    simpa using hpow
  have hPath := renBranchForwardPath_sub br m T 0 i (Nat.zero_le _) hi hT
  rw [renBranchForwardPath_zero,sub_zero,Nat.sub_zero] at hPath
  change renBranchForwardPath br m T i*(T:ℝ)= (∑ j∈Finset.range i,br (c+j):ℕ) at hPath
  push_cast at hExp hPath
  rw [←hPath] at hExp
  have hT' : 0<(T:ℝ) := by exact_mod_cast hT
  apply (le_of_mul_le_mul_right _ hT')
  rw [sub_mul,div_mul_cancel₀ _ hT'.ne']
  unfold n at hExp
  push_cast at hExp
  nlinarith only [hExp]

end
end Falconer
