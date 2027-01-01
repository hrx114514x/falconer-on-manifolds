import Falconer.RenBranchLocalPointProfile

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}

/-- A change between any two actual dyadic address depths has bounded
local multiplicity, with exactly the ambient integer branching cost. -/
theorem renBranch_coarse_image_card (P : Finset (Fin d→ℤ)) (T k : ℕ) :
    P.card≤2^(T*k*d)*(P.image (renBranchAddr T k)).card := by
  let π := renBranchAddr (d:=d) T k
  let Q := P.image π
  have hF (q : Fin d→ℤ) (hq : q∈Q) :
      (P.filter fun p=>π p=q).card≤2^(T*k*d) := by
    apply renBranchAddr_child_card (T*k)
    intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    convert hh using 1
    ext i
    simp [π,renBranchAddr]
  have hsum := Finset.sum_fiberwise_of_maps_to (show ∀ p∈P,π p∈Q from fun p hp=>Finset.mem_image_of_mem _ hp)
    (fun _=>1:(Fin d→ℤ)→ℕ)
  calc
    _ = ∑ q∈Q,(P.filter fun p=>π p=q).card := by simpa using hsum.symm
    _ ≤ ∑ _q∈Q,2^(T*k*d) := Finset.sum_le_sum hF
    _ = _ := by simp [Q,π,mul_comm]

/-- A regular local descendant family has an actual occupied coarse
midpoint upper bound. The exact midpoint need not coincide with a
block boundary; a single fixed-width child multiplicity is paid. -/
theorem renBranchDescendants_regular_midpoint
    (G : Finset (Fin d→ℤ)) (T m a b : ℕ) (hab : a≤b) (hbm : b ≤ m)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ q∈G.image (renBranchAddr T (n+1)),
      2^(br n)≤(renBranchDescendants G T n (n+1) q).card ∧
      (renBranchDescendants G T n (n+1) q).card≤2^(br n+1))
    (q : Fin d→ℤ) (hq : q∈G.image (renBranchAddr T b))
    (s E : ℝ) (hs : 0≤s) (hE : 0≤E)
    (hupper : ∀ c, a ≤ c → c≤b →
      (∑ j∈Finset.range (b-c),br (c+j):ℕ)≤s*((T*(b-c):ℕ):ℝ)+E)
    (n : ℕ) (hn : T*(b-a)=2*n) (o : Fin d→ℝ) :
    let δ := renDepthRadius (2*n)
    let Δ := renDepthRadius n
    let P := renBranchDescendants G T a b q
    ((P.image (RenGraphNetTube.coarsePoint o δ Δ)).card:ℝ)≤
      (2:ℝ)^(T*d+(b-a))*(2:ℝ)^E*Δ^(-s) := by
  dsimp only
  let P := renBranchDescendants G T a b q
  let c := b-((b-a)/2)
  have hac : a≤c := by unfold c; omega
  have hcb : c≤b := Nat.sub_le _ _
  let k := T*(b-c)
  have hk : k≤n := by
    have he : b-c=(b-a)/2 := by unfold c; omega
    unfold k
    rw [he]
    have hh : ((b-a)/2)*2≤b-a := Nat.div_mul_le_self _ _
    have hmul := Nat.mul_le_mul_left T hh
    rw [←Nat.mul_assoc,hn] at hmul
    omega
  have hnk : n-k≤T := by
    have he : b-c=(b-a)/2 := by unfold c; omega
    have hh : b-a≤((b-a)/2)*2+1 := by omega
    have hmul := Nat.mul_le_mul_left T hh
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_one,hn,←he] at hmul
    change 2*n≤k*2+T at hmul
    omega
  let Q := P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n))
  let R := P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius k))
  have hR : R=renBranchDescendants G T c b q := by
    unfold R
    rw [show (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius k))=
      renBranchAddr T (c-a) by
      funext p
      rw [renBranch_coarsePoint_eq (by omega)]
      have he : 2*n-k=T*(c-a) := by
        unfold k
        rw [←hn,←Nat.mul_sub]
        congr 1
        omega
      rw [he]
      ext i; simp [renBranchAddr]]
    exact renBranchDescendants_image G T a c b hac hcb q
  have hQR : Q.image (renBranchAddr 1 (n-k))=R := by
    unfold Q R
    rw [Finset.image_image]
    apply Finset.image_congr
    intro p hp
    rw [Function.comp_apply,renBranch_coarsePoint_eq (by omega),renBranch_coarsePoint_eq (by omega),
      renBranchAddr_add]
    have he : (2*n-n)+(n-k)=2*n-k := by omega
    rw [he]
  have hQ : Q.card≤2^(T*d)*R.card := by
    have hh := renBranch_coarse_image_card Q 1 (n-k)
    rw [hQR,one_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d hnk)))
  have hRc : R.card≤2^((∑ j∈Finset.range (b-c),br (c+j))+(b-c)) := by
    rw [hR]
    have hh := renBranchDescendants_bounds G T m br hbr c (b-c) (by omega)
    rw [Nat.add_sub_of_le hcb] at hh
    exact (hh q hq).2
  have hExp : ((∑ j∈Finset.range (b-c),br (c+j):ℕ):ℝ)+(b-c:ℕ)≤
      (s*(n:ℝ)+E)+(b-a:ℕ) := by
    have hh := hupper c hac hcb
    change _≤s*(k:ℝ)+E at hh
    have hk' : (k:ℝ)≤n := by exact_mod_cast hk
    have hh' := mul_le_mul_of_nonneg_left hk' hs
    have hlen : ((b-c:ℕ):ℝ)≤((b-a:ℕ):ℝ) := by exact_mod_cast (show b-c≤b-a by omega)
    linarith only [hh,hh',hlen]
  have hRc' : (R.card:ℝ)≤(2:ℝ)^(s*(n:ℝ)+E+((b-a:ℕ):ℝ)) := by
    calc
      _ ≤ (2:ℝ)^((∑ j∈Finset.range (b-c),br (c+j))+(b-c)) := by exact_mod_cast hRc
      _ = (2:ℝ)^(((∑ j∈Finset.range (b-c),br (c+j):ℕ):ℝ)+(b-c:ℕ)) := by
        rw [←Nat.cast_add,Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
  calc
    _ ≤ (2:ℝ)^(T*d)*R.card := by exact_mod_cast hQ
    _ ≤ (2:ℝ)^(T*d)*(2:ℝ)^(s*(n:ℝ)+E+((b-a:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hRc' (by positivity)
    _ = _ := by
      rw [renBranch_depth_rpow n (-s),show -(n:ℝ)*(-s)=s*(n:ℝ) by ring,Real.rpow_add (by norm_num : 0<(2:ℝ)),
        Real.rpow_add (by norm_num : 0<(2:ℝ)),Real.rpow_natCast,pow_add]
      ring

end
end Falconer
