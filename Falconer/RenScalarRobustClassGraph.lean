import Falconer.RenScalarRobustPopularGraph
import Falconer.RenScalarClassBalance
import Falconer.RenScalarClassFrostman

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000
variable {ι ω : Type*} [Fintype ι] [Fintype ω]

/-- The true regular dyadic class counting law has a relative ball
cap inherited directly from its original weights and retained mass. -/
theorem renDyadicClass_relative_ball (w x : ι → ℝ) (hw : ∀i,0 ≤ w i) (J : ℕ)
    (label : ι → Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i ≤ renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1) < w i ∧ w i ≤ renDyadicWeightFloor (label i).val)
    (j : Fin (J+1)) (hj : j.val≠J) {m r C : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) (hmass : m ≤ ∑i,renMassPart w label j i)
    (hball : ∀c,renFiniteBallMass w x r c ≤ C) (c : ℝ) :
    let I : Finset {i : ι // label i=j} := Finset.univ.filter (fun i : {i : ι // label i=j}=>|x (i:ι)-c| ≤ r)
    (I.card:ℝ) ≤ (2*C/m)*(Fintype.card {i : ι // label i=j}:ℝ) := by
  dsimp only
  let I : Finset {i : ι // label i=j} := Finset.univ.filter (fun i : {i : ι // label i=j}=>|x (i:ι)-c| ≤ r)
  let U := renDyadicWeightFloor j.val
  let L := renDyadicWeightFloor (j.val+1)
  let N := (Fintype.card {i : ι // label i=j}:ℝ)
  have hL : 0 < L := renDyadicWeightFloor_pos _
  have hU : U=2*L := renDyadicWeightFloor_succ _
  have Hm : m ≤ U*N := hmass.trans (renDyadicWeight_class_size w J label hlabel j hj).2
  let S := I.image (fun i : {i : ι // label i=j}=>(i:ι))
  have hI : L*(I.card:ℝ) ≤ ∑i∈I,w i := by
    calc
      _ = ∑_i∈I,L := by simp [nsmul_eq_mul,mul_comm]
      _  ≤  _ := by
        apply Finset.sum_le_sum
        intro i _
        have H := hlabel (i:ι)
        rw [i.property,if_neg hj] at H
        exact H.1.le
  have hsum : (∑i∈S,w i)=∑i∈I,w i := by
    unfold S
    rw [Finset.sum_image]
    exact fun a _ b _ he=>Subtype.ext he
  have hsub : S⊆Finset.univ.filter (fun i=>|x i-c| ≤ r) := by
    intro i hi
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj').2⟩
  have hsum' : ∑i∈I,w i ≤ C := by
    rw [←hsum]
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>hw i)).trans
    rw [Finset.sum_filter]
    exact hball c
  have H := hI.trans hsum'
  rw [hU] at Hm
  have H' : m*(I.card:ℝ) ≤ 2*C*N := by
    calc
      _  ≤  2*L*N*I.card := mul_le_mul_of_nonneg_right Hm (Nat.cast_nonneg _)
      _ = 2*N*(L*I.card) := by ring
      _  ≤  2*N*C := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by ring
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hm).mpr
  change (I.card:ℝ)*m ≤ _
  rw [mul_comm (I.card:ℝ)]
  exact H'.trans_eq (by ring)

/-- Each selected good original slope admits a large graph of genuine
regular class endpoints with a small projected covering number.
The graph is allowed to depend on the original slope; no common
rectangle or BSG step is assumed. -/
theorem renDyadicClass_mask_popularGraph (w x : ι → ℝ) (hw : ∀i,0 ≤ w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι → Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i ≤ renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1) < w i ∧ w i ≤ renDyadicWeightFloor (label i).val)
    (p : Fin (J+1)×Fin (J+1)) (hp1 : p.1.val≠J) (hp2 : p.2.val≠J)
    [Nonempty {i : ι // label i=p.1}] [Nonempty {j : ι // label j=p.2}]
    {h η y b : ℝ} (hh : 0 < h) (hη : 0 < η) (hη16 : η ≤ 16)
    (hC : 0 < renCollisionMass w x h 0)
    (hb : 0 < b) (hb1 : b ≤ 1) (hy : b ≤ |y|)
    (hsep : ∀i j,i≠j → h ≤ |x i-x j|)
    (H : η*renCollisionMass w x h 0 ≤
      renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0) :
    let K := 16/η
    let D : ℝ := ((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)
    let M := (Fintype.card {i : ι // label i=p.1}:ℝ)
    let N := (Fintype.card {j : ι // label j=p.2}:ℝ)
    ∃ G : Finset ({i : ι // label i=p.1}×{j : ι // label j=p.2}),
      M*N/(2*K*D) ≤ G.card ∧
      (renBSGBallNum h (G.image (fun q=>x q.1+y*x q.2):Set ℝ):ℝ) ≤
        2*K*D*Real.sqrt (M*N) := by
  dsimp only
  let K := 16/η
  let h' := b*h/2
  let C' := 2/b
  have hh' : 0 < h' := by positivity
  have hK : 1 ≤ K := (le_div_iff₀ hη).mpr (by linarith)
  have hh2 : 2*h' ≤ h := by dsimp [h']; nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hh.le]
  have hx' : ∀i j : {i : ι // label i=p.1},i≠j → h' ≤ |x i-x j| := by
    intro i j hij
    apply le_trans (show h' ≤ h by linarith)
    apply hsep
    exact fun he=>hij (Subtype.ext he)
  have hy' : ∀i j : {i : ι // label i=p.2},i≠j → h' ≤ |y*x i-y*x j| := by
    intro i j hij
    rw [←mul_sub,abs_mul]
    apply le_trans (show h' ≤ b*h by dsimp [h']; nlinarith [mul_pos hb hh])
    exact mul_le_mul hy (hsep _ _ (fun he=>hij (Subtype.ext he))) hh.le (abs_nonneg y)
  have H' := renDyadicCollision_unweighted w x hw ht J label hlabel p hp1 hp2 hh hη hC H
  have hch : C'*h'=h := by dsimp [C',h']; field_simp [hb.ne']; ring
  have HE : (((Fintype.card {i : ι // label i=p.1}:ℝ)*
      Fintype.card {j : ι // label j=p.2})^(3/2:ℝ))/K  ≤
      renCollisionMass (fun _ : ({i : ι // label i=p.1}×{j : ι // label j=p.2})=>1)
        (fun q=>x q.1+y*x q.2) (C'*h') 0 := by
    rw [hch]
    have e (z : ℝ) : z/K=η/16*z := by dsimp [K]; field_simp [hη.ne']; ring
    rw [e]
    exact H'
  exact renApproxAddEnergy_real_popularGraph
    (fun i : {i : ι // label i=p.1}=>x i) (fun j : {j : ι // label j=p.2}=>y*x j)
    hh' hh2 (show 0 ≤ C' by positivity) hK hx' hy' HE

end
end Falconer
