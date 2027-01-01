import Falconer.RenLiAffineEnergyMean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Set Metric Finset MeasureTheory Filter
open scoped Pointwise BigOperators
namespace Falconer
noncomputable section
open Classical

/-- Cauchy-Schwarz over fibers of a genuine minimal covering. For any
finite original label set, same covering center implies a true collision
at width 2δ. This proves the real covering-energy inequality, rather
than postulating an additive energy lower bound. -/
theorem renLi_cover_energy_lower {ι : Type*} (F : Finset ι) (z : ι→ℝ)
    (X : Set ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsub : ∀ i ∈ F,z i∈X)
    (hcov : ∃ C:Finset ℝ,renBSGFiniteBallCover δ X C) :
    (F.card:ℝ)^2 ≤ (renBSGBallNum δ X:ℝ)*
      ∑ i∈F,∑ j∈F,if |z i-z j| ≤ 2*δ then (1:ℝ) else 0 := by
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ X hcov
  choose f hf hfd using fun i : F => hC (z i) (hsub i i.property)
  let g (i : ι) : ℝ := if hi : i∈F then f ⟨i,hi⟩ else 0
  have hg (i : ι) (hi : i∈F) : g i∈C := by simpa [g,hi] using hf ⟨i,hi⟩
  have hgd (i : ι) (hi : i∈F) : dist (z i) (g i) ≤ δ := by simpa [g,hi] using hfd ⟨i,hi⟩
  let n (c : ℝ) : ℝ := ((F.filter (fun i=>g i=c)).card:ℝ)
  have hn (c : ℝ) : n c=∑ i∈F,if g i=c then (1:ℝ) else 0 := by
    unfold n
    rw [Finset.card_filter]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have hsum : ∑ c∈C,n c = F.card := by
    rw [show (∑ c∈C,n c) = ∑ c∈C,∑ i∈F,if g i=c then (1:ℝ) else 0 from Finset.sum_congr rfl (fun c _=>hn c)]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i∈F,(1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_eq_single (g i)]
        · simp
        · intro c hc H
          simp [Ne.symm H]
        · exact fun h=>(h (hg i hi)).elim
      _ = _ := by simp
  have henergy : ∑ c∈C,(n c)^2  ≤  ∑ i∈F,∑ j∈F,if |z i-z j| ≤ 2*δ then (1:ℝ) else 0 := by
    calc
      _ = ∑ c∈C,∑ i∈F,∑ j∈F,
          if g i=c ∧ g j=c then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [hn,pow_two,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hi' : g i=c <;> by_cases hj' : g j=c <;> simp [hi',hj']
      _ = ∑ i∈F,∑ j∈F,∑ c∈C,
          if g i=c ∧ g j=c then (1:ℝ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _  ≤  _ := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases hij : g i=g j
        · have htri := dist_triangle (z i) (g i) (z j)
          rw [hij,dist_comm (g j) (z j),Real.dist_eq] at htri
          have hi' := hgd i hi
          rw [hij] at hi'
          have hclose : |z i-z j| ≤ 2*δ := by linarith [hgd j hj]
          simp only [if_pos hclose]
          rw [Finset.sum_eq_single (g i)]
          · simp [hij]
          · intro c hc hci; simp [←hij,Ne.symm hci]
          · exact fun h=>(h (hg i hi)).elim
        · have hzero : (∑ c∈C,if g i=c ∧ g j=c then (1:ℝ) else 0)=0 := by
            apply Finset.sum_eq_zero
            intro c hc
            rw [if_neg (fun h=>hij (h.1.trans h.2.symm))]
          rw [hzero]
          split <;> norm_num
  rw [←hsum,←hcard]
  have hcs : (∑ c∈C,n c)^2 ≤ (C.card:ℝ)*∑ c∈C,(n c)^2 := sq_sum_le_card_mul_sum_sq
  exact hcs.trans (mul_le_mul_of_nonneg_left henergy (by positivity))

/-- The actual four real sample projection energy bounds the minimal
covering number of the entire original X+aX from below. -/
theorem renLi_projection_cover_lower (P X : Finset ℝ) (hPX:P⊆X) {δ a : ℝ}
    (hδ : 0 ≤ δ) :
    (P.card:ℝ)^4 ≤ (renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ)):ℝ)*renLiProjectionEnergy P δ a := by
  let F := P.product P
  let z (p:ℝ×ℝ) := p.2+a*p.1
  have hz : ∀ i∈F,z i∈(X:Set ℝ)+a • (X:Set ℝ) := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi
    exact Set.add_mem_add (hPX hi₂) ⟨i.1,hPX hi₁,rfl⟩
  have hcov : ∃ C:Finset ℝ,renBSGFiniteBallCover δ ((X:Set ℝ)+a • (X:Set ℝ)) C := by
    have he : ((X.image (fun x=>a*x)):Set ℝ)=a • (X:Set ℝ) := by
      ext z
      simp [Set.mem_smul_set]
    rw [←he]
    exact renLi_finset_sum_covered X (X.image (fun x=>a*x)) hδ
  have H := renLi_cover_energy_lower F z ((X:Set ℝ)+a • (X:Set ℝ)) hδ hz hcov
  have he : (∑ i∈F,∑ j∈F,if |z i-z j| ≤ 2*δ then (1:ℝ) else 0)=renLiProjectionEnergy P δ a := by
    change (∑ i∈P ×ˢ P,∑ j∈P ×ˢ P,if |z i-z j| ≤ 2*δ then (1:ℝ) else 0)=renLiProjectionEnergy P δ a
    rw [Finset.sum_product P P (fun i=>∑ j∈P ×ˢ P,if |z i-z j| ≤ 2*δ then (1:ℝ) else 0)]
    simp only [renLiProjectionEnergy,renLiPairEnergy]
    apply Finset.sum_congr rfl
    intro y hy
    have hinner (x:ℝ) : (∑ j∈P ×ˢ P,if |z (y,x)-z j| ≤ 2*δ then (1:ℝ) else 0) = ∑ z'∈P,∑ x'∈P, if |z (y,x)-z (z',x')| ≤ 2*δ then (1:ℝ) else 0 := Finset.sum_product P P _
    simp_rw [hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y' hy'
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro x' hx'
    dsimp [z]
    rw [show x+a*y-(x'+a*y')=x-x'+a*(y-y') by ring]
  rw [he] at H
  have hc : (F.card:ℝ)^2=(P.card:ℝ)^4 := by simp [F, Finset.card_product]; ring
  rw [hc] at H
  exact H

end
end Falconer
