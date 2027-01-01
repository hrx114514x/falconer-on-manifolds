import Falconer.RenScalarClassSize
import Falconer.RenScalarLiGrowthHook

namespace Falconer
noncomputable section
open Finset Set Metric
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

/-- A large subset of a regular dyadic class retains a fixed fraction
of the original probability mass, not only cardinality. -/
theorem renDyadicClass_subset_mass (w : ι→ℝ) (J : ℕ)
    (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (j : Fin (J+1)) (hj : j.val≠J)
    (I : Finset {i : ι // label i=j}) {ρ m : ℝ} (hρ : 0≤ρ) (hm : 0 ≤ m)
    (hI : ρ*(Fintype.card {i : ι // label i=j}:ℝ)≤I.card)
    (hmass : m≤∑i,renMassPart w label j i) :
    ρ*m/2≤∑i∈I,w i := by
  let U := renDyadicWeightFloor j.val
  let L := renDyadicWeightFloor (j.val+1)
  have hL : 0<L := renDyadicWeightFloor_pos _
  have hU : U=2*L := renDyadicWeightFloor_succ _
  have Hm : m≤U*(Fintype.card {i : ι // label i=j}:ℝ) :=
    hmass.trans (renDyadicWeight_class_size w J label hlabel j hj).2
  have HI : L*(I.card:ℝ)≤∑i∈I,w i := by
    calc
      _ = ∑_i∈I,L := by simp [nsmul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have H := hlabel (i:ι)
        rw [i.property,if_neg hj] at H
        exact H.1.le
  have Hm' := mul_le_mul_of_nonneg_left Hm (show 0≤ρ/2 by positivity)
  have HI' := mul_le_mul_of_nonneg_left hI hL.le
  rw [hU] at Hm'
  nlinarith

/-- Exact Frostman covering lower bound for every selected large
regular class subset. Its original mass remains visible. -/
theorem renDyadicClass_subset_cover (w x : ι→ℝ) (hw : ∀i,0≤w i) (J : ℕ)
    (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (j : Fin (J+1)) (hj : j.val≠J)
    (I : Finset {i : ι // label i=j}) {ρ m r C : ℝ} (hρ : 0≤ρ) (hm : 0 ≤ m)
    (hI : ρ*(Fintype.card {i : ι // label i=j}:ℝ)≤I.card)
    (hmass : m≤∑i,renMassPart w label j i)
    (hr : 0≤r) (hC : 0≤C) (hball : ∀c,renFiniteBallMass w x r c≤C) :
    ρ*m/2 ≤ C*(renBSGBallNum r (I.image (fun i : {i : ι // label i=j}=>x (i:ι)):Set ℝ):ℝ) := by
  let S := I.image (fun i : {i : ι // label i=j}=>(i:ι))
  have hmass' := renDyadicClass_subset_mass w J label hlabel j hj I hρ hm hI hmass
  have hs : (∑i∈S,w i)=∑i∈I,w i := by
    unfold S
    rw [Finset.sum_image]
    exact fun a _ b _ he=>Subtype.ext he
  have H := renFiniteBallMass_cover_lower w x hw S hr hC hball
  rw [hs] at H
  have H' := hmass'.trans H
  dsimp [S] at H'
  rw [Finset.image_image] at H'
  exact H'

/-- Scaling the genuine multiplier law changes its ball-cap test by
the corresponding affine radius only. No quotient or density
normalization is hidden. -/
theorem renFiniteBallMass_ratio (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {r B C a : ℝ} (hr : 0≤r) (ha : a≠0) (hB : |a|≤B)
    (hball : ∀c,renFiniteBallMass w x (B*r) c≤C) (c : ℝ) :
    renFiniteBallMass w (fun i=>x i/a) r c≤C := by
  apply le_trans _ (hball (a*c))
  unfold renFiniteBallMass
  apply Finset.sum_le_sum
  intro i _
  by_cases H : |x i/a-c|≤r
  · have H' : |x i-a*c|≤B*r := by
      have he : x i-a*c=a*(x i/a-c) := by field_simp [ha]
      rw [he,abs_mul]
      exact mul_le_mul hB H (abs_nonneg _) (by linarith [abs_nonneg a])
    simp only [if_pos H,if_pos H']; exact le_rfl
  · rw [if_neg H]
    split
    · exact hw i
    · exact le_rfl

theorem renFiniteRatio_cover_lower (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (S : Finset ι) {r B C a : ℝ} (hr : 0≤r) (ha : a≠0) (hB : |a|≤B) (hC : 0≤C)
    (hball : ∀c,renFiniteBallMass w x (B*r) c≤C) :
    ∑i∈S,w i ≤ C*(renBSGBallNum r (S.image (fun i=>x i/a):Set ℝ):ℝ) :=
  renFiniteBallMass_cover_lower w (fun i=>x i/a) hw S hr hC
    (renFiniteBallMass_ratio w x hw hr ha hB hball)

end
end Falconer
