import Falconer.RenBSGBallTheorem
import Falconer.RenScalarMixedFrostman

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000

/-- The precise real, finite-set specialization of Li's Theorem 1.4
(arXiv:1811.06852, p.2). In one dimension the proper unitary
subalgebra condition is vacuous. This is an explicitly unproved
independent discretized sum-product input, not interval generation
or a Fourier decay assumption. -/
def renRealLiSumProduct (κ σ : ℝ) : Prop :=
  ∃ r₀ : ℝ, 0<r₀ ∧ r₀<1 ∧ ∃ ε : ℝ, 0<ε ∧
    ∃ δ₀ : ℝ, 0<δ₀ ∧
    ∀ δ : ℝ, 0<δ → δ≤δ₀ → ∀ A X : Finset ℝ, A.Nonempty → X.Nonempty →
      (∀ a∈A,|a-1|<r₀) → (∀ x∈X, |x|≤δ^(-ε)) →
      (∀ ρ≥δ, δ^ε*ρ^(-κ) ≤ (renBSGBallNum ρ (A:Set ℝ):ℝ)) →
      (∀ ρ≥δ, δ^ε*ρ^(-κ) ≤ (renBSGBallNum ρ (X:Set ℝ):ℝ)) →
      (renBSGBallNum δ (X:Set ℝ):ℝ)≤δ^(-(1-σ)-ε) →
      ∃ a∈A,
        δ^(-ε)*(renBSGBallNum δ (X:Set ℝ):ℝ) ≤
          (renBSGBallNum δ ((X:Set ℝ)+(X:Set ℝ)):ℝ)+
          renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ))

theorem renRealLiSumProduct_contradiction {κ σ : ℝ}
    (hLi : renRealLiSumProduct κ σ) :
  ∃ r₀ : ℝ, 0<r₀ ∧ r₀<1 ∧ ∃ ε : ℝ, 0<ε ∧
    ∃ δ₀ : ℝ, 0<δ₀ ∧
    ∀ δ K : ℝ, 0<δ → δ≤δ₀ → 2*K<δ^(-ε) →
    ∀ A X : Finset ℝ, A.Nonempty → X.Nonempty → (1:ℝ)∈A →
      (∀ a∈A,|a-1|<r₀) → (∀ x∈X, |x|≤δ^(-ε)) →
      (∀ ρ≥δ, δ^ε*ρ^(-κ) ≤ (renBSGBallNum ρ (A:Set ℝ):ℝ)) →
      (∀ ρ≥δ, δ^ε*ρ^(-κ) ≤ (renBSGBallNum ρ (X:Set ℝ):ℝ)) →
      (renBSGBallNum δ (X:Set ℝ):ℝ)≤δ^(-(1-σ)-ε) →
      0<(renBSGBallNum δ (X:Set ℝ):ℝ) →
      (∀ a∈A,(renBSGBallNum δ ((X:Set ℝ)+a • (X:Set ℝ)):ℝ)≤K*renBSGBallNum δ (X:Set ℝ)) →
      False := by
  obtain ⟨r,hr,hr1,e,he,d,hd,H⟩ := hLi
  refine ⟨r,hr,hr1,e,he,d,hd,?_⟩
  intro δ K hδ hδd hK A X hA hX h1 hAr hXr hAc hXc hsize hpos hsmall
  obtain ⟨a,ha,H'⟩ := H δ hδ hδd A X hA hX hAr hXr hAc hXc hsize
  have H1 := hsmall 1 h1
  simp only [one_smul] at H1
  have H2 := hsmall a ha
  have Hsum := H'.trans (add_le_add H1 H2)
  have Hlt := mul_lt_mul_of_pos_right hK hpos
  nlinarith

variable {ι : Type*} [Fintype ι]

/-- True weighted Frostman mass gives a covering-number lower bound.
Each original sample is assigned to one actual covering ball; overlaps
are charged only through a finite nonnegative sum. -/
theorem renFiniteBallMass_cover_lower (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (S : Finset ι) {r C : ℝ} (hr : 0≤r) (hC : 0≤C)
    (hball : ∀c,renFiniteBallMass w x r c≤C) :
    ∑i∈S,w i ≤ C*(renBSGBallNum r (S.image x:Set ℝ):ℝ) := by
  have hcover : renBSGFiniteBallCover r (S.image x:Set ℝ) (S.image x) := by
    intro z hz
    exact ⟨z,hz,by simpa using hr⟩
  obtain ⟨P,hP,hcard⟩ := renBSGBallNum_attained r (S.image x:Set ℝ) ⟨S.image x,hcover⟩
  have H (i : ι) (hi : i∈S) : ∃c∈P, |x i-c|≤r := by
    obtain ⟨c,hc,h⟩ := hP (x i) (mem_image.mpr ⟨i,hi,rfl⟩)
    exact ⟨c,hc,by simpa [Real.dist_eq] using h⟩
  calc
    _ ≤ ∑i∈S,∑c∈P,if |x i-c|≤r then w i else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨c,hc,Hc⟩ := H i hi
      have HH : (if |x i-c|≤r then w i else 0)≤
          ∑a∈P,if |x i-a|≤r then w i else 0 := by
        apply Finset.single_le_sum (f:=fun a=>if |x i-a|≤r then w i else 0) _ hc
        intro a _
        dsimp only
        split
        · exact hw _
        · exact le_rfl
      simpa [Hc] using HH
    _ = ∑c∈P,∑i∈S,if |x i-c|≤r then w i else 0 := Finset.sum_comm
    _ ≤ ∑c∈P,renFiniteBallMass w x r c := by
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      intro i _ _
      split
      · exact hw _
      · exact le_rfl
    _ ≤ ∑_c∈P,C := Finset.sum_le_sum fun c _=>hball c
    _ = _ := by simp [hcard,nsmul_eq_mul,mul_comm]

end
end Falconer
