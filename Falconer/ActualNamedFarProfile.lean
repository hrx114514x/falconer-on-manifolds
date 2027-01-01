import Falconer.ActualNamedFarBands
import Falconer.ActualFarProfilePayment

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Finite actual internal-distance band recombination with no loss:
intersect each band with the original parent product and preserve
the original fourfold law. -/
theorem actualNamedFar_band_sum
    (μ : Measure ((E×E)×(E×E))) (W P : Set ((E×E)×(E×E)))
    (hP : MeasurableSet P) (hWP : W⊆P) (B : Finset ℕ)
    (hcov : W⊆⋃ j∈B,actualFarDyadicBand (E:=E) j)
    (f : (E×E)×(E×E)→ℝ≥0∞) (X Err : ℕ→ℝ≥0∞)
    (hband : ∀ j∈B, (∫⁻ p in P∩actualFarDyadicBand j,f p ∂μ)≤X j+Err j) :
    (∫⁻ p in W,f p ∂μ)≤∑ j∈B,(X j+Err j) := by
  have hsub : W⊆⋃ j∈B,P∩actualFarDyadicBand j := by
    intro p hp
    obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp (hcov hp)
    exact mem_iUnion₂.mpr ⟨j,hj,hWP hp,hp'⟩
  have hdis : Set.PairwiseDisjoint (↑B) (fun j=>P∩actualFarDyadicBand (E:=E) j) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (actualFarDyadicBand_disjoint B hi hj hij) hp.2 hq.2
  calc
    _ ≤ ∫⁻ p in ⋃ j∈B,P∩actualFarDyadicBand j,f p ∂μ := lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl
    _ = ∑ j∈B, ∫⁻ p in P∩actualFarDyadicBand j,f p ∂μ :=
      lintegral_biUnion_finset hdis (fun j _=>hP.inter (actualFarDyadicBand_measurable j)) _
    _ ≤ _ := Finset.sum_le_sum hband

/-- The physical shell ratios are exactly the dyadic profile
normalization used by the named far transition. -/
theorem actualNamedFar_profile_normalizer {R : ℝ} (hR : 0<R) (d : ℕ) (v a Ma : ℝ) :
    (R^v/R^a)^d/(Ma*Ma)^2 = R^((d:ℝ)*(v-a))/Ma^4 := by
  rw [← Real.rpow_sub hR,← Real.rpow_natCast,← Real.rpow_mul hR.le]
  rw [show (v-a)*(d:ℝ)=(d:ℝ)*(v-a) by ring]
  congr 1
  ring

/-- Pay each actual retained far band by the existing profile
normalization theorem, retaining the explicit remainder budget.
Here X_j is the raw stationary leading integral for one actual
coarse band (from the named D collision estimate), and Err_j is
the direct stationary/unbalanced remainder on the same law. -/
theorem actualNamedFar_profile_sum
    (μ : Measure ((E×E)×(E×E))) (W P : Set ((E×E)×(E×E)))
    (hP : MeasurableSet P) (hWP : W⊆P) (B : Finset ℕ)
    (hcov : W⊆⋃ j∈B,actualFarDyadicBand (E:=E) j)
    (f : (E×E)×(E×E)→ℝ≥0∞)
    {R d v a Ma : ℝ} (hR : 1≤R) (hMa : 0<Ma)
    (b I AA loss e K Mb : ℕ→ℝ) (X Err Z : ℕ→ℝ≥0∞)
    (hband : ∀ j∈B, (∫⁻ p in P∩actualFarDyadicBand j,f p ∂μ)≤X j+Err j)
    (hK : ∀ j∈B,0≤K j) (hMb : ∀ j∈B,0≤Mb j)
    (hA : ∀ j∈B, AA j=I j-d*(b j-a)/2)
    (hmass : ∀ j∈B, Mb j/Ma≤R^(-I j+e j))
    (hX : ∀ j∈B, X j ≤ ENNReal.ofReal (K j*R^(2*I j+loss j)*R^(-(d-1)*(v-b j))*
      (Mb j)^4*R^(-(v-b j)))*Z j) :
    ENNReal.ofReal (R^(d*(v-a))/Ma^4)*(∫⁻ p in W,f p ∂μ) ≤
      (∑ j∈B, ENNReal.ofReal (K j*R^(-2*AA j+loss j+4*e j))*Z j)+
        ENNReal.ofReal (R^(d*(v-a))/Ma^4)*(∑ j∈B,Err j) := by
  let L := ENNReal.ofReal (R^(d*(v-a))/Ma^4)
  have H := actualNamedFar_band_sum μ W P hP hWP B hcov f X Err hband
  calc
    _ ≤ L*(∑ j∈B,(X j+Err j)) := mul_le_mul_left' H L
    _ = ∑ j∈B,L*X j + ∑ j∈B,L*Err j := by rw [Finset.mul_sum]; simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ _ := by
      have hsum : (∑ j∈B,L*X j) ≤ ∑ j∈B,ENNReal.ofReal (K j*R^(-2*AA j+loss j+4*e j))*Z j := by
        apply Finset.sum_le_sum
        intro j hj
        exact far_actual_profile_payment hR (hK j hj) hMa (hMb j hj) (hA j hj) (hmass j hj) (X j) (Z j) (hX j hj)
      exact add_le_add hsum (by change (∑ j∈B,L*Err j)≤L*∑ j∈B,Err j; rw [Finset.mul_sum])

end
end Falconer
