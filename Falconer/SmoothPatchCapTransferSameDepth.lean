import Falconer.SmoothPatchMetricEuclideanTransfer
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
variable {E : Type} [PseudoMetricSpace E] [MeasurableSpace E]
/-- Same retained relation, same depth: angular representation change
consumes only the fixed aperture loss. The original β_N need not be
changed when moving to the eikonal parameter. -/
theorem smoothPatch_cap_transfer_same_depth
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ A : Set (E × E)) (π ρ : E → E → E)
    (S K e₁ e₂ : ℝ) (N : ℕ) (hS : 0 ≤ S) (hK : 1 ≤ K) (he₁ : 0 ≤ e₁)
    (hAs : A ⊆ Γ)
    (h₁ : ∀ x y z, (x,y) ∈ Γ → (x,z) ∈ Γ →
      dist (π x y) (π x z) ≤ K * dist (ρ x y) (ρ x z))
    (h₂ : ∀ y x z, (x,y) ∈ Γ → (z,y) ∈ Γ →
      dist (π y x) (π y z) ≤ K * dist (ρ y x) (ρ y z))
    (hbudget : (2*K)^S ≤ (2:ℝ)^((e₂-e₁)*N))
    (hAcap : radialCapEstimate (radialOriginalPinTest μ ν π π) A S e₁ N) :
    radialCapEstimate (radialOriginalPinTest μ ν ρ ρ) A S e₂ N := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  intro p r hr hr1
  have hrp := (radialDepthRadius_pos N).trans_le hr
  have hRpow : (2:ℝ)^(e₁*N)*(2*K*r)^S ≤ (2:ℝ)^(e₂*N)*r^S := by
    rw [show 2*K*r = (2*K)*r from rfl,Real.mul_rpow (by positivity : 0 ≤ 2*K) hrp.le,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (mul_le_mul_of_nonneg_left hbudget (by positivity)).trans_eq ?_
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; ring
  by_cases hlarge : 1 < 2*K*r
  · apply (radialOriginalPinTest_mass_le_one μ ν ρ ρ A p r).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_rpow hlarge.le hS)).trans hRpow
  have hRdepth : radialDepthRadius N ≤ 2*K*r := hr.trans (by nlinarith)
  cases p with
  | inl p =>
    obtain ⟨x,v⟩ := p
    let U := {y | (x,y) ∈ A ∧ dist (ρ x y) v ≤ r}
    change ν U ≤ _
    by_cases hnon : U.Nonempty
    · obtain ⟨y,hy⟩ := hnon
      have hsub : U ⊆ {z | (x,z) ∈ A ∧ dist (π x z) (π x y) ≤ 2*K*r} := by
        intro z hz
        refine ⟨hz.1,?_⟩
        calc
          _ ≤ K*dist (ρ x z) (ρ x y) := h₁ x z y (hAs hz.1) (hAs hy.1)
          _ ≤ K*(r+r) := mul_le_mul_of_nonneg_left
            ((dist_triangle _ v _).trans (add_le_add hz.2 (by rw [dist_comm]; exact hy.2))) hKp.le
          _ = _ := by ring
      apply (measure_mono hsub).trans
      exact (hAcap (Sum.inl (x,π x y)) _ hRdepth (le_of_not_gt hlarge)).trans
        (ENNReal.ofReal_le_ofReal hRpow)
    · rw [Set.not_nonempty_iff_eq_empty.mp hnon,measure_empty]
      exact bot_le
  | inr p =>
    obtain ⟨y,v⟩ := p
    let U := {x | (x,y) ∈ A ∧ dist (ρ y x) v ≤ r}
    change μ U ≤ _
    by_cases hnon : U.Nonempty
    · obtain ⟨x,hx⟩ := hnon
      have hsub : U ⊆ {z | (z,y) ∈ A ∧ dist (π y z) (π y x) ≤ 2*K*r} := by
        intro z hz
        refine ⟨hz.1,?_⟩
        calc
          _ ≤ K*dist (ρ y z) (ρ y x) := h₂ y z x (hAs hz.1) (hAs hx.1)
          _ ≤ K*(r+r) := mul_le_mul_of_nonneg_left
            ((dist_triangle _ v _).trans (add_le_add hz.2 (by rw [dist_comm]; exact hx.2))) hKp.le
          _ = _ := by ring
      apply (measure_mono hsub).trans
      exact (hAcap (Sum.inr (y,π y x)) _ hRdepth (le_of_not_gt hlarge)).trans
        (ENNReal.ofReal_le_ofReal hRpow)
    · rw [Set.not_nonempty_iff_eq_empty.mp hnon,measure_empty]
      exact bot_le

end Falconer
