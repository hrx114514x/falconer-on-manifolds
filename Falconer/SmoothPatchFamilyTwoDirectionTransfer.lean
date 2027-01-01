import Falconer.SmoothPatchMetricEuclideanTransfer
import Falconer.SmoothPatchCommonLogCovectors
import Falconer.SmoothPatchCommonAngleTransfer
import Falconer.SmoothPatchEikonalVelocity
import Falconer.RadialEuclideanTwoCap
import Falconer.RadialFamilyBootstrap
open Set Metric MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace Topology
namespace Falconer
variable {E : Type} [PseudoMetricSpace E] [MeasurableSpace E]
theorem smoothPatch_radialAvailableFamily_pointwise_two_direction_transfer
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : ℕ→Set (E × E)) (π π' ρ ρ' : E → E → E)
    (S K : ℝ) (hS : 0 ≤ S) (hK : 1 ≤ K)
    (h₁ : ∀ N x y z, (x,y) ∈ Γ N → (x,z) ∈ Γ N →
      dist (π x y) (π x z) ≤ K * dist (ρ x y) (ρ x z))
    (h₂ : ∀ N y x z, (x,y) ∈ Γ N → (z,y) ∈ Γ N →
      dist (π' y x) (π' y z) ≤ K * dist (ρ' y x) (ρ' y z))
    (h : radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ S) :
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν ρ ρ') Γ S := by
  intro e he
  obtain ⟨C,q,N₀,hC,hq,havail⟩ := h (e/2) (half_pos he)
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (Real.log ((2*K)^S)/((e/2)*Real.log 2))
  have hlogpos : 0 < (e/2)*Real.log 2 := mul_pos (half_pos he) (Real.log_pos (by norm_num))
  have hKp : 0 < K := zero_lt_one.trans_le hK
  refine ⟨C,q,max N₀ N₁,hC,hq,?_⟩
  intro N hN
  obtain ⟨A,hAm,hAs,hAloss,hAcap⟩ := havail N ((le_max_left _ _).trans hN)
  refine ⟨A,hAm,hAs,hAloss,?_⟩
  intro p r hr hr1
  have hrp := (radialDepthRadius_pos N).trans_le hr
  have hN' : (N₁:ℝ) ≤ N := by exact_mod_cast ((le_max_right N₀ N₁).trans hN)
  have hbudget : (2*K)^S ≤ (2:ℝ)^((e/2)*N) := by
    have hlog := (div_lt_iff₀ hlogpos).mp (hN₁.trans_le hN')
    rw [← Real.exp_log (show 0 < (2*K)^S by positivity),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hRpow : (2:ℝ)^((e/2)*N)*(2*K*r)^S ≤ (2:ℝ)^(e*N)*r^S := by
    rw [show 2*K*r = (2*K)*r from rfl,Real.mul_rpow (by positivity : 0 ≤ 2*K) hrp.le,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (mul_le_mul_of_nonneg_left hbudget (by positivity)).trans_eq ?_
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; ring
  by_cases hlarge : 1 < 2*K*r
  · apply (radialOriginalPinTest_mass_le_one μ ν ρ ρ' A p r).trans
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
          _ ≤ K*dist (ρ x z) (ρ x y) := h₁ N x z y (hAs hz.1) (hAs hy.1)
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
    let U := {x | (x,y) ∈ A ∧ dist (ρ' y x) v ≤ r}
    change μ U ≤ _
    by_cases hnon : U.Nonempty
    · obtain ⟨x,hx⟩ := hnon
      have hsub : U ⊆ {z | (z,y) ∈ A ∧ dist (π' y z) (π' y x) ≤ 2*K*r} := by
        intro z hz
        refine ⟨hz.1,?_⟩
        calc
          _ ≤ K*dist (ρ' y z) (ρ' y x) := h₂ N y z x (hAs hz.1) (hAs hx.1)
          _ ≤ K*(r+r) := mul_le_mul_of_nonneg_left
            ((dist_triangle _ v _).trans (add_le_add hz.2 (by rw [dist_comm]; exact hx.2))) hKp.le
          _ = _ := by ring
      apply (measure_mono hsub).trans
      exact (hAcap (Sum.inr (y,π' y x)) _ hRdepth (le_of_not_gt hlarge)).trans
        (ENNReal.ofReal_le_ofReal hRpow)
    · rw [Set.not_nonempty_iff_eq_empty.mp hnon,measure_empty]
      exact bot_le


end Falconer
