import Falconer.SmoothPatchTransverseSpectralData
import Falconer.RadialFamilyBootstrap
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
/-- Convert the genuine geometric loss in a radial preparation into a
single deterministic sequence of retained relations at every depth.
Finitely many early depths use the empty filter and are paid in
the constant; the coarse rectangle never changes. -/
theorem smoothPatch_two_direction_family_all_depth
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π π' : E → E → E) (Γ : ℕ→Set (E × E)) (S σ : ℝ) (hσ : 0 < σ)
    (h : radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ S) :
    ∃ e > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ G : ℕ → Set (E × E),
      ∀ N, MeasurableSet (G N) ∧ G N ⊆ Γ N ∧
        (μ.prod ν) (Γ N \ G N) ≤ ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) ∧
        radialCapEstimate (radialOriginalPinTest μ ν π π') (G N) S σ N := by
  obtain ⟨C₀,q₀,N₀,hC₀,hq₀,hprep⟩ := h σ hσ
  let q := max q₀ (1/2)
  have hq : q < 1 := max_lt hq₀ (by norm_num)
  have hqp : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hqt : q ≠ ⊤ := ne_top_of_lt hq
  let a := q.toReal
  have hap : 0 < a := ENNReal.toReal_pos hqp.ne' hqt
  have ha1 : a < 1 := by
    exact (ENNReal.toReal_lt_toReal hqt ENNReal.one_ne_top).mpr hq
  let e := -Real.log a/Real.log 2
  have he : 0 < e := div_pos (neg_pos.mpr (Real.log_neg hap ha1)) (Real.log_pos (by norm_num))
  have hrate (N : ℕ) : q^N = ENNReal.ofReal (((2:ℝ)^N)^(-e)) := by
    rw [← ENNReal.ofReal_toReal hqt,← ENNReal.ofReal_pow (hap.le)]
    change ENNReal.ofReal (a^N) = _
    congr 1
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      Real.rpow_def_of_pos hap,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp [e]
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)]
    ring
  let C := max C₀.toReal (a^N₀)⁻¹
  have hC : 0 ≤ C := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  classical
  have hchoose (N : ℕ) : ∃ G : Set (E × E), MeasurableSet G ∧ G ⊆ Γ N ∧
      (μ.prod ν) (Γ N \ G) ≤ ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) ∧
      radialCapEstimate (radialOriginalPinTest μ ν π π') G S σ N := by
    by_cases hN : N₀ ≤ N
    · obtain ⟨G,hG,hGs,hGl,hGcap⟩ := hprep N hN
      refine ⟨G,hG,hGs,hGl.trans ?_,hGcap⟩
      have hqle : q₀ ≤ q := le_max_left _ _
      calc
        _ ≤ C₀*q^N := mul_le_mul_left' (pow_le_pow_left' hqle N) _
        _ = ENNReal.ofReal (C₀.toReal*((2:ℝ)^N)^(-e)) := by
          rw [hrate,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (ne_top_of_lt hC₀)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · refine ⟨∅,MeasurableSet.empty,empty_subset _,?_,?_⟩
      · apply (measure_mono (subset_univ _)).trans
        rw [measure_univ,← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hp : a^N₀ ≤ a^N := pow_le_pow_of_le_one hap.le ha1.le (le_of_not_ge hN)
        have hr : ((2:ℝ)^N)^(-e) = a^N := by
          have hh := hrate N
          rw [← ENNReal.ofReal_toReal hqt,← ENNReal.ofReal_pow hap.le] at hh
          exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hh |>.symm
        rw [hr]
        calc
          1 = (a^N₀)⁻¹ * (a^N₀) := by rw [inv_mul_cancel₀ (by positivity)]
          _ ≤ (a^N₀)⁻¹ * a^N := mul_le_mul_of_nonneg_left hp (by positivity)
          _ ≤ C*a^N := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · intro p r hr hr'
        cases p with
        | inl p => simp [radialOriginalPinTest]
        | inr p => simp [radialOriginalPinTest]
  choose G hG using hchoose
  exact ⟨e,he,C,hC,G,hG⟩


end Falconer
