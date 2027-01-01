import Falconer.ActualOuterPreparedPhysicalTransfer
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal BigOperators
namespace Falconer
noncomputable section

/-- Finite low scales never alter a quantitative tail exponent;
enlarge the common constant by their exact finite mass. -/
theorem dyadic_eventual_power_extend (v : ℕ→ℝ≥0∞) (γ A : ℝ) (hA : 0≤A)
    (hfinite : ∀ n,v n<⊤) (N₀ : ℕ)
    (h : ∀ n≥N₀,v n≤ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-γ))) :
    ∃ B≥0, ∀ n,v n≤ENNReal.ofReal (B*((2:ℝ)^(n+1))^(-γ)) := by
  let w (n:ℕ) := (v n).toReal*((2:ℝ)^(n+1))^γ
  let B := A+∑ n∈Finset.range N₀,w n
  have hw : ∀ n,0≤w n := by intro n; dsimp [w]; positivity
  have hB : 0≤B := add_nonneg hA (Finset.sum_nonneg (fun n hn=>hw n))
  refine ⟨B,hB,?_⟩
  intro n
  by_cases hn:N₀≤n
  · exact (h n hn).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun n hn=>hw n))) (by positivity)))
  · have hn' : n∈Finset.range N₀ := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hBw : w n≤B := (Finset.single_le_sum (fun n hn=>hw n) hn').trans (le_add_of_nonneg_left hA)
    have hR : 0<(2:ℝ)^(n+1) := by positivity
    have hbound := mul_le_mul_of_nonneg_right hBw
      (Real.rpow_nonneg hR.le (-γ))
    dsimp [w] at hbound
    rw [mul_assoc,←Real.rpow_add hR,show γ+ -γ=0 by ring,Real.rpow_zero,mul_one] at hbound
    rw [←ENNReal.ofReal_toReal (hfinite n).ne]
    exact ENNReal.ofReal_le_ofReal hbound

/-- More convenient form for original finite products: every skipped
initial scale has a bounded nonnegative physical Fourier energy. -/
theorem original_fourier_shell_finite (μ : Measure ℝ) [IsFiniteMeasure μ] (R : ℝ) :
    (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2))<⊤ := by
  let V := volume.restrict (Icc (R/2) (2*R))
  haveI : IsFiniteMeasure V := ⟨by
    dsimp [V]
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have h : (∫⁻ r,ENNReal.ofReal (‖spatialMeasureFourier μ r‖^2) ∂V)≤
      ENNReal.ofReal ((μ.real univ)^2)*V univ := by
    refine (lintegral_mono (fun r=>ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (spatialMeasureFourier_norm_le μ r) 2))).trans_eq ?_
    rw [lintegral_const]
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

/-- Uniform extension on the true finite family at each scale,
without uniformly bounding the number of initial labels. -/
theorem dyadic_eventual_uniform_power_extend {I : Type*} (s : ℕ→Finset I)
    (v : ℕ→I→ℝ≥0∞) (γ A : ℝ) (hA : 0≤A)
    (hfinite : ∀ n i,i∈s n→v n i<⊤) (N₀ : ℕ)
    (h : ∀ n≥N₀,∀ i∈s n,v n i≤ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-γ))) :
    ∃ B≥0,∀ n i,i∈s n→v n i≤ENNReal.ofReal (B*((2:ℝ)^(n+1))^(-γ)) := by
  let V (n:ℕ) := (s n).sup (v n)
  have hV (n:ℕ) : V n<⊤ := by
    classical
    dsimp [V]
    by_cases hn : (s n).Nonempty
    · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (s n) hn (v n)
      rw [he]
      exact hfinite n i hi
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sup_empty]
      exact bot_lt_top
  have hV' : ∀ n≥N₀,V n≤ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-γ)) :=
    fun n hn=>Finset.sup_le (fun i hi=>h n hn i hi)
  obtain ⟨B,hB,hall⟩ := dyadic_eventual_power_extend V γ A hA hV N₀ hV'
  exact ⟨B,hB,fun n i hi=>(Finset.le_sup hi).trans (hall n)⟩

/-- The physical measure Fourier transform is bounded at every finite
initial shell, for the exact same compact separated weighted pairs. -/
theorem original_physical_shell_finite {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : X×Y→ℝ) (hD : Measurable D) (b : X×Y→ℝ) (hb : Measurable b)
    (n : ℕ) {d₀ : ℝ} (hd₀ : 0<d₀)
    (hbound : ∀ᵐ p ∂μ.prod ν,d₀≤D p ∧ 0≤b p ∧ b p≤1) (R : ℝ) :
    (∫⁻ r in Icc (R/2) (2*R),
      ‖shellPhysicalTargetAggregate μ ν D (fun p=>(b p:ℂ)) n 1 r‖ₑ^2)<⊤ := by
  let law := shellPositiveDistanceLaw μ ν D b n 1 1 1
  haveI : IsFiniteMeasure law := shellPositiveDistanceLaw_finite μ ν D b hD hb n
    (P:=1) (M₁:=1) (M₂:=1) zero_lt_one zero_lt_one zero_lt_one hd₀ zero_le_one
    (by simpa only [one_mul] using hbound)
  have htrans (r:ℝ) : ∫ y,realPhaseExp r y ∂law =
      shellPhysicalTargetAggregate μ ν D (fun p=>(b p:ℂ)) n 1 r := by
    simpa [law] using shellPositiveDistanceLaw_transform μ ν D b hD hb n
      (P:=1) (M₁:=1) (M₂:=1) zero_lt_one zero_lt_one zero_lt_one
      (hbound.mono (fun p hp=>⟨hd₀.le.trans hp.1,hp.2.1⟩)) r
  simp_rw [←htrans]
  have hp (r:ℝ) : ‖∫ y,realPhaseExp r y ∂law‖≤law.real univ := by
    simpa only [one_mul] using norm_integral_le_of_norm_le_const (μ:=law) (C:=1)
      (Filter.Eventually.of_forall (fun y=>(norm_realPhaseExp r y).le))
  have hpt (r:ℝ) : ‖∫ y,realPhaseExp r y ∂law‖ₑ≤ENNReal.ofReal (law.real univ) := by
    rw [←ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (hp r)
  refine (lintegral_mono (fun r=>pow_le_pow_left' (hpt r) 2)).trans_lt ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) isCompact_Icc.measure_lt_top

end
end Falconer
