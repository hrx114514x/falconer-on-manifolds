import Falconer.RadialFixedBootstrap
import Mathlib.MeasureTheory.Measure.Prod

/-! Two-sided cap tests on the actual product relation and the original
opposite marginal. No conditional normalization or measurable choice of
pins occurs in the endpoint bootstrap. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal

variable {X Y W V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [PseudoMetricSpace W] [PseudoMetricSpace V]

def radialOriginalPinTest
    (μ : Measure X) (ν : Measure Y)
    (π : X → Y → W) (π' : Y → X → V)
    (G : Set (X × Y)) : (X × W) ⊕ (Y × V) → ℝ → ℝ≥0∞
  | Sum.inl (x,w), r => ν ({y | (x,y) ∈ G} ∩ (π x) ⁻¹' Metric.closedBall w r)
  | Sum.inr (y,v), r => μ ({x | (x,y) ∈ G} ∩ (π' y) ⁻¹' Metric.closedBall v r)

theorem radialOriginalPinTest_relation_mono
    (μ : Measure X) (ν : Measure Y) (π : X → Y → W) (π' : Y → X → V)
    (p : (X × W) ⊕ (Y × V)) (r : ℝ) :
    Monotone (fun G => radialOriginalPinTest μ ν π π' G p r) := by
  intro G H h
  cases p with
  | inl x =>
    obtain ⟨x,w⟩ := x
    exact measure_mono (fun y hy => ⟨h hy.1,hy.2⟩)
  | inr y =>
    obtain ⟨y,v⟩ := y
    exact measure_mono (fun x hx => ⟨h hx.1,hx.2⟩)

theorem radialOriginalPinTest_radius_mono
    (μ : Measure X) (ν : Measure Y) (π : X → Y → W) (π' : Y → X → V)
    (G : Set (X × Y)) (p : (X × W) ⊕ (Y × V)) :
    Monotone (radialOriginalPinTest μ ν π π' G p) := by
  intro r R hr
  cases p with
  | inl x =>
    obtain ⟨x,w⟩ := x
    exact measure_mono (fun y hy => ⟨hy.1,Metric.closedBall_subset_closedBall hr hy.2⟩)
  | inr y =>
    obtain ⟨y,v⟩ := y
    exact measure_mono (fun x hx => ⟨hx.1,Metric.closedBall_subset_closedBall hr hx.2⟩)

theorem radialOriginalPinTest_mass_le_one
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Y → W) (π' : Y → X → V)
    (G : Set (X × Y)) (p : (X × W) ⊕ (Y × V)) (r : ℝ) :
    radialOriginalPinTest μ ν π π' G p r ≤ 1 := by
  cases p with
  | inl x =>
    obtain ⟨x,w⟩ := x
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  | inr y =>
    obtain ⟨y,v⟩ := y
    exact (measure_mono (Set.subset_univ _)).trans (by simp)

/-- A true fixed-radius initial cap estimate with any finite prefactor
starts the finite-resolution availability at *every* positive loss. -/
theorem radialOriginalPinTest_start
    (μ : Measure X) (ν : Measure Y)
    (π : X → Y → W) (π' : Y → X → V)
    (Γ : Set (X × Y)) (hΓ : MeasurableSet Γ) {s : ℝ} {C : ℝ}
    (hinit : ∀ p r, 0 < r → r ≤ 1 →
      radialOriginalPinTest μ ν π π' Γ p r ≤ ENNReal.ofReal (C*r^s)) :
    radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ s := by
  intro e he
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (Real.log (max 1 C)/(e*Real.log 2))
  have hl : 0 < e*Real.log 2 := mul_pos he (Real.log_pos (by norm_num))
  refine ⟨0,0,N₀,by simp,by simp,?_⟩
  intro N hN
  refine ⟨Γ,hΓ,Subset.rfl,by simp,?_⟩
  intro pin r hr hr1
  have hrp := (radialDepthRadius_pos N).trans_le hr
  apply (hinit pin r hrp hr1).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hrp.le _)
  have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hlog := (div_lt_iff₀ hl).mp (hN₀.trans_le hN')
  have hC : 0 < max (1:ℝ) C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    C ≤ max 1 C := le_max_right _ _
    _ = Real.exp (Real.log (max 1 C)) := (Real.exp_log hC).symm
    _ ≤ Real.exp (Real.log 2*(e*N)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (2:ℝ)^(e*N) := (Real.rpow_def_of_pos (by norm_num) _).symm

/-- Actual positive fixed two-sided relation: every pin on each side sees
the desired exponent (strictly below τ), for the same Borel relation.
The only non-accounting hypothesis is the explicit actual one-scale gain
on the original-law cap tests at each intermediate exponent. -/
theorem radialOriginalPinTest_fixed_endpoint
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Y → W) (π' : Y → X → V)
    (Γ : Set (X × Y)) (hΓ : MeasurableSet Γ)
    {s₀ τ C : ℝ} (hs₀ : 0 ≤ s₀) (hsτ : s₀ ≤ τ)
    (hinit : ∀ p r, 0 < r → r ≤ 1 →
      radialOriginalPinTest μ ν π π' Γ p r ≤ ENNReal.ofReal (C*r^s₀))
    (hgain : ∀ q, s₀ ≤ q → q < τ → ∃ b > 0, ∃ ε > 0,
      radialOneScaleGain (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ q b ε)
    {η : ℝ≥0∞} (hη : 0 < η) (hηmass : η+η < (μ.prod ν) Γ) :
    ∃ H : Set (X × Y), MeasurableSet H ∧ H ⊆ Γ ∧ 0 < (μ.prod ν) H ∧
      ∀ ε > (0:ℝ), ∃ c : ℝ, 0 < c ∧
        (∀ x w r, 0 < r → r ≤ 1 →
          ν ({y | (x,y) ∈ H} ∩ (π x) ⁻¹' Metric.closedBall w r) ≤
            ENNReal.ofReal (c*r^(τ-ε))) ∧
        (∀ y v r, 0 < r → r ≤ 1 →
          μ ({x | (x,y) ∈ H} ∩ (π' y) ⁻¹' Metric.closedBall v r) ≤
            ENNReal.ofReal (c*r^(τ-ε))) := by
  have hfinite := radialAvailable_endpoint (μ.prod ν) (radialOriginalPinTest μ ν π π') Γ
    (radialOriginalPinTest_relation_mono μ ν π π')
    (radialOriginalPinTest_mass_le_one μ ν π π')
    (radialOriginalPinTest_radius_mono μ ν π π') hs₀ hsτ
    (radialOriginalPinTest_start μ ν π π' Γ hΓ hinit) hgain
  obtain ⟨H,hHm,hHs,hHmass,hcap⟩ := radialAvailable_fixed_all_exponents (μ.prod ν)
    (radialOriginalPinTest μ ν π π') Γ hΓ
    (radialOriginalPinTest_relation_mono μ ν π π') hfinite hη hηmass
  refine ⟨H,hHm,hHs,hHmass,?_⟩
  intro ε hε
  obtain ⟨c,hc,h⟩ := hcap ε hε
  exact ⟨c,hc,fun x w r hr hr1 => h (Sum.inl (x,w)) r hr hr1,
    fun y v r hr hr1 => h (Sum.inr (y,v)) r hr hr1⟩

end
end Falconer
