import Falconer.PlateActualDiffusePair

/-! Every sufficiently large initial depth leaves any prescribed retained
probability less than one, with all payments in the original law. -/
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Falconer
noncomputable section
variable {P X E : Type*} [PseudoMetricSpace P] [CompactSpace P]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E]

theorem plateDiffuseActual_eventual_budget
    {Q Y F : Type*} [PseudoMetricSpace Q] [CompactSpace Q]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup F]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (K : Set X) (hK : IsCompact K) (D : Set Y) (hD : IsCompact D)
    (L : P × X → E) (hL : ContinuousOn L (univ ×ˢ K))
    (hz : ∀ p : P, μ (K ∩ {x | L (p,x) = 0}) = 0)
    (V : Q × Y → F) (hV : ContinuousOn V (univ ×ˢ D))
    (hz' : ∀ p : Q, ν (D ∩ {x | V (p,x) = 0}) = 0)
    {A B α β : ℝ} (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β)
    (e₁ e₂ : ℕ → ℝ)
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    {q C₁ C₂ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (J : ℕ → ℕ) (hJ : ∀ n, n ≤ J n)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal θ + (plateDiffuseMass μ K L A α n + ENNReal.ofReal (Real.sqrt (e₁ n)) +
      plateDiffuseMass ν D V B β n + ENNReal.ofReal (Real.sqrt (e₂ n)) +
      ENNReal.ofReal (C₁*q^(J n)/(1-q)) + ENNReal.ofReal (C₂*q^(J n)/(1-q))) < 1 := by
  have h1 := plate_initial_sqrt_loss_tendsto_zero _ e₁
    (plateDiffuseMass_tendsto μ K hK L hL hz A α hA hα) he₁
  have h2 := plate_initial_sqrt_loss_tendsto_zero _ e₂
    (plateDiffuseMass_tendsto ν D hD V hV hz' B β hB hβ) he₂
  have h3 := plate_late_geometric_budget_tendsto_zero hq hq1 hC₁ J hJ
  have h4 := plate_late_geometric_budget_tendsto_zero hq hq1 hC₂ J hJ
  have ht := ((h1.add h2).add h3).add h4
  simp only [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hθ1))] with n hsmall
  have htail₁ : 0 ≤ C₁*q^(J n)/(1-q) := div_nonneg (mul_nonneg hC₁ (pow_nonneg hq _)) (sub_nonneg.mpr hq1.le)
  have htail₂ : 0 ≤ C₂*q^(J n)/(1-q) := div_nonneg (mul_nonneg hC₂ (pow_nonneg hq _)) (sub_nonneg.mpr hq1.le)
  have hmass₁ := ENNReal.ofReal_toReal (plateDiffuseMass_ne_top μ K L A α n)
  have hmass₂ := ENNReal.ofReal_toReal (plateDiffuseMass_ne_top ν D V B β n)
  rw [← hmass₁,← hmass₂,← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) htail₁,
    ← ENNReal.ofReal_add (by positivity) htail₂,
    ← ENNReal.ofReal_add hθ (by positivity),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)


end

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem plateActualDiffusePair_eventual_budget
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D K : Set E) (hD : IsCompact D) (hKc : IsCompact K)
    (k : ℕ) (Exp Log : E × E → E) (S T : E → Set E)
    (hLog : ContinuousOn Log (D ×ˢ K))
    (hLog' : ContinuousOn Log (K ×ˢ D))
    (hKT : ∀ x ∈ D, K ⊆ T x) (hDT : ∀ x ∈ K, D ⊆ T x)
    (hE : ∀ x ∈ D ∪ K, MapsTo (fun v => Exp (x,v)) (S x) (T x))
    (hL : ∀ x ∈ D ∪ K, MapsTo (fun y => Log (x,y)) (T x) (S x))
    (hEL : ∀ x ∈ D ∪ K, ∀ y ∈ T x, Exp (x, Log (x,y)) = y)
    (hLE : ∀ x ∈ D ∪ K, ∀ v ∈ S x, Log (x, Exp (x,v)) = v)
    (hdiff : ∀ x ∈ D, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      μ ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    (hdiff' : ∀ x ∈ K, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      ν ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    {A B α β : ℝ} (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β)
    (e₁ e₂ : ℕ → ℝ)
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    {q C₁ C₂ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (J : ℕ → ℕ) (hJ : ∀ n, n ≤ J n)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal θ +
      (plateDiffuseMass μ K (plateActualResidual D k Log) A α n +
       ENNReal.ofReal (Real.sqrt (e₁ n)) +
       plateDiffuseMass ν D (plateActualResidual K k Log) B β n +
       ENNReal.ofReal (Real.sqrt (e₂ n)) +
       ENNReal.ofReal (C₁*q^(J n)/(1-q)) +
       ENNReal.ofReal (C₂*q^(J n)/(1-q))) < 1 := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  letI : CompactSpace ↥(plateOrthogonalParameter (E:=E) k) :=
    isCompact_iff_compactSpace.mp (plateOrthogonalParameter_compact k)
  apply plateDiffuseActual_eventual_budget μ ν K hKc D hD
    (plateActualResidual D k Log)
    (plateActualResidual_continuousOn D K k Log hLog) _
    (plateActualResidual K k Log)
    (plateActualResidual_continuousOn K D k Log hLog') _
    hA hB hα hβ e₁ e₂ he₁ he₂ hq hq1 hC₁ hC₂ J hJ hθ hθ1
  · exact plateActualResidual_zero_mass μ D K k Exp Log S T hKT
      (fun x hx => hE x (Or.inl hx)) (fun x hx => hL x (Or.inl hx))
      (fun x hx => hEL x (Or.inl hx)) (fun x hx => hLE x (Or.inl hx)) hdiff
  · exact plateActualResidual_zero_mass ν K D k Exp Log S T hDT
      (fun x hx => hE x (Or.inr hx)) (fun x hx => hL x (Or.inr hx))
      (fun x hx => hEL x (Or.inr hx)) (fun x hx => hLE x (Or.inr hx)) hdiff'

end
end Falconer
