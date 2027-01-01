import Falconer.PlateDiffuseUniform
import Falconer.PlateInitialLoss

/-! The actual diffuse original-law supremum pays the initial batch,
without assuming a rate. This marries the compact-support band result
with the two-orientation retained mass theorem. -/
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Falconer
noncomputable section
variable {P X E : Type*} [PseudoMetricSpace P] [CompactSpace P]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E]

/-- Supremum of actual original measure band masses, not normalized fibre
mass after earlier deletions. -/
def plateDiffuseMass (μ : Measure X) (K : Set X)
    (L : P × X → E) (C α : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ p : P, μ (K ∩ {x | ‖L (p,x)‖ ≤ C * (2 : ℝ)^(-α * j)})

theorem plateDiffuseMass_le_total (μ : Measure X) (K : Set X)
    (L : P × X → E) (C α : ℝ) (j : ℕ) :
    plateDiffuseMass μ K L C α j ≤ μ K := by
  unfold plateDiffuseMass
  exact iSup_le fun p => measure_mono inter_subset_left

theorem plateDiffuseMass_ne_top (μ : Measure X) [IsFiniteMeasure μ]
    (K : Set X) (L : P × X → E) (C α : ℝ) (j : ℕ) :
    plateDiffuseMass μ K L C α j ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_ne_top μ K) (plateDiffuseMass_le_total μ K L C α j)

theorem plateDiffuseMass_bound (μ : Measure X) (K : Set X)
    (L : P × X → E) (C α : ℝ) (j : ℕ) (p : P) :
    μ (K ∩ {x | ‖L (p,x)‖ ≤ C * (2 : ℝ)^(-α * j)}) ≤ plateDiffuseMass μ K L C α j :=
  le_iSup (fun q : P => μ (K ∩ {x | ‖L (q,x)‖ ≤ C * (2 : ℝ)^(-α * j)})) p

/-- Actual band mass supremum converges to zero, with no power assumption. -/
theorem plateDiffuseMass_tendsto (μ : Measure X) [IsFiniteMeasure μ]
    (K : Set X) (hK : IsCompact K) (L : P × X → E)
    (hL : ContinuousOn L (univ ×ˢ K))
    (hz : ∀ p : P, μ (K ∩ {x | L (p,x) = 0}) = 0)
    (C α : ℝ) (hC : 0 < C) (hα : 0 < α) :
    Tendsto (fun j => (plateDiffuseMass μ K L C α j).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := plateBand_vector_uniform_dyadic_on_support μ K hK L hL hz
    (show 0 < ENNReal.ofReal (ε/2) by positivity) hC hα
  refine ⟨N,fun j hj => ?_⟩
  have hb : plateDiffuseMass μ K L C α j ≤ ENNReal.ofReal (ε/2) := by
    apply iSup_le
    intro p
    exact (hN j hj p).le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  linarith

/-- Actual Euclidean normalization of a nonzero logarithm: the
directional band transfers to the unnormalized log band using the
uniform upper radius. This only needs the upper radius to bound loss. -/
theorem plateDiffuse_direction_subset {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℝ E]
    (K : Set X) (Log : P × X → W) (normal : P → W →L[ℝ] E)
    (C : ℝ) (hC : 0 ≤ C) (p : P)
    (hpos : ∀ x ∈ K, Log (p,x) ≠ 0)
    (hupper : ∀ x ∈ K, ‖Log (p,x)‖ ≤ C)
    {r : ℝ} (hr : 0 ≤ r) :
    K ∩ {x | ‖normal p (‖Log (p,x)‖⁻¹ • Log (p,x))‖ ≤ r} ⊆
      K ∩ {x | ‖normal p (Log (p,x))‖ ≤ C*r} := by
  rintro x ⟨hx,hband⟩
  refine ⟨hx,?_⟩
  have hp : 0 < ‖Log (p,x)‖ := norm_pos_iff.mpr (hpos x hx)
  have he : Log (p,x) = ‖Log (p,x)‖ • (‖Log (p,x)‖⁻¹ • Log (p,x)) := by
    rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  change ‖normal p (Log (p,x))‖ ≤ C*r
  calc
    _ = ‖Log (p,x)‖ * ‖normal p (‖Log (p,x)‖⁻¹ • Log (p,x))‖ := by
      conv_lhs => rw [he]
      rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp.le]
    _ ≤ ‖Log (p,x)‖*r := mul_le_mul_of_nonneg_left hband hp.le
    _ ≤ C*r := mul_le_mul_of_nonneg_right (hupper x hx) hr

/-- Thus every actual directional band at the initial enlarged width
is bounded by the SAME original-log mass supremum. -/
theorem plateDiffuse_direction_mass {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℝ E]
    (μ : Measure X) (K : Set X) (Log : P × X → W)
    (normal : P → W →L[ℝ] E) (C A α : ℝ) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (p : P)
    (hpos : ∀ x ∈ K, Log (p,x) ≠ 0)
    (hupper : ∀ x ∈ K, ‖Log (p,x)‖ ≤ C) (j : ℕ) :
    μ (K ∩ {x | ‖normal p (‖Log (p,x)‖⁻¹ • Log (p,x))‖ ≤ A * (2 : ℝ)^(-α*j)}) ≤
      plateDiffuseMass μ K (fun z => normal z.1 (Log z)) (C*A) α j := by
  apply (measure_mono (plateDiffuse_direction_subset K Log normal C hC p hpos hupper
    (show 0 ≤ A*(2:ℝ)^(-α*j) by positivity))).trans
  simpa [mul_assoc] using plateDiffuseMass_bound μ K (fun z => normal z.1 (Log z)) (C*A) α j p

/-- A continuous family of normal projections and the shared Log
map on the compact pin/source collar have one uniform log-radius bound.
The initial angular mass smallness is a consequence, not a hypothesis. -/
theorem plateDiffuse_actual_direction_small {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] (K : Set X) (hK : IsCompact K)
    (Log : P × X → W) (normal : P → W →L[ℝ] E)
    (hLog : ContinuousOn Log (univ ×ˢ K)) (hn : Continuous normal)
    (hpos : ∀ p x, x ∈ K → Log (p,x) ≠ 0)
    (hz : ∀ p : P, μ (K ∩ {x | normal p (Log (p,x)) = 0}) = 0)
    {ε : ℝ≥0∞} (he : 0 < ε) {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ p : P,
      μ (K ∩ {x | ‖normal p (‖Log (p,x)‖⁻¹ • Log (p,x))‖ ≤ A * (2 : ℝ)^(-α*j)}) < ε := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn hLog
  let M := max 1 C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hupper : ∀ p x, x ∈ K → ‖Log (p,x)‖ ≤ M := fun p x hx =>
    (hC _ ⟨mem_univ _,hx⟩).trans (le_max_right _ _)
  let L := fun z : P × X => normal z.1 (Log z)
  have hL : ContinuousOn L (univ ×ˢ K) :=
    (hn.comp continuous_fst).continuousOn.clm_apply hLog
  obtain ⟨N,hN⟩ := plateBand_vector_uniform_dyadic_on_support μ K hK L hL hz he
    (mul_pos hM hA) hα
  refine ⟨N,fun j hj p => lt_of_le_of_lt (measure_mono ?_) (hN j hj p)⟩
  simpa [L, mul_assoc] using (plateDiffuse_direction_subset K Log normal M hM.le p
    (hpos p) (hupper p) (show 0 ≤ A*(2:ℝ)^(-α*j) by positivity))

/-- A single sufficiently late first deletion depth makes both actual
diffuse-band suprema, both transverse initial sqrt payments and both
geometric tails small. Retained mass is measured against the original
probability, rather than per-stage conditioned laws. -/
theorem plateDiffuseActual_choose_depth
    {Q Y F : Type*} [PseudoMetricSpace Q] [CompactSpace Q]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup F]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (K : Set X) (hK : IsCompact K) (D : Set Y) (hD : IsCompact D)
    (L : P × X → E) (hL : ContinuousOn L (univ ×ˢ K))
    (hz : ∀ p : P, μ (K ∩ {x | L (p,x) = 0}) = 0)
    (V : Q × Y → F) (hV : ContinuousOn V (univ ×ˢ D))
    (hz' : ∀ p : Q, ν (D ∩ {x | V (p,x) = 0}) = 0)
    {A B α β : ℝ} (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β)
    (e₁ e₂ retained : ℕ → ℝ)
    (he₁ : Tendsto e₁ atTop (𝓝 0)) (he₂ : Tendsto e₂ atTop (𝓝 0))
    {q C₁ C₂ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (J : ℕ → ℕ) (hJ : ∀ n, n ≤ J n)
    (hret : ∀ n, 1-retained n ≤ (plateDiffuseMass μ K L A α n).toReal + Real.sqrt (e₁ n) +
      (plateDiffuseMass ν D V B β n).toReal + Real.sqrt (e₂ n) +
      C₁*q^(J n)/(1-q) + C₂*q^(J n)/(1-q))
    (n₀ : ℕ) : ∃ n ≥ n₀, (1/2:ℝ) < retained n :=
  plate_choose_initial_positive_retained _ _ e₁ e₂ retained
    (plateDiffuseMass_tendsto μ K hK L hL hz A α hA hα)
    (plateDiffuseMass_tendsto ν D hD V hV hz' B β hB hβ)
    he₁ he₂ hq hq1 hC₁ hC₂ J hJ hret n₀

/-- In ENNReal form, the actual diffuse payments and the nonnegative
transverse and late real payments fit the half-mass budget required by
the coarse-limit theorem. No prior retained-mass estimate is required. -/
theorem plateDiffuseActual_choose_budget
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
    (n₀ : ℕ) : ∃ n ≥ n₀,
      ENNReal.ofReal (1/2) + (plateDiffuseMass μ K L A α n + ENNReal.ofReal (Real.sqrt (e₁ n)) +
      plateDiffuseMass ν D V B β n + ENNReal.ofReal (Real.sqrt (e₂ n)) +
      ENNReal.ofReal (C₁*q^(J n)/(1-q)) + ENNReal.ofReal (C₂*q^(J n)/(1-q))) < 1 := by
  obtain ⟨n, hn, hsmall⟩ := plate_choose_initial_depth
    (fun n => (plateDiffuseMass μ K L A α n).toReal)
    (fun n => (plateDiffuseMass ν D V B β n).toReal) e₁ e₂
    (plateDiffuseMass_tendsto μ K hK L hL hz A α hA hα)
    (plateDiffuseMass_tendsto ν D hD V hV hz' B β hB hβ)
    he₁ he₂ hq hq1 hC₁ hC₂ J hJ n₀
  refine ⟨n,hn,?_⟩
  have htail₁ : 0 ≤ C₁*q^(J n)/(1-q) := div_nonneg (mul_nonneg hC₁ (pow_nonneg hq _)) (sub_nonneg.mpr hq1.le)
  have htail₂ : 0 ≤ C₂*q^(J n)/(1-q) := div_nonneg (mul_nonneg hC₂ (pow_nonneg hq _)) (sub_nonneg.mpr hq1.le)
  have hmass₁ := ENNReal.ofReal_toReal (plateDiffuseMass_ne_top μ K L A α n)
  have hmass₂ := ENNReal.ofReal_toReal (plateDiffuseMass_ne_top ν D V B β n)
  rw [← hmass₁,← hmass₂,← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_add (by positivity) htail₁,
    ← ENNReal.ofReal_add (by positivity) htail₂,
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by linarith)


end
end Falconer
