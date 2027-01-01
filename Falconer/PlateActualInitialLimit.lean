import Falconer.PlateActualInitialComplete

/-! The genuine original-law diffuse budget and the finite transverse
cost select one start depth for the exact delayed coarse grid. -/
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical
set_option maxHeartbeats 1500000

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

def plateInitialRealCharge (α b a dim W B : ℝ) (start : ℕ) : ℝ :=
  (((∑ j ∈ Finset.Ico start (plateInitialEnd α start),
    ⌊1/(plateScale (j+1))^b⌋₊ : ℕ):ℝ)^2 *
    (B*(W*plateScale start)^(a-2*dim*α)))

theorem plateInitialRealCharge_nonneg {α b a dim W B : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (start : ℕ) :
    0 ≤ plateInitialRealCharge α b a dim W B start := by
  unfold plateInitialRealCharge plateScale
  positivity

theorem plateInitialRealCharge_tendsto {α b a dim W B : ℝ}
    (hα : 0 < α) (hb : 0 ≤ b) (hW : 0 < W) (hB : 0 ≤ B)
    (hgap : 0 < a-2*dim*α-8*b/α) :
    Tendsto (plateInitialRealCharge α b a dim W B) atTop (𝓝 0) :=
  plateActualInitial_pair_charge_tendsto hα hb hW hB hgap

theorem plateInitialRealCharge_ennreal {α b a dim W B : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B) (start : ℕ) :
    (((∑ j ∈ Finset.Ico start (plateInitialEnd α start),
      ⌊1/(plateScale (j+1))^b⌋₊ : ℕ):ℝ≥0∞)*
      (∑ j ∈ Finset.Ico start (plateInitialEnd α start), ⌊1/(plateScale (j+1))^b⌋₊ : ℕ)*
      ENNReal.ofReal (B*(W*plateScale start)^(a-2*dim*α))) =
      ENNReal.ofReal (plateInitialRealCharge α b a dim W B start) := by
  let N : ℕ := ∑ j ∈ Finset.Ico start (plateInitialEnd α start), ⌊1/(plateScale (j+1))^b⌋₊
  change (N:ℝ≥0∞)*(N:ℝ≥0∞)*ENNReal.ofReal (B*(W*plateScale start)^(a-2*dim*α)) =
    ENNReal.ofReal ((N:ℝ)^2 * (B*(W*plateScale start)^(a-2*dim*α)))
  rw [pow_two, ENNReal.ofReal_mul (show 0 ≤ (N:ℝ)*(N:ℝ) by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  simp

theorem plateInitialEnd_ge {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (n : ℕ) :
    n ≤ plateInitialEnd α n := by
  unfold plateInitialEnd
  have h : (n:ℝ) ≤ 4*(n:ℝ)/α := by
    apply (le_div_iff₀ hα).mpr
    nlinarith [mul_le_mul_of_nonneg_left hα1 (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast h.trans (Nat.le_ceil _)

/-- Both actual diffuse suprema and both actual numerical pair charges
choose a single admissible first deletion depth. The two mass estimates
must concern the original delayed table loss, not an updated stage law.
The geometric late-stage estimate is the remaining separate input. -/
theorem plateActualInitialLimit
    (C D : FrostmanCube d)
    (ξ η : Measure E) [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
    (coord : E ≃L[ℝ] (Fin d → ℝ))
    (X Y : Set E) (hX : IsCompact X) (hY : IsCompact Y)
    (hξ : (ξ.map coord) C.carrier = 1) (hη : (η.map coord) D.carrier = 1)
    (k : ℕ) (Exp Log : E × E → E) (S U : E → Set E)
    (hLog : ContinuousOn Log (Y ×ˢ X))
    (hLog' : ContinuousOn Log (X ×ˢ Y))
    (hYX : ∀ x ∈ Y, X ⊆ U x) (hXY : ∀ x ∈ X, Y ⊆ U x)
    (hE : ∀ x ∈ Y ∪ X, MapsTo (fun v => Exp (x,v)) (S x) (U x))
    (hL : ∀ x ∈ Y ∪ X, MapsTo (fun y => Log (x,y)) (U x) (S x))
    (hEL : ∀ x ∈ Y ∪ X, ∀ y ∈ U x, Exp (x,Log (x,y)) = y)
    (hLE : ∀ x ∈ Y ∪ X, ∀ v ∈ S x, Log (x,Exp (x,v)) = v)
    (hdiff : ∀ x ∈ Y, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      ξ ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    (hdiff' : ∀ x ∈ X, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
      η ((fun v => Exp (x,v)) '' (S x ∩ H)) = 0)
    {α b a₁ a₂ dim A₁ A₂ W₁ W₂ B₁ B₂ Ctail q ω : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hb : 0 ≤ b)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hW₁ : 0 < W₁) (hW₂ : 0 < W₂) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hgap₁ : 0 < a₁-2*dim*α-8*b/α) (hgap₂ : 0 < a₂-2*dim*α-8*b/α)
    (hCtail : 0 ≤ Ctail) (hq : 0 ≤ q) (hq1 : q < 1) (hω : 0 < ω)
    (M₀ L₀ M₁ L₁ : ℝ) (n₀ : ℕ)
    (hfirst : ∀ n ≥ n₀,
      let μ := ξ.map coord
      let ν := η.map coord
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      let band := plateGridScaleBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ k
      let revBand := plateGridScaleBand D (fun p => Log (coord.symm p.1,coord.symm p.2)) M₁ L₁ k
      let τ := fun j => (plateScale j)^b
      let hτ : ∀ j, 0 < τ j := fun j => by unfold τ plateScale; positivity
      (μ.prod ν) (⋃ j ∈ Finset.Ico n (plateInitialEnd α n),
        plateDelayedFirstLoss C D μ ν band revBand τ hτ n j) ≤
      plateDiffuseMass ξ X (plateActualResidual Y k Log) A₁ α n +
        (ENNReal.ofReal (plateInitialRealCharge α b a₁ dim W₁ B₁ n))^(1/(2:ℝ)))
    (hsecond : ∀ n ≥ n₀,
      let μ := ξ.map coord
      let ν := η.map coord
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      let band := plateGridScaleBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ k
      let revBand := plateGridScaleBand D (fun p => Log (coord.symm p.1,coord.symm p.2)) M₁ L₁ k
      let τ := fun j => (plateScale j)^b
      let hτ : ∀ j, 0 < τ j := fun j => by unfold τ plateScale; positivity
      (μ.prod ν) (⋃ j ∈ Finset.Ico n (plateInitialEnd α n),
        plateDelayedReverseLoss C D μ ν band revBand τ hτ n j) ≤
      plateDiffuseMass η Y (plateActualResidual X k Log) A₂ α n +
        (ENNReal.ofReal (plateInitialRealCharge α b a₂ dim W₂ B₂ n))^(1/(2:ℝ)))
    (hlate : ∀ n ≥ n₀, ∀ j ≥ plateInitialEnd α n,
      let μ := ξ.map coord
      let ν := η.map coord
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      let band := plateGridScaleBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ k
      let revBand := plateGridScaleBand D (fun p => Log (coord.symm p.1,coord.symm p.2)) M₁ L₁ k
      let τ := fun j => (plateScale j)^b
      let hτ : ∀ j, 0 < τ j := fun j => by unfold τ plateScale; positivity
      (μ.prod ν) (plateDelayedSet C D μ ν band revBand τ hτ n j \
        plateDelayedSet C D μ ν band revBand τ hτ n (j+1)) ≤
        ENNReal.ofReal Ctail * (ENNReal.ofReal q)^j) :
    ∃ n ≥ n₀,
      let μ := ξ.map coord
      let ν := η.map coord
      letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      ENNReal.ofReal (1/2) ≤ (μ.prod ν) (⋂ N, plateCoarseSet C D
        (fun j => (plateGridActualDelayed C D μ ν
          (fun p => Log (coord.symm p.1,coord.symm p.2))
          (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ M₁ L₁ k n b j).1) ω N) := by
  let e₁ := plateInitialRealCharge α b a₁ dim W₁ B₁
  let e₂ := plateInitialRealCharge α b a₂ dim W₂ B₂
  let J := plateInitialEnd α
  have hJ (n : ℕ) : n ≤ J n := plateInitialEnd_ge hα hα1 n
  obtain ⟨n,hn,hbudget⟩ := plateActualDiffusePair_choose_budget ξ η Y X hY hX k Exp Log S U
    hLog hLog' hYX hXY hE hL hEL hLE hdiff hdiff' hA₁ hA₂ hα hα e₁ e₂
    (plateInitialRealCharge_tendsto hα hb hW₁ hB₁ hgap₁)
    (plateInitialRealCharge_tendsto hα hb hW₂ hB₂ hgap₂)
    hq hq1 hCtail (show (0:ℝ) ≤ 0 by norm_num) J hJ n₀
  refine ⟨n,hn,?_⟩
  let μ := ξ.map coord
  let ν := η.map coord
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  let band := plateGridScaleBand C (fun p => Log (coord.symm p.1,coord.symm p.2)) M₀ L₀ k
  let revBand := plateGridScaleBand D (fun p => Log (coord.symm p.1,coord.symm p.2)) M₁ L₁ k
  let τ := fun j => (plateScale j)^b
  have hτ (j : ℕ) : 0 < τ j := by unfold τ plateScale; positivity
  have hsq₁ : (ENNReal.ofReal (e₁ n))^(1/(2:ℝ)) = ENNReal.ofReal (Real.sqrt (e₁ n)) := by
    rw [Real.sqrt_eq_rpow]
    exact (ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ e₁ n from plateInitialRealCharge_nonneg hW₁.le hB₁ n)
      (by norm_num : 0 ≤ (1:ℝ)/2))
  have hsq₂ : (ENNReal.ofReal (e₂ n))^(1/(2:ℝ)) = ENNReal.ofReal (Real.sqrt (e₂ n)) := by
    rw [Real.sqrt_eq_rpow]
    exact (ENNReal.ofReal_rpow_of_nonneg (show 0 ≤ e₂ n from plateInitialRealCharge_nonneg hW₂.le hB₂ n)
      (by norm_num : 0 ≤ (1:ℝ)/2))
  have htail : ENNReal.ofReal Ctail * (ENNReal.ofReal q)^(J n) * (1-ENNReal.ofReal q)⁻¹ =
      ENNReal.ofReal (Ctail*q^(J n)/(1-q)) := by
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hq1), ENNReal.ofReal_mul hCtail, ENNReal.ofReal_pow hq,
      ENNReal.ofReal_sub _ hq, ENNReal.ofReal_one, div_eq_mul_inv]
  let m₁ := plateDiffuseMass ξ X (plateActualResidual Y k Log) A₁ α n
  let m₂ := plateDiffuseMass η Y (plateActualResidual X k Log) A₂ α n
  have hbgt : ENNReal.ofReal (1/2) + ((m₁+(ENNReal.ofReal (e₁ n))^(1/(2:ℝ))+
      (m₂+(ENNReal.ofReal (e₂ n))^(1/(2:ℝ)))) + ENNReal.ofReal Ctail *
      (ENNReal.ofReal q)^(J n)*(1-ENNReal.ofReal q)⁻¹) ≤ 1 := by
    rw [hsq₁,hsq₂,htail]
    simpa only [m₁,m₂,add_assoc,zero_mul,zero_div,ENNReal.ofReal_zero,add_zero] using hbudget.le
  change ENNReal.ofReal (1/2) ≤ (μ.prod ν) (⋂ N, plateCoarseSet C D
    (fun j => (plateDelayedSeq C D μ ν band revBand τ hτ n j).1) ω N)
  apply plateDelayedCoarse_positive C D μ ν band revBand τ hτ n (J n) (hJ n)
    hξ hη (ENNReal.ofReal (1/2)) m₁ m₂ (ENNReal.ofReal (e₁ n)) (ENNReal.ofReal (e₂ n))
    (ENNReal.ofReal Ctail) (ENNReal.ofReal q) ω hω (hfirst n hn) (hsecond n hn) (hlate n hn)
  · apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact (le_add_self).trans hbgt
  · exact hbgt

end
end FrostmanCube
end Falconer
