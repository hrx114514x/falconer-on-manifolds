import Falconer.RenScalarGrowthQuantitative

namespace Falconer
noncomputable section
open Set Filter
open scoped Pointwise BigOperators
open Classical
set_option maxHeartbeats 2000000

/-! Exact post-growth transfer for simultaneous finite ring stages.
This avoids any unproved conversion to one-generator alternating syntax. -/
def renGeneratedIntervalBudget (d j : ℕ) (K : ℝ) : ℝ :=
    renScalarNext d (renScalarNext d (renScalarIterBudget d K j))

/-- Assuming a proved interval-generation input, the actual scalar-ring
closure yields a whole interval of good scalars around 1. -/
theorem renGenerated_interval_good {d : ℕ} {δ K M r : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hK : 1 ≤ K) (hM : 1 ≤ M)
    (X : Set (RenScalarSpace d)) (hX : X.Nonempty) (hXb : ∀ x∈X,∀ i, |x i| ≤ M)
    (h1 : renScalarGood δ X K 1) (S : Set ℝ)
    (hgood : ∀ a∈S, renScalarGood δ X K a) (j : ℕ)
    (hgrowth : ∀ v : ℝ, |v| ≤ r → ∃ a ∈ renScalarGenerated S j, |v-a| * M ≤ δ) :
    ∀ w : ℝ, |w-1| ≤ r → renScalarGood δ X (renGeneratedIntervalBudget d j K) w := by
  intro w hw
  let B := renScalarIterBudget d K j
  have hB : 1 ≤ B := renScalarIterBudget_ge_one hK j
  have hBase' (n : ℕ) : K ≤ renScalarIterBudget d K n := by
    induction n with
    | zero => exact le_rfl
    | succ n ihn => exact ihn.trans (renScalarIterBudget_step_ge hK n)
  have hBase : K ≤ B := hBase' j
  have h1B := renScalarGood_mono hBase h1
  obtain ⟨a,ha,hres⟩ := hgrowth (w-1) hw
  have ha' := renScalarGood_generated hδ hK hX hXb h1 S hgood j a
    ha
  have hres' : |(w-1)-a| ≤ B := by
    calc
      |(w-1)-a| ≤ |(w-1)-a| * M := by
        simpa using mul_le_mul_of_nonneg_left hM (abs_nonneg ((w-1)-a))
      _ ≤ δ := hres
      _ ≤ 1 := hδ₁
      _ ≤ B := hB
  have hv := renScalarGood_perturb hδ hB hX hXb h1B ha' hres hres'
  have hnext := renScalarNext_mono_self (d:=d) hB
  have h1next := renScalarGood_mono hnext h1B
  have hnext1 : 1 ≤ renScalarNext d B := hB.trans hnext
  have hsum := (renScalarGood_arithmetic hδ hnext1 hX hXb h1next h1next hv).1
  simpa [renGeneratedIntervalBudget,B] using hsum


theorem renGenerated_mixed_interval {d : ℕ} {δ K M r : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hr₂ : r ≤ (1:ℝ)/2)
    (X Y : Set (RenScalarSpace d)) (hX : X.Nonempty)
    (hXb : ∀ x∈X,∀ i, |x i| ≤ M) (hY : renSliceBounded Y)
    (h1 : renScalarGood δ X K 1) (S : Set ℝ)
    (hgood : ∀ a∈S, renScalarGood δ X K a) (j : ℕ)
    (hgrowth : ∀ v : ℝ, |v| ≤ r → ∃ a ∈ renScalarGenerated S j, |v-a| * M ≤ δ)
    (b : ℝ) :
    ∀ w : ℝ, |w-1| ≤ r →
      (renBSGBallNum δ (X+(w*b) • Y):ℝ) ≤
        renSliceRuzsaCost d^2 * renSliceDilationCost d 2^2 *
          (renGeneratedIntervalBudget d j K)^2 * renBSGBallNum δ (X+b • Y) := by
  have hAll := renGenerated_interval_good hδ hδ₁ hK hM X hX hXb h1 S hgood j hgrowth
  have hOne := hAll 1 (by simpa using hr)
  have hK' : 1 ≤ renGeneratedIntervalBudget d j K := by simpa using hOne.1
  intro w hw
  exact renSlice_good_mixed_band hδ hK' X Y ⟨M,hXb⟩ hY hX b w hOne (hAll w hw) (hw.trans hr₂)


/-- Conditional final actual weighted scalar mixed-sum band. Only the
finite real interval growth premise remains. The original generators
and original mixed slice bound are used without changing either slice. -/
theorem renSliceScalar_weighted_mixed_from_real_growth
    {α μ τ C₀ : ℝ} (hα : 0<α) (hμ : 0≤μ) (hτ : 0<τ) (hC₀ : 0<C₀)
    (hProp : renRealIntervalGrowth α (2*(1+μ))) :
    ∃ e : ℝ, 0<e ∧ ∃ j : ℕ, ∀ᶠ R : ℝ in atTop,
      ∀ (A : Finset ℝ) (w : ℝ → ℝ),
        (∀ x∈A,0≤w x) → (∑ x∈A,w x)=1 →
        (∀ x∈A, |x|≤R^e) →
        (∀ c r, R⁻¹≤r → r≤1 → renSliceScalarMass A w c r ≤ C₀*R^e*r^(2*α)) →
        ∀ (d : ℕ) (X Y : Set (RenScalarSpace d)) (K b : ℝ),
          1≤K → X.Nonempty → (∀ x∈X,∀ i, |x i|≤R^μ) →
          renSliceBounded Y →
          renScalarGood R⁻¹ X K 1 →
          (∀ a∈A, renScalarGood R⁻¹ X K a) →
          ∀ v : ℝ, |v-1|≤R^(-τ) →
            (renBSGBallNum R⁻¹ (X+(v*b) • Y):ℝ) ≤
              renSliceRuzsaCost d^2 * renSliceDilationCost d 2^2 *
                (renGeneratedIntervalBudget d j K)^2 * renBSGBallNum R⁻¹ (X+b • Y) := by
  obtain ⟨e,he,j,hgen⟩ := renSliceScalar_interval_from_real_growth hα hμ hτ hC₀ hProp
  refine ⟨e,he,j,?_⟩
  filter_upwards [hgen,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hτ).eventually_ge_atTop (2:ℝ)] with R hgen' hR hlarge
  have hR0 : 0<R := by linarith
  have hδ : 0<R⁻¹ := by positivity
  have hδ1 : R⁻¹≤1 := (inv_le_one₀ hR0).mpr hR
  have hr : 0≤R^(-τ) := Real.rpow_nonneg hR0.le _
  have hr2 : R^(-τ)≤(1:ℝ)/2 := by
    rw [Real.rpow_neg hR0.le,inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlarge
  intro A w hw ht hA hF d X Y K b hK hX hXb hY h1 hgood v hv
  exact renGenerated_mixed_interval hδ hδ1 hK (Real.one_le_rpow hR hμ)
    hr hr2 X Y hX hXb hY h1 (↑A : Set ℝ) hgood j (hgen' A w hw ht hA hF) b v hv

end
end Falconer
