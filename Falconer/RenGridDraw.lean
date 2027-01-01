import Falconer.RenBadSelection
import Falconer.RenTwoDraw
import Falconer.RenSamplingScale

/-! Combine the actual finite anchor Borel set, two independent
normalized draws and fixed moment occupancy. This does not require the
deep Ren theorem, only the supplied finite tests and their original law
mass bounds. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

theorem ren_conditioned_test_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (H S : Set X) {R u C r b : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hH : ENNReal.ofReal (R^(-u)/4) ≤ μ H)
    (hS : μ S ≤ ENNReal.ofReal (C*R^u*r^b)) :
    renConditionalLaw μ H S ≤ ENNReal.ofReal (4*C*R^(2*u)*r^b) := by
  have hp : 0 < R^(-u)/4 := by positivity
  calc
    _ ≤ (μ H)⁻¹ * μ S := renConditionalLaw_mass_le _ _ _
    _ ≤ (ENNReal.ofReal (R^(-u)/4))⁻¹ * ENNReal.ofReal (C*R^u*r^b) :=
      mul_le_mul' (ENNReal.inv_le_inv.mpr hH) hS
    _ = ENNReal.ofReal ((R^(-u)/4)⁻¹ * (C*R^u*r^b)) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), ENNReal.ofReal_inv_of_pos hp]
    _ = _ := by
      congr 1
      rw [Real.rpow_neg hR.le, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
      rw [show R^(2*u) = R^u*R^u by rw [show 2*u = u+u by ring,Real.rpow_add hR]]
      ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {I K : Type*} [Fintype I] [Fintype K]

/-- Actual two finite samples from the same original laws. The chosen
direction labels all have rounded successful anchor lists and every
chosen point has rich incidence in those lists. Both sets of net
occupancy inequalities follow from the fixed moment, not from a
hypothesized good sample. -/
theorem ren_grid_two_draw
    (α σ : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure σ]
    (hα : α univ ≤ 1) (G : Finset E) (m : ℕ) (width : ℝ)
    {R q t u C Cnet D : ℝ} {J : ℕ}
    (hR : 1 ≤ R) (hq : 0 ≤ q) (ht : 0 ≤ t) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hJ : (2:ℝ)*J ≤ R^(4*u))
    (hslack : (Cnet*R^D)*(2*(4*C)*R^(-2*u))^J < R^(-u)/4)
    (hbad : ENNReal.ofReal (R^(-u)) ≤
      σ (renBadDirections α G m width (ENNReal.ofReal (R^(-u)))))
    (S : I → Set E) (r b : I → ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hr : ∀ i, R⁻¹ ≤ r i)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ q)
    (hσ : ∀ i, σ (S i) ≤ ENNReal.ofReal (C*R^u*(r i)^b i))
    (hnet : (Fintype.card I : ℝ) ≤ Cnet*R^D)
    (P : K → Set E) (s : K → ℝ)
    (hP : ∀ i, MeasurableSet (P i)) (hs : ∀ i, R⁻¹ ≤ s i)
    (hαP : ∀ i, α (P i) ≤ ENNReal.ofReal (C*R^u*(s i)^t))
    (hnetP : (Fintype.card K : ℝ) ≤ Cnet*R^D) :
    let c := R^(-u)
    let B := renBadDirections α G m width (ENNReal.ofReal c)
    let rel := renBadSelectedRelation α G m width (ENNReal.ofReal c)
    let n := ⌈R^q⌉₊
    let p := ⌈R^t⌉₊
    ∃ l : Fin n → E, ∃ x : Fin p → E,
      (∀ i, l i ∈ B) ∧
      (∀ i, renSampleOccupancy (S i) l < ⌈R^(4*u)*(n:ℝ)*(r i)^b i⌉₊) ∧
      ENNReal.ofReal (c/4) ≤ α (renRichRegion rel l c) ∧
      (∀ j, x j ∈ renRichRegion rel l c) ∧
      (∀ i, renSampleOccupancy (P i) x < ⌈R^(4*u)*(p:ℝ)*(s i)^t⌉₊) := by
  classical
  dsimp
  let c := R^(-u)
  let B := renBadDirections α G m width (ENNReal.ofReal c)
  let rel := renBadSelectedRelation α G m width (ENNReal.ofReal c)
  let n := ⌈R^q⌉₊
  let p := ⌈R^t⌉₊
  let T := fun i => ⌈R^(4*u)*(n:ℝ)*(r i)^b i⌉₊
  let U := fun i => ⌈R^(4*u)*(p:ℝ)*(s i)^t⌉₊
  let badD : Set (Fin n → E) := {l | ∃ i, T i ≤ renSampleOccupancy (S i) l}
  let badP : Set (Fin p → E) := {x | ∃ i, U i ≤ renSampleOccupancy (P i) x}
  have hR0 : 0 < R := by linarith
  have hc : 0 < c := Real.rpow_pos_of_pos hR0 _
  have hn : 0 < n := by
    have hh := Nat.le_ceil (R^q)
    exact_mod_cast (show (0:ℝ) < n from (Real.rpow_pos_of_pos hR0 _).trans_le hh)
  have hB := renBadDirections_measurable α G m width (ENNReal.ofReal c)
  have hBpos : σ B ≠ 0 := ((ENNReal.ofReal_pos.mpr hc).trans_le hbad).ne'
  have hBfin : σ B ≠ ⊤ := measure_ne_top _ _
  let β := renConditionalLaw σ B
  letI : IsProbabilityMeasure β := renConditionalLaw_probability σ hBpos hBfin
  have hβB := renConditionalLaw_full σ hB hBpos hBfin
  have hβS (i : I) : β (S i) ≤ ENNReal.ofReal (4*C*R^(2*u)*(r i)^b i) :=
    ren_conditioned_test_bound σ B (S i) hR0 hC
      ((inv_nonneg.mpr hR0.le).trans (hr i))
      ((ENNReal.ofReal_le_ofReal (by linarith only [hc] : c/4 ≤ c)).trans hbad) (hσ i)
  have hd := ren_sampling_scale β hR hq hu (show 0 ≤ 4*C by positivity) hJ S r b hS hr hb hβS hnet
  have hD : MeasurableSet badD := by
    change MeasurableSet {l : Fin n → E | ∃ i, T i ≤ renSampleOccupancy (S i) l}
    rw [show {l : Fin n → E | ∃ i, T i ≤ renSampleOccupancy (S i) l} =
      ⋃ i, {l | T i ≤ renSampleOccupancy (S i) l} by ext; simp]
    exact MeasurableSet.iUnion fun i => renSampleOccupancy_measurableSet_ge (hS i)
  have hRrel := renBadSelectedRelation_measurable α G m width (ENNReal.ofReal c)
  have haemeas : ∀ᵐ w ∂β, w ∈ B := by
    rw [ae_iff]
    change β Bᶜ = 0
    rw [measure_compl hB (by simp),hβB,measure_univ,tsub_self]
  have hmean := renBadSelectedRelation_mean α β G m width (ENNReal.ofReal c) haemeas
  have hfail : Measure.pi (fun _ : Fin n => β) badD < ENNReal.ofReal (c/4) :=
    hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < c/4)).mpr hslack)
  obtain ⟨l,hl,hlD,hlmass⟩ := ren_iid_direction_draw hn rel hRrel α hα β hB hβB hc hmean badD hD hfail
  let H := renRichRegion rel l c
  let ρ := renConditionalLaw α H
  have hHpos : α H ≠ 0 := ((ENNReal.ofReal_pos.mpr (by positivity : 0 < c/4)).trans_le hlmass).ne'
  have hHfin : α H ≠ ⊤ := measure_ne_top _ _
  letI : IsProbabilityMeasure ρ := renConditionalLaw_probability α hHpos hHfin
  have hHfull := renConditionalLaw_full α (renRichRegion_measurable hRrel l c) hHpos hHfin
  have hρP (i : K) : ρ (P i) ≤ ENNReal.ofReal (4*C*R^(2*u)*(s i)^t) :=
    ren_conditioned_test_bound α H (P i) hR0 hC
      ((inv_nonneg.mpr hR0.le).trans (hs i)) hlmass (hαP i)
  have hpb := ren_sampling_scale ρ hR ht hu (show 0 ≤ 4*C by positivity) hJ P s (fun _ => t)
    hP hs (fun _ => ⟨ht,le_rfl⟩) hρP hnetP
  have hc1 : c ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hpfail : Measure.pi (fun _ : Fin p => ρ) badP < 1 := by
    refine hpb.trans_lt ?_
    rw [← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr
    linarith only [hslack,hc1]
  obtain ⟨x,hx,hxP⟩ := renSample_supported_good ρ p hHfull hpfail
  refine ⟨l,x,hl,?_,hlmass,hx,?_⟩
  · intro i
    exact lt_of_not_ge (fun hi => hlD ⟨i,hi⟩)
  · intro i
    exact lt_of_not_ge (fun hi => hxP ⟨i,hi⟩)

/-- Avoid any extra loss in rounding a threshold: a count strictly
below its ceiling is strictly below the real-valued bound. -/
theorem ren_count_below_ceiling {m : ℕ} {a : ℝ}
    (h : m < ⌈a⌉₊) : (m:ℝ) < a := Nat.lt_ceil.mp h

/-- An actual point in the selected rich region sees at least n c/4
distinct incident labels, before geometric tube deduplication. -/
theorem ren_rich_count_real {n : ℕ} (hn : 0 < n)
    (R : Set (E × E)) (l : Fin n → E) (x : E)
    {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ renRichRegion R l c) :
    (n:ℝ)*c/4 ≤ (renOccupancy R (fun i l => l i) l x : ℝ) := by
  have hi := (renRichRegion_count R l c x).mp hx
  have hn' : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hm := mul_le_mul_left' hi (n:ℝ≥0∞)
  rw [← mul_assoc, ENNReal.mul_inv_cancel hn' (by simp),one_mul] at hm
  have hv : (n:ℝ≥0∞) * ENNReal.ofReal (c/4) = ENNReal.ofReal ((n:ℝ)*(c/4)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [hv] at hm
  have hh := ENNReal.toReal_mono (by simp : ((renOccupancy R (fun i l => l i) l x : ℕ):ℝ≥0∞) ≠ ⊤) hm
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  simp only [ENNReal.toReal_natCast] at hh
  nlinarith

end
end Falconer
