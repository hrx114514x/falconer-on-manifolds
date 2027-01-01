import Falconer.IntervalPotentialPayment
import Falconer.ActualDescentLosses

open Set
namespace Falconer
noncomputable section

/-- The actual common cutoff c is the last depth where either
original class excess profile is at most β. Its range and both
remaining profile lower bounds follow from the actual growth and
Lipschitz hypotheses, not separate endpoint choices. -/
theorem actual_outer_profile_cutoff
    (A₁ A₂ : ℕ→ℝ) (N : ℕ) (d χ β e : ℝ)
    (hN : 0<N) (hd : 0<d) (hχ : 0<χ) (hβ : 0<β) (he : 0≤e)
    (hsmall : β+e<χ/4) (hlarge : 2*d≤β*(N:ℝ))
    (hzero₁ : A₁ 0=0) (hzero₂ : A₂ 0=0)
    (hLip₁ : ∀ i j : ℕ, i≤j → |A₁ j-A₁ i|≤d/(N:ℝ)*((j:ℝ)-i))
    (hLip₂ : ∀ i j : ℕ, i≤j → |A₂ j-A₂ i|≤d/(N:ℝ)*((j:ℝ)-i))
    (hGrowth₁ : ∀ j≤N, χ*(j:ℝ)/(N:ℝ)-e≤A₁ j)
    (hGrowth₂ : ∀ j≤N, χ*(j:ℝ)/(N:ℝ)-e≤A₂ j) :
    ∃ c : ℕ, c≤N ∧ min (A₁ c) (A₂ c)≤β ∧
      (∀ j≤N, c<j → β<A₁ j ∧ β<A₂ j) ∧
      β*(N:ℝ)/(2*d)≤(c:ℝ) ∧ 4*(c:ℝ)<N ∧
      (∀ j, c≤j → j≤N → β-d/(N:ℝ)≤A₁ j ∧ β-d/(N:ℝ)≤A₂ j) ∧
      min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)≤β+e := by
  classical
  let T := (Finset.range (N+1)).filter (fun j=>min (A₁ j) (A₂ j)≤β)
  have hT : T.Nonempty := ⟨0,by simp [T,hzero₁,hzero₂,hβ.le]⟩
  let c := T.max' hT
  have hc : c∈T := T.max'_mem hT
  have hcN : c≤N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hc).1)
  have hcA : min (A₁ c) (A₂ c)≤β := (Finset.mem_filter.mp hc).2
  have hnext : ∀ j≤N, c<j → β<A₁ j ∧ β<A₂ j := by
    intro j hjN hcj
    have hn : j∉T := fun hj => (not_le_of_gt hcj) (T.le_max' _ hj)
    have h : β<min (A₁ j) (A₂ j) := by
      by_contra! hh
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjN),hh⟩)
    exact ⟨h.trans_le (min_le_left _ _),h.trans_le (min_le_right _ _)⟩
  have hNc : (0:ℝ)<N := by exact_mod_cast hN
  have hcupper : 4*(c:ℝ)<N := by
    rcases min_le_iff.mp hcA with H|H
    · have H' := hGrowth₁ c hcN
      by_contra! h
      have Hr : (N:ℝ)/4≤c := by linarith
      have Hmul := mul_le_mul_of_nonneg_left Hr hχ.le
      have Hdiv : χ/4≤χ*(c:ℝ)/(N:ℝ) := (le_div_iff₀ hNc).2 (by nlinarith)
      linarith
    · have H' := hGrowth₂ c hcN
      by_contra! h
      have Hr : (N:ℝ)/4≤c := by linarith
      have Hmul := mul_le_mul_of_nonneg_left Hr hχ.le
      have Hdiv : χ/4≤χ*(c:ℝ)/(N:ℝ) := (le_div_iff₀ hNc).2 (by nlinarith)
      linarith
  have hcN' : c<N := by exact_mod_cast (show (c:ℝ)<N by linarith)
  have hcnext := hnext (c+1) (by omega) (by omega)
  have hcLower : β-d/(N:ℝ)≤A₁ c ∧ β-d/(N:ℝ)≤A₂ c := by
    have H₁ := (abs_le.mp (hLip₁ c (c+1) (by omega))).2
    have H₂ := (abs_le.mp (hLip₂ c (c+1) (by omega))).2
    push_cast at H₁ H₂
    constructor <;> linarith [hcnext.1,hcnext.2]
  have hclower : β*(N:ℝ)/(2*d)≤(c:ℝ) := by
    have ha₁ := (abs_le.mp (hLip₁ 0 (c+1) (by omega))).2
    rw [hzero₁] at ha₁
    push_cast at ha₁
    have H : β<d/(N:ℝ)*((c:ℝ)+1) := by linarith [hcnext.1]
    have H' := (lt_div_iff₀ hNc).1 (show β<d*((c:ℝ)+1)/(N:ℝ) by
      convert H using 1 <;> ring)
    apply (div_le_iff₀ (by positivity : 0<2*d)).2
    nlinarith
  have hpost : ∀ j, c≤j → j≤N → β-d/(N:ℝ)≤A₁ j ∧ β-d/(N:ℝ)≤A₂ j := by
    intro j hj hjN
    rcases eq_or_lt_of_le hj with h|h
    · simpa only [← h] using hcLower
    · obtain ⟨H₁,H₂⟩ := hnext j hjN h
      have hdn : 0≤d/(N:ℝ) := by positivity
      constructor <;> linarith
  have hmin₁ := depthMinimumValue_spec A₁ (a:=0) (t:=c) (by omega)
  have hmin₂ := depthMinimumValue_spec A₂ (a:=0) (t:=c) (by omega)
  obtain ⟨m₁,hm₁,heq₁⟩ := hmin₁
  obtain ⟨m₂,hm₂,heq₂⟩ := hmin₂
  have hAmin₁ : -e≤A₁ m₁ := by
    have H := hGrowth₁ m₁ (le_trans hm₁.2.1 hcN)
    have H' : 0≤χ*(m₁:ℝ)/(N:ℝ) := by positivity
    linarith
  have hAmin₂ : -e≤A₂ m₂ := by
    have H := hGrowth₂ m₂ (le_trans hm₂.2.1 hcN)
    have H' : 0≤χ*(m₂:ℝ)/(N:ℝ) := by positivity
    linarith
  refine ⟨c,hcN,hcA,hnext,hclower,hcupper,hpost,?_⟩
  unfold profileIntervalCost
  rw [heq₁,heq₂]
  rcases min_le_iff.mp hcA with H|H
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The two true remaining interval potentials have the exact
lower bound used by the final outer paired angular estimate. -/
theorem actual_outer_profile_potentials
    (A₁ A₂ : ℕ→ℝ) (l β e : ℝ) (h : ℕ) {c N : ℕ} (hcN : c≤N) (hl : 0≤l)
    (hpost : ∀ j, c≤j → j≤N → β-e≤A₁ j ∧ β-e≤A₂ j) :
    2*β-2*e ≤ intervalPotential A₁ l h c N ∧
      2*β-2*e ≤ intervalPotential A₂ l h c N := by
  constructor
  · have H := intervalPotential_lower_bound A₁ l (β-e) hcN hl (h:=h)
      (fun j hj hjN=>(hpost j hj hjN).1)
    linarith
  · have H := intervalPotential_lower_bound A₂ l (β-e) hcN hl (h:=h)
      (fun j hj hjN=>(hpost j hj hjN).2)
    linarith
end
end Falconer
