import Falconer.RadialBootstrapClosure
import Falconer.RadialCoveredDepths

/-! Fixed-law consequence of finite-depth radial bootstrap. A common
relation from only cofinally many admissible depths inherits the plate
tests at *every* depth; rerun the finite theorem on that common relation
at all depths. This does not treat sparse depths as comparable. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

variable {X P : Type*} [MeasurableSpace X]

/-- A cofinal family of admissible depths suffices for the *fixed common*
relation's input plate tests by monotonicity; it does not suffice directly
for output tests with a depth-dependent growing loss. -/
theorem radial_common_input_all_depths
    (F : Set X → P → ℝ → ℝ≥0∞)
    (hrel : ∀ pin r, Monotone (fun G : Set X => F G pin r))
    (Γ : Set X) (G : ℕ → Set X) (A : Set ℕ) (B : ℝ → ℝ≥0∞)
    (hcofinal : ∀ N : ℕ, ∃ M ≥ N, M ∈ A)
    (hsub : ∀ N ∈ A, Γ ⊆ G N)
    (hbound : ∀ N ∈ A, ∀ pin r, radialDepthRadius N ≤ r → r ≤ 1 →
      F (G N) pin r ≤ B r) :
    ∀ N pin r, radialDepthRadius N ≤ r → r ≤ 1 → F Γ pin r ≤ B r := by
  intro N pin r hr hr1
  obtain ⟨M,hMN,hMA⟩ := hcofinal N
  exact ((hrel pin r) (hsub M hMA)).trans
    (hbound M hMA pin r ((radialDepthRadius_anti hMN).trans hr) hr1)

/-- For arbitrarily small loss in original measure, the finite theorem
on all depths yields an actual fixed subrelation with one all-scale
exponent. All constants may depend on the prescribed loss and slack. -/
theorem radialAvailable_fixed_loss
    (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞) (Γ : Set X)
    (hΓ : MeasurableSet Γ)
    (hrel : ∀ pin r, Monotone (fun G : Set X => F G pin r))
    {τ ε : ℝ} (hε : 0 < ε) (h : radialAvailable μ F Γ τ)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ H : Set X, MeasurableSet H ∧ H ⊆ Γ ∧ μ (Γ \ H) ≤ η ∧
      ∃ c : ℝ, 0 < c ∧ ∀ pin r, 0 < r → r ≤ 1 →
        F H pin r ≤ ENNReal.ofReal (c*r^(τ-ε)) := by
  classical
  obtain ⟨C,ρ,N₀,hC,hρ,hG⟩ := h ε hε
  have hvalid : ∀ N : ℕ, ∃ G : Set X, MeasurableSet G ∧ G ⊆ Γ ∧
      (N₀ ≤ N → μ (Γ \ G) ≤ C*ρ^N ∧ radialCapEstimate F G τ ε N) := by
    intro N
    by_cases hn : N₀ ≤ N
    · obtain ⟨G,hGm,hGs,hGl,hGc⟩ := hG N hn
      exact ⟨G,hGm,hGs,fun _ => ⟨hGl,hGc⟩⟩
    · exact ⟨Γ,hΓ,Subset.rfl,fun hh => False.elim (hn hh)⟩
  choose G hGm hGs hGlc using hvalid
  let D := fun N => Γ \ G N
  have hDm : ∀ N, MeasurableSet (D N) := fun N => hΓ.diff (hGm N)
  let A := {N : ℕ | N₀ ≤ N}
  have hD : ∀ N ∈ A, μ (D N) ≤ C*ρ^N := fun N hn => (hGlc N hn).1
  have hf : C*(1-ρ)⁻¹ ≠ ⊤ :=
    (ENNReal.mul_lt_top hC (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hρ))).ne
  have ht : Tendsto (fun n : ℕ => (C*(1-ρ)⁻¹)*ρ^n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ)
      (Or.inr hf)
  obtain ⟨m,hm,hsmall⟩ := ((eventually_ge_atTop N₀).and (ht.eventually (gt_mem_nhds hη))).exists
  let H := radialDepthGood Γ D A m
  refine ⟨H,radialDepthGood_measurable Γ D A m hΓ hDm,
    radialDepthGood_subset Γ D A m,?_,(2:ℝ)^(ε*((m:ℝ)+1)),by positivity,?_⟩
  · exact (radialDepthGood_loss μ Γ D A m C ρ hD).trans
      (by simpa [mul_assoc,mul_comm,mul_left_comm] using hsmall.le)
  · intro pin r hr hr1
    have hcover : ∀ M ≥ m, ∃ N ≥ M, N ∈ A ∧ (N:ℝ) ≤ 1*(M:ℝ) := by
      intro M hM
      exact ⟨M,le_rfl,hm.trans hM,by simp⟩
    obtain ⟨N,hN,hNA,hNr,hpow⟩ := radial_covered_radius_slack A m
      (K:=1) (e:=ε) (ε:=ε) (τ:=τ) hε.le hε.le (by simp) hcover hr hr1
    have hsub : H ⊆ G N := by
      intro z hz
      have hz' := radialDepthGood_avoids Γ D A hN hNA hz
      by_contra hnot
      exact hz'.2 ⟨hz'.1,hnot⟩
    exact (((hrel pin r) hsub).trans ((hGlc N hNA).2 pin r hNr hr1)).trans
      (ENNReal.ofReal_le_ofReal hpow)

/-- One positive original relation serves simultaneously every strictly
smaller exponent. It is obtained by a countable intersection with a
summable original-measure loss, not by renormalizing either marginal. -/
theorem radialAvailable_fixed_all_exponents
    (μ : Measure X) (F : Set X → P → ℝ → ℝ≥0∞) (Γ : Set X)
    (hΓ : MeasurableSet Γ)
    (hrel : ∀ pin r, Monotone (fun G : Set X => F G pin r))
    {τ : ℝ} (h : radialAvailable μ F Γ τ)
    {η : ℝ≥0∞} (hη : 0 < η) (hηmass : η+η < μ Γ) :
    ∃ H : Set X, MeasurableSet H ∧ H ⊆ Γ ∧ 0 < μ H ∧
      ∀ ε > (0:ℝ), ∃ c : ℝ, 0 < c ∧ ∀ pin r, 0 < r → r ≤ 1 →
        F H pin r ≤ ENNReal.ofReal (c*r^(τ-ε)) := by
  classical
  let e := fun j : ℕ => 1/((j:ℝ)+1)
  let budget := fun j : ℕ => η*(1/2:ℝ≥0∞)^j
  have hbud (j : ℕ) : 0 < budget j := by
    unfold budget
    exact ENNReal.mul_pos hη.ne' (pow_ne_zero _ (by norm_num : (1/2:ℝ≥0∞) ≠ 0))
  have he (j : ℕ) : 0 < e j := by unfold e; positivity
  choose V hVm hVs hVl c hc hcap using
    fun j => radialAvailable_fixed_loss μ F Γ hΓ hrel (he j) h (hbud j)
  let H := Γ ∩ ⋂ j : ℕ, V j
  have hHm : MeasurableSet H := hΓ.inter (MeasurableSet.iInter hVm)
  have hHs : H ⊆ Γ := inter_subset_left
  have hHsub (j : ℕ) : H ⊆ V j := fun z hz => mem_iInter.mp hz.2 j
  have hHloss : Γ \ H ⊆ ⋃ j : ℕ, Γ \ V j := by
    intro z hz
    apply Classical.byContradiction
    intro hz'
    apply hz.2
    refine ⟨hz.1, mem_iInter.mpr ?_⟩
    intro j
    apply Classical.byContradiction
    intro hnot
    exact hz' (mem_iUnion.mpr ⟨j,hz.1,hnot⟩)
  have hsum : μ (Γ \ H) ≤ η+η := by
    calc
      _ ≤ μ (⋃ j : ℕ, Γ \ V j) := measure_mono hHloss
      _ ≤ ∑' j : ℕ, μ (Γ \ V j) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, budget j := ENNReal.tsum_le_tsum hVl
      _ = η+η := by
        simp only [budget,ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        rw [show (1-(1/2:ℝ≥0∞))⁻¹ = 2 by norm_num]
        rw [← mul_two]
  have hHpos : 0 < μ H := by
    apply Classical.byContradiction
    intro hp
    have hz : μ H = 0 := le_antisymm (not_lt.mp hp) bot_le
    have hs : Γ ⊆ (Γ \ H) ∪ H := by
      intro x hx
      by_cases hd : x ∈ H
      · exact Or.inr hd
      · exact Or.inl ⟨hx,hd⟩
    have hh := (measure_mono (μ:=μ) hs).trans (measure_union_le _ _)
    rw [hz,add_zero] at hh
    exact (not_lt_of_ge (hh.trans hsum)) hηmass
  refine ⟨H,hHm,hHs,hHpos,?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  have hj' : e j ≤ ε := by
    unfold e
    rw [div_le_iff₀ (show 0 < (j:ℝ)+1 by positivity)]
    have h := (div_lt_iff₀ hε).mp hj
    nlinarith
  refine ⟨c j,hc j,?_⟩
  intro pin r hr hr1
  exact (((hrel pin r) (hHsub j)).trans (hcap j pin r hr hr1)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)) (hc j).le))

end
end Falconer
