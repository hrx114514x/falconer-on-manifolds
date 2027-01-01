import Falconer.PlateActualFreeCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A genuine bounded source mesh, recentered only at incident points.
The local frozen-box lemma is applied on the source ball about that
incident point; no measurable selection of centers is necessary. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem plateActualSourceCover_mass (μ : Measure E) (S : Set E)
    {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h)
    (hS : S ⊆ closedBall 0 R) (B : ℝ≥0∞)
    (hlocal : ∀ y ∈ S, μ (S ∩ closedBall y h) ≤ B) :
    μ S ≤ ENNReal.ofReal ((4*R/h+1)^Module.finrank ℝ E) * B := by
  classical
  let η : Measure E := (stdOrthonormalBasis ℝ E).toBasis.addHaar
  letI : η.IsAddHaarMeasure := inferInstance
  obtain ⟨F,hcard,hcov⟩ := ren_bounded_test_net η (closedBall (0:E) R) R
    (h/2) hR (by positivity) subset_rfl
  let P := fun a : closedBall (0:E) R => S ∩ closedBall (a:E) (h/2)
  have hcover : S ⊆ ⋃ a ∈ F,P a := by
    intro y hy
    obtain ⟨a,ha,hy'⟩ := hcov ⟨y,hS hy⟩
    exact mem_iUnion₂.mpr ⟨a,ha,hy,mem_closedBall.mpr hy'⟩
  have hpiece : ∀ a ∈ F, μ (P a) ≤ B := by
    intro a ha
    by_cases hp : (P a).Nonempty
    · obtain ⟨y,hy⟩ := hp
      apply (measure_mono (show P a ⊆ S ∩ closedBall y h from ?_)).trans (hlocal y hy.1)
      intro z hz
      refine ⟨hz.1,mem_closedBall.mpr ?_⟩
      have h1 := mem_closedBall.mp hz.2
      have h2 := mem_closedBall.mp hy.2
      rw [dist_comm y (a:E)] at h2
      linarith [dist_triangle z (a:E) y]
    · rw [Set.not_nonempty_iff_eq_empty.mp hp,measure_empty]
      exact zero_le _
  have hc : (F.card:ℝ) ≤ (4*R/h+1)^Module.finrank ℝ E := by
    convert hcard using 1
    congr 1 <;> field_simp <;> ring
  calc
    μ S ≤ μ (⋃ a ∈ F,P a) := measure_mono hcover
    _ ≤ ∑ a ∈ F, μ (P a) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ F, B := Finset.sum_le_sum hpiece
    _ = (F.card:ℝ≥0∞)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_right' (by simpa using ENNReal.ofReal_le_ofReal hc) _

/-- The actual bounded source net and canonical free-coordinate net
combine without assuming a finite source/target family. -/
theorem plateActualSourceCover_free_mass (μ : Measure E) (S : Set E)
    {R h M r ρ H : ℝ} (hR : 0 ≤ R) (hh : 0 < h)
    (hM : 0 ≤ M) (hr : 0 < r) (hrho : 0 ≤ ρ) (hH : 0 ≤ H)
    (hS : S ⊆ closedBall 0 R) (k : ℕ)
    (hF : ∀ y, μ (closedBall y ρ) ≤ ENNReal.ofReal H)
    (hlocal : ∀ y ∈ S, ∃ V : Submodule ℝ E, ∃ w : E,
      ‖w‖ = 1 ∧ w ∈ V ∧ Module.finrank ℝ V = k ∧
      (∀ z ∈ S ∩ closedBall y h, ‖plateActualFreeMap V w z‖ ≤ M) ∧
      (∀ z ∈ S ∩ closedBall y h, ∀ z' ∈ S ∩ closedBall y h,
        dist (plateActualFreeMap V w z) (plateActualFreeMap V w z') ≤ r → dist z z' ≤ ρ)) :
    μ S ≤ ENNReal.ofReal ((4*R/h+1)^Module.finrank ℝ E) *
      (ENNReal.ofReal ((4*M/r+1)^(k-1))*ENNReal.ofReal H) := by
  apply plateActualSourceCover_mass μ S hR hh hS
  intro y hy
  obtain ⟨V,w,hw,hwV,hV,hbound,hdiam⟩ := hlocal y hy
  rw [← hV]
  exact plateActualFreeCover_mass V w hw hwV μ (S ∩ closedBall y h)
    hM hr hrho hH hbound hdiam hF

/-- Elementary mesh size bound with actual source or free radius. -/
theorem plateActualMesh_power (m : ℕ) {r c R α : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hR : 0 ≤ R) (hα : 0 ≤ α) :
    (4*R/(c*r^α)+1)^m ≤ (4*R/c+1)^m * r^(-(m:ℝ)*α) := by
  have hp : 0 < r^α := Real.rpow_pos_of_pos hr _
  have h1 : r^α ≤ 1 := Real.rpow_le_one hr.le hr1 hα
  have hi : 1 ≤ (r^α)⁻¹ := (one_le_inv₀ hp).mpr h1
  have hb : 4*R/(c*r^α)+1 ≤ (4*R/c+1)*(r^α)⁻¹ := by
    rw [div_mul_eq_div_div,div_eq_mul_inv (4*R/c),add_mul,one_mul]
    linarith
  calc
    _ ≤ ((4*R/c+1)*(r^α)⁻¹)^m := pow_le_pow_left₀ (by positivity) hb _
    _ = _ := by
      rw [mul_pow,← Real.rpow_neg hr.le,← Real.rpow_natCast (r^(-α)) m,← Real.rpow_mul hr.le]
      congr 2
      ring

theorem plateActualSourceCover_power (μ : Measure E) (S : Set E)
    {R c M r C L s α : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hM : 0 ≤ M) (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hα : 0 ≤ α) (k : ℕ) (hk : 1 ≤ k)
    (hs : s ≤ (Module.finrank ℝ E:ℝ))
    (hS : S ⊆ closedBall 0 R)
    (hF : ∀ y, μ (closedBall y (C*r^(1-α))) ≤ ENNReal.ofReal (L*(C*r^(1-α))^s))
    (hlocal : ∀ y ∈ S, ∃ V : Submodule ℝ E, ∃ w : E,
      ‖w‖ = 1 ∧ w ∈ V ∧ Module.finrank ℝ V = k ∧
      (∀ z ∈ S ∩ closedBall y (c*r^α), ‖plateActualFreeMap V w z‖ ≤ M) ∧
      (∀ z ∈ S ∩ closedBall y (c*r^α), ∀ z' ∈ S ∩ closedBall y (c*r^α),
        dist (plateActualFreeMap V w z) (plateActualFreeMap V w z') ≤ r →
          dist z z' ≤ C*r^(1-α))) :
    μ S ≤ ENNReal.ofReal (((4*R/c+1)^Module.finrank ℝ E*(4*M+1)^(k-1)*L*C^s)*
      r^(s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α)) := by
  have hb := plateActualSourceCover_free_mass μ S hR (show 0 < c*r^α by positivity)
    hM hr (show 0 ≤ C*r^(1-α) by positivity) (show 0 ≤ L*(C*r^(1-α))^s by positivity)
    hS k hF hlocal
  have h₁ := plateActualMesh_power (Module.finrank ℝ E) hr hr1 hc hR hα
  have h₂ := plateActualMesh_power (k-1) hr hr1 (show 0 < (1:ℝ) by norm_num) hM
    (show 0 ≤ (1:ℝ) by norm_num)
  have h₂' : (4*M/r+1)^(k-1) ≤ (4*M+1)^(k-1)*r^(-((k:ℝ)-1)) := by
    simp only [Real.rpow_one,one_mul,div_one,mul_one,Nat.cast_sub hk,Nat.cast_one] at h₂
    exact h₂
  apply hb.trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*M/r+1)^(k-1)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*R/(c*r^α)+1)^Module.finrank ℝ E)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((4*R/c+1)^Module.finrank ℝ E*r^(-(Module.finrank ℝ E:ℝ)*α)) *
      (((4*M+1)^(k-1)*r^(-((k:ℝ)-1)))*(L*(C*r^(1-α))^s)) := by gcongr
    _ = ((4*R/c+1)^Module.finrank ℝ E*(4*M+1)^(k-1)*L*C^s)*
      r^(s-(k:ℝ)+1-(s+(Module.finrank ℝ E:ℝ))*α) := by
        rw [← mul_assoc,plate_transverse_power hr hC]
    _ ≤ _ := mul_le_mul_of_nonneg_left (plate_transverse_exponent_relax hr hr1 hs hα) (by positivity)

end
end Falconer
