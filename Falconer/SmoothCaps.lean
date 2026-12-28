import Falconer.CapPacking
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A smooth normalized cap partition in the ambient Euclidean parameter
space. Quantitative derivatives of the normalized bumps are separate. -/

open Metric Set MeasureTheory
open scoped ContDiff

namespace Falconer
set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def halfCapBump (c : V) {δ : ℝ} (hδ : 0 < δ) : ContDiffBump c :=
  ⟨δ/2,δ,half_pos hδ,by linarith⟩

/-- Ambient derivatives of the unnormalized half-cap bump scale as
`δ⁻ⁿ`, with a constant independent of the center and radius. -/
theorem halfCapBump_derivative_bound (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ c : V, ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ x,
      ‖iteratedFDeriv ℝ n (halfCapBump c hδ : V → ℝ) x‖ ≤ C * (δ⁻¹) ^ n := by
  let b : ContDiffBump (0 : V) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let F (x : V) := iteratedFDeriv ℝ n (b : V → ℝ) x
  have hc : Continuous fun x => ‖F x‖ := (b.contDiff.continuous_iteratedFDeriv le_rfl).norm
  have hk : IsCompact (tsupport F) := b.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n
  obtain ⟨M,hM⟩ := hk.bddAbove_image hc.continuousOn
  let A := max M 0
  have hA : 0 ≤ A := le_max_right _ _
  have hbound (x : V) : ‖F x‖ ≤ A := by
    by_cases hx : x ∈ tsupport F
    · exact (hM (mem_image_of_mem (fun x => ‖F x‖) hx)).trans (le_max_left _ _)
    · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]
      exact hA
  refine ⟨A * 2^n, by positivity, fun c δ hδ x => ?_⟩
  let r := δ/2
  let L := (r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ V
  let G (x : V) := b ((-(r⁻¹ • c)) + x)
  have hG : ContDiff ℝ n G := b.contDiff.comp (contDiff_const.add contDiff_id)
  have hr : 0 < r := half_pos hδ
  have heq : (halfCapBump c hδ : V → ℝ) = G ∘ L := by
    funext x
    have hr' : δ / (δ/2) = 2 := by field_simp
    have hs : -(r⁻¹ • c) + r⁻¹ • x = r⁻¹ • (x-c) := by
      rw [smul_sub, sub_eq_add_neg, add_comm]
    change (someContDiffBumpBase V).toFun (δ / (δ/2)) (r⁻¹ • (x-c)) =
      (someContDiffBumpBase V).toFun (2/1) (1⁻¹ • ((-(r⁻¹ • c) + r⁻¹ • x) - 0))
    rw [hr', div_one, inv_one, one_smul, sub_zero, hs]
  rw [heq, L.iteratedFDeriv_comp_right hG x le_rfl]
  have hNormL : ‖L‖ ≤ r⁻¹ := by
    have h₀ : ‖L‖ ≤ ‖r⁻¹‖ * ‖ContinuousLinearMap.id ℝ V‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at h₀
    have hId : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp)
    exact h₀.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hId (inv_nonneg.mpr hr.le))
  have hGb : ‖iteratedFDeriv ℝ n G (L x)‖ ≤ A := by
    change ‖iteratedFDeriv ℝ n (fun z => b (-(r⁻¹ • c) + z)) (L x)‖ ≤ A
    rw [iteratedFDeriv_comp_add_left]
    exact hbound _
  calc
    _ ≤ ‖iteratedFDeriv ℝ n G (L x)‖ * ‖L‖ ^ n := by
      simpa using (iteratedFDeriv ℝ n G (L x)).norm_compContinuousLinearMap_le (fun _ => L)
    _ ≤ A * (r⁻¹)^n := by gcongr
    _ = _ := by
      change A * ((δ/2)⁻¹)^n = _
      rw [inv_div, div_eq_mul_inv, mul_pow, mul_assoc]

/-- The fixed sphere admits a smooth partition on an open neighborhood,
with finite cap support and dimension-only overlap on the sphere. -/
theorem exists_smooth_angular_cap_partition (μ : Measure V) [μ.IsAddHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset (sphere (0 : V) 1)) (U : Set V)
      (a : sphere (0 : V) 1 → V → ℝ),
      IsOpen U ∧ sphere (0 : V) 1 ⊆ U ∧
      (S.card : ℝ) ≤ (4/δ+1) ^ Module.finrank ℝ V ∧
      (∀ c ∈ S, ContDiffOn ℝ ∞ (a c) U) ∧
      (∀ x ∈ U, (∑ c ∈ S, a c x) = 1 ∧ ∀ c ∈ S, 0 ≤ a c x) ∧
      (∀ c ∈ S, ∀ x : V, δ ≤ dist x (c : V) → a c x = 0) ∧
      ∀ x : sphere (0 : V) 1, ((S.filter (fun c => a c x ≠ 0)).card : ℝ) ≤
        (5 : ℝ) ^ Module.finrank ℝ V := by
  classical
  let Z := sphere (0 : V) 1
  obtain ⟨S,_,hcover,hcard,hoverlap⟩ := exists_angular_half_cap_net μ hδ
  let b (c : Z) : ContDiffBump (c : V) := halfCapBump (c : V) hδ
  let D (x : V) := ∑ c ∈ S, b c x
  let U := {x | 0 < D x}
  let a (c : Z) (x : V) := b c x / D x
  have hd : ContDiff ℝ ∞ D :=
    ContDiff.sum (fun c _ => (b c).contDiff)
  have hU : IsOpen U := isOpen_lt continuous_const hd.continuous
  have hZU : Z ⊆ U := by
    intro x hx
    obtain ⟨c,hc,hcap⟩ := hcover ⟨x,hx⟩
    have hc1 : b c x = 1 := (b c).one_of_mem_closedBall (mem_closedBall.mpr hcap)
    have hsum := Finset.single_le_sum (f := fun c : Z => b c x)
      (fun c _ => (b c).nonneg) hc
    change b c x ≤ D x at hsum
    rw [hc1] at hsum
    exact zero_lt_one.trans_le hsum
  have hzero (c : Z) (x : V) (h : δ ≤ dist x (c : V)) : a c x = 0 := by
    simp [a, (b c).zero_of_le_dist h]
  refine ⟨S,U,a,hU,hZU,hcard,?_,?_,fun c _ => hzero c,?_⟩
  · intro c _
    exact (b c).contDiff.contDiffOn.div hd.contDiffOn (fun x hx => (show 0 < D x from hx).ne')
  · intro x hx
    have hpos : 0 < D x := hx
    refine ⟨?_, fun c _ => div_nonneg (b c).nonneg hpos.le⟩
    change (∑ c ∈ S, b c x / D x) = 1
    rw [← Finset.sum_div, div_self hpos.ne']
  · intro x
    have hsub : (S.filter fun c => a c x ≠ 0) ⊆ S.filter (fun c => dist x c ≤ δ) := by
      intro c hc
      obtain ⟨hcS,hne⟩ := Finset.mem_filter.mp hc
      apply Finset.mem_filter.mpr
      refine ⟨hcS,?_⟩
      exact le_of_not_gt (fun hh => hne (hzero c x hh.le))
    exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hoverlap x)

end Falconer
