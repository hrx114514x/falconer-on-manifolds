import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

open Set Metric
open scoped ContDiff
namespace Falconer

/-- A compact fiber needs only a closed collar on which the family is continuous. -/
theorem compact_uniform_parameter_zero_on_collar
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : ℝ × X → Y} {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn F (Icc (-r) r ×ˢ K))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ x ∈ K, dist (F (e, x)) (F (0, x)) < η := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF) η hη
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro e he x hx
  have he' : |e| ≤ r := he.le.trans (min_le_right _ _)
  apply h (e,x) ⟨abs_le.mp he',hx⟩ (0,x) ⟨⟨neg_nonpos.mpr hr.le,hr.le⟩,hx⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
  exact he.trans_le (min_le_left _ _)

/-- On an open collar, restrict each joint derivative to its fiber inputs. -/
theorem compact_uniform_iteratedFDeriv_parameter_zero_open
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ × X → Y} {U : Set (ℝ × X)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (k : ℕ) {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hcollar : Icc (-r) r ×ˢ K ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ x ∈ K,
      dist (iteratedFDeriv ℝ k (fun y => F (e,y)) x)
        (iteratedFDeriv ℝ k (fun y => F (0,y)) x) < η := by
  let J := ContinuousLinearMap.inr ℝ ℝ X
  let D : (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × X) Y) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => X) Y :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => J)
  have hk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)
  have hd : ContinuousOn (fun p => D (iteratedFDeriv ℝ k F p)) U := by
    apply D.continuous.comp_continuousOn
    refine (hF.continuousOn_iteratedFDerivWithin hk hU.uniqueDiffOn).congr ?_
    intro p hp
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hF.of_le hk).contDiffAt (hU.mem_nhds hp)) hp).symm
  refine compact_uniform_parameter_zero_on_collar
    (F := fun p : ℝ × X => iteratedFDeriv ℝ k (fun y => F (p.1,y)) p.2) hK hr ?_ hη
  refine (hd.mono hcollar).congr ?_
  rintro ⟨e,x⟩ hp
  have hpU := hcollar hp
  let A : ℝ × X → ℝ × X := fun z => (e,0) + z
  let S := A ⁻¹' U
  have hA : ContDiff ℝ k A := contDiff_const.add contDiff_id
  have hS : IsOpen S := hU.preimage hA.continuous
  have hJ : J x ∈ S := by simpa [S,A,J] using hpU
  have hG : ContDiffOn ℝ k (F ∘ A) S :=
    (hF.of_le hk).comp hA.contDiffOn (fun _ h => h)
  have hSJ := hS.preimage J.continuous
  have h1 := J.iteratedFDerivWithin_comp_right hG hS.uniqueDiffOn hSJ.uniqueDiffOn hJ le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hSJ.uniqueDiffOn
      ((hG.comp J.contDiff.contDiffOn (fun _ h => h)).contDiffAt (hSJ.mem_nhds hJ)) hJ,
    iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
      (hG.contDiffAt (hS.mem_nhds hJ)) hJ] at h1
  have h2 : (F ∘ A) ∘ J = fun y => F (e,y) := by
    funext y; simp [Function.comp_def,A,J]
  rw [h2] at h1
  change iteratedFDeriv ℝ k (fun y => F (e,y)) x = D (iteratedFDeriv ℝ k F (e,x))
  rw [h1]
  dsimp only [Function.comp_def,A,D,ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  rw [iteratedFDeriv_comp_add_left]
  simp [J]

/-- The first-order statement in the operator norm required for the
near-identity inverse chart construction. -/
theorem compact_uniform_fderiv_parameter_zero_open
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ × X → Y} {U : Set (ℝ × X)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    {K : Set X} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hcollar : Icc (-r) r ×ˢ K ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ x ∈ K,
      ‖fderiv ℝ (fun y => F (e,y)) x - fderiv ℝ (fun y => F (0,y)) x‖ < η := by
  obtain ⟨δ,hδ,h⟩ := compact_uniform_iteratedFDeriv_parameter_zero_open hU hF 1 hK hr hcollar hη
  refine ⟨δ,hδ,fun e he x hx => ?_⟩
  have hdist := dist_iteratedFDerivWithin_one (𝕜 := ℝ) (s := (univ : Set X)) (t := univ)
    (x := x) (y := x) (fun y => F (e,y)) (fun y => F (0,y))
    (uniqueDiffOn_univ _ (mem_univ _)) (uniqueDiffOn_univ _ (mem_univ _))
  rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    fderivWithin_univ, fderivWithin_univ] at hdist
  rw [← dist_eq_norm, ← hdist]
  exact h e he x hx

end Falconer
