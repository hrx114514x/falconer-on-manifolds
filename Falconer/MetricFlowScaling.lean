import Mathlib.Analysis.Calculus.Deriv.Prod
import Falconer.CoordinateSprayFlow
import Falconer.FlowUniqueness

/-! Time scaling of a fixed metric spray flow, including the stationary case. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

def scaleSprayVelocity (σ : ℝ) (p : E × E) : E × E := (p.1, σ • p.2)

omit [FiniteDimensional ℝ E] in
theorem hasDerivAt_metricSpray_rescale
    (G : E → E →L[ℝ] E) {c : ℝ → E × E}
    {t σ : ℝ} (h : HasDerivAt c (metricSprayField G (c (σ*t))) (σ*t)) :
    HasDerivAt (fun s : ℝ ↦ scaleSprayVelocity σ (c (σ*s)))
      (metricSprayField G (scaleSprayVelocity σ (c (σ*t)))) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ σ*s) σ t := by
    simpa using (hasDerivAt_id t).const_mul σ
  have hd := h.scomp t harg
  have ha : HasDerivAt (fun s : ℝ ↦ (c (σ*s)).1) (σ • (c (σ*t)).2) t := by
    simpa [Function.comp_def,metricSprayField] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  have hb : HasDerivAt (fun s : ℝ ↦ (c (σ*s)).2)
      (σ • (-metricSprayCoefficient G (c (σ*t)).1 (c (σ*t)).2 (c (σ*t)).2)) t := by
    simpa [Function.comp_def,metricSprayField] using
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hd
  have hk := HasDerivAt.prodMk ha (HasDerivAt.const_smul σ hb)
  simpa only [Function.comp_def, metricSprayField, scaleSprayVelocity, map_smul,
    ContinuousLinearMap.smul_apply, smul_neg] using hk

theorem metricSprayFlow_scale
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    {F : ℝ × (E × E) → E × E} {r : ℝ} (hr : 0 < r) {x₀ : E}
    (hF : ∀ p ∈ ball (x₀,(0:E)) r, F (0,p) = p ∧
      ∀ t ∈ Ioo (-r) r, (F (t,p)).1 ∈ U ∧
        HasDerivAt (fun s : ℝ ↦ (F (s,p)).1) (F (t,p)).2 t ∧
        HasDerivAt (fun s : ℝ ↦ (F (s,p)).2)
          (-metricSprayCoefficient G (F (t,p)).1 (F (t,p)).2 (F (t,p)).2) t)
    {p : E × E} (h₁ : p ∈ ball (x₀,(0:E)) r)
    {σ : ℝ} (hσ : |σ| ≤ 1) :
    EqOn (fun t : ℝ ↦ scaleSprayVelocity σ (F (σ*t,p)))
      (fun t : ℝ ↦ F (t,scaleSprayVelocity σ p)) (Ioo (-r) r) := by
  have hp' : scaleSprayVelocity σ p ∈ ball (x₀,(0:E)) r := by
    have hmem := mem_ball.mp h₁
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right] at hmem
    apply mem_ball.mpr
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right]
    refine ⟨hmem.1,?_⟩
    change ‖σ • p.2‖ < r
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ).trans_lt hmem.2
  have hmul (t : ℝ) (ht : t ∈ Ioo (-r) r) : σ*t ∈ Ioo (-r) r := by
    apply abs_lt.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans_lt (abs_lt.mpr ht)
  have hder (q : E × E) (hq : q ∈ ball (x₀,(0:E)) r) (t : ℝ) (ht : t ∈ Ioo (-r) r) :
      HasDerivAt (fun s : ℝ ↦ F (s,q)) (metricSprayField G (F (t,q))) t := by
    simpa only [metricSprayField,Prod.eta] using
      (((hF q hq).2 t ht).2.1.prodMk ((hF q hq).2 t ht).2.2)
  apply eqOn_of_coordinate_ODE_solutions (hU.prod isOpen_univ)
    ((contDiffOn_metricSprayField hU hG hp).of_le (by simp)) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (t₀ := 0) ⟨neg_lt_zero.mpr hr,hr⟩
  · intro t ht
    exact ⟨⟨((hF p h₁).2 _ (hmul t ht)).1,mem_univ _⟩,
      hasDerivAt_metricSpray_rescale G (hder p h₁ _ (hmul t ht))⟩
  · intro t ht
    exact ⟨⟨((hF _ hp').2 t ht).1,mem_univ _⟩,hder _ hp' t ht⟩
  · simp [(hF p h₁).1,(hF _ hp').1]

end Falconer
