import Falconer.FlowPathEquation
import Falconer.FlowSignedRescale

/-! A coherent family of rescaled integral paths gives a genuine
signed-time solution by fixed-endpoint evaluation. -/
open Set Filter
open scoped Topology
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def flowUnitTime : FlowInterval := ⟨1,by norm_num⟩

noncomputable def flowEvalEndpoint (P : ℝ → C(FlowInterval,E)) (t : ℝ) : E :=
  P t flowUnitTime

omit [CompleteSpace E] in
theorem flowScale_constPath (x : E) (σ : ℝ) (hσ : |σ| ≤ 1) :
    flowScaleCLM σ hσ (flowConstPath x) = flowConstPath x := by
  ext s
  rw [flowScaleCLM_apply]
  rfl

theorem flowScale_fixedPoint
    {γ B : C(FlowInterval,E)} {x : E} {u σ : ℝ} (hσ : |σ| ≤ 1)
    (h : γ = flowConstPath x + u • flowPrimitiveCLM B) :
    flowScaleCLM σ hσ γ =
      flowConstPath x + (σ*u) • flowPrimitiveCLM (flowScaleCLM σ hσ B) := by
  rw [h,map_add,map_smul,flowScale_constPath,flowScale_primitive,smul_smul,mul_comm u σ]

/-- Uniqueness in one fixed path neighborhood gives the flow scaling law. -/
theorem flowEvalEndpoint_coherence
    (f : E → E) (x : E) (P B : ℝ → C(FlowInterval,E))
    {r : ℝ} {center : E} {R : ℝ}
    (hB : ∀ u, |u| < r → ∀ s, B u s = f (P u s))
    (hfix : ∀ u, |u| < r → P u = flowConstPath x + u • flowPrimitiveCLM (B u))
    (hball : ∀ u, |u| < r → ‖P u - flowConstPath center‖ < R)
    (hunique : ∀ u, |u| < r → ∀ γ B' : C(FlowInterval,E),
      ‖γ - flowConstPath center‖ < R →
      (∀ s, B' s = f (γ s)) →
      γ = flowConstPath x + u • flowPrimitiveCLM B' → γ = P u)
    (u : ℝ) (hu : |u| < r) (σ : ℝ) (hσ : |σ| ≤ 1) :
    flowScaleCLM σ hσ (P u) = P (σ*u) := by
  have hs : |σ*u| < r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg u) hσ).trans_lt hu
  apply hunique (σ*u) hs _ (flowScaleCLM σ hσ (B u))
  · let S : C(FlowInterval,E) →L[ℝ] C(FlowInterval,E) := flowScaleCLM σ hσ
    have h := S.le_opNorm (P u - flowConstPath center)
    have hN : ‖S‖ ≤ 1 := norm_flowScaleCLM_le σ hσ
    have he : S (flowConstPath center) = flowConstPath center := flowScale_constPath center σ hσ
    rw [map_sub,he] at h
    have hN' := mul_le_mul_of_nonneg_right hN (norm_nonneg (P u - flowConstPath center))
    rw [one_mul] at hN'
    exact (h.trans hN').trans_lt (hball u hu)
  · intro s
    rw [flowScaleCLM_apply,flowScaleCLM_apply,hB u hu]
  · exact flowScale_fixedPoint hσ (hfix u hu)

theorem hasDerivAt_flowEvalEndpoint
    (f : E → E) (x : E) (P B : ℝ → C(FlowInterval,E))
    {r t : ℝ} (ht : |t| < r)
    (hB : ∀ u, |u| < r → ∀ s, B u s = f (P u s))
    (hfix : ∀ u, |u| < r → ∀ s, P u s = x + u • (flowPrimitiveCLM (B u)) s)
    (hscale : ∀ u, |u| < r → ∀ σ (hσ : |σ| ≤ 1),
      flowScaleCLM σ hσ (P u) = P (σ*u)) :
    HasDerivAt (flowEvalEndpoint P) (f (flowEvalEndpoint P t)) t := by
  obtain ⟨u,htu,hur⟩ := exists_between ht
  have hu : 0 < u := (abs_nonneg t).trans_lt htu
  have huR : |u| < r := by rwa [abs_of_pos hu]
  obtain ⟨c,_,hc,hd⟩ := flow_equation_of_primitive_fixedPoint f (P u) (B u) x u
    (hB u huR) (hfix u huR)
  have H (s : ℝ) (hs : |s| < u) : flowEvalEndpoint P s = c (s/u) := by
    have hσ : |s/u| ≤ 1 := by
      rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, one_mul]
      exact hs.le
    have hco := congrArg (fun p : C(FlowInterval,E) ↦ p flowUnitTime) (hscale u huR (s/u) hσ)
    have hprod : (s/u)*u = s := div_mul_cancel₀ s hu.ne'
    rw [hprod] at hco
    have hct := hc (flowScaleTime (s/u) hσ flowUnitTime)
    have hsval : ((flowScaleTime (s/u) hσ flowUnitTime : FlowInterval) : ℝ) = s/u := by
      simp [flowScaleTime,flowUnitTime]
    rw [hsval] at hct
    change (flowScaleCLM (s/u) hσ (P u)) flowUnitTime = flowEvalEndpoint P s at hco
    rw [flowScaleCLM_apply] at hco
    exact hco.symm.trans hct.symm
  have hab : |t/u| ≤ 1 := by
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, one_mul]
    exact htu.le
  have hm : t/u ∈ FlowInterval := by exact abs_le.mp hab
  have hder := hd ⟨t/u,hm⟩
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / u) u⁻¹ t := by
    simpa using (hasDerivAt_id t).div_const u
  have hd' := hder.scomp t hdiv
  have hcoef : (u⁻¹ : ℝ) • (u • f (c (t/u))) = f (c (t/u)) := by simp [smul_smul,hu.ne']
  rw [hcoef, ← H t htu] at hd'
  apply hd'.congr_of_eventuallyEq
  have htube : ∀ᶠ s in 𝓝 t, |s| < u :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds htu
  exact htube.mono H

end Falconer
