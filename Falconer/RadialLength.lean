import Falconer.RegularizedRadius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Lower bounds for paths in a radial chart, with no exception at the
center and no requirement to partition a path at its visits to the center. -/
open scoped InnerProductSpace Topology
open Set Filter MeasureTheory
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_gauss_along_competitor
    {Exp : E → E} {L : E →L[ℝ] E} {V γ : ℝ → E}
    {t : ℝ} {dV w T : E} (G₀ G : E →L[ℝ] E)
    (hExp : HasFDerivAt Exp L (V t))
    (hV : HasDerivAt V dV t) (hγ : HasDerivAt γ w t)
    (hinv : ∀ᶠ s in 𝓝 t, Exp (V s) = γ s)
    (hGauss : ∀ v, ⟪G T,L v⟫_ℝ = ⟪G₀ (V t),v⟫_ℝ) :
    ⟪G₀ (V t),dV⟫_ℝ = ⟪G T,w⟫_ℝ := by
  have h := (hExp.comp_hasDerivAt t hV).congr_of_eventuallyEq
    (hinv.mono fun s hs ↦ hs.symm)
  have he := h.deriv.symm.trans hγ.deriv
  exact (hGauss dV).symm.trans (by rw [he])

theorem metricRadius_le_length_of_gauss
    (G₀ : E →L[ℝ] E) (G : ℝ → E →L[ℝ] E)
    (hp₀ : ∀ v ≠ 0, 0 < ⟪G₀ v,v⟫_ℝ)
    (hsym₀ : ∀ v w, ⟪G₀ v,w⟫_ℝ = ⟪G₀ w,v⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) {V dV T w : ℝ → E}
    (hV₀ : V a = 0) (hV : ContinuousOn V (Icc a b))
    (hdV : ContinuousOn dV (Icc a b))
    (hVD : ∀ t ∈ Ioo a b, HasDerivAt V (dV t) t)
    (hp : ∀ t ∈ Ioo a b, ∀ v ≠ 0, 0 < ⟪G t v,v⟫_ℝ)
    (hsym : ∀ t ∈ Ioo a b, ∀ v w, ⟪G t v,w⟫_ℝ = ⟪G t w,v⟫_ℝ)
    (hgauss : ∀ t ∈ Ioo a b, ⟪G₀ (V t),dV t⟫_ℝ = ⟪G t (T t),w t⟫_ℝ)
    (hspeed : ∀ t ∈ Ioo a b, ⟪G t (T t),T t⟫_ℝ = ⟪G₀ (V t),V t⟫_ℝ)
    (hint : IntervalIntegrable (fun t ↦ √⟪G t (w t),w t⟫_ℝ) volume a b) :
    √⟪G₀ (V b),V b⟫_ℝ ≤ ∫ t in a..b, √⟪G t (w t),w t⟫_ℝ := by
  let R := √⟪G₀ (V b),V b⟫_ℝ
  let L := ∫ t in a..b, √⟪G t (w t),w t⟫_ℝ
  change R ≤ L
  suffices h : ∀ η > (0 : ℝ), R - η ≤ L by
    by_contra hRL
    have hη : 0 < (R-L)/2 := by linarith
    linarith [h _ hη]
  intro η hη
  let F := fun t ↦ regularizedMetricRadius G₀ η (V t)
  let d := fun t ↦ ⟪G₀ (V t),dV t⟫_ℝ / √(⟪G₀ (V t),V t⟫_ℝ + η^2)
  have hGV : ContinuousOn (fun t ↦ G₀ (V t)) (Icc a b) :=
    G₀.continuous.comp_continuousOn hV
  have hrad : ContinuousOn (fun t ↦ √(⟪G₀ (V t),V t⟫_ℝ + η^2)) (Icc a b) :=
    ((hGV.inner hV).add continuousOn_const).sqrt
  have hF : ContinuousOn F (Icc a b) := hrad.sub continuousOn_const
  have hd : ContinuousOn d (Icc a b) := (hGV.inner hdV).div hrad (fun t _ ↦
    (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (metric_inner_nonneg G₀ hp₀ (V t))
      (sq_pos_of_pos hη))).ne')
  have hd' : ∀ t ∈ Ioo a b, HasDerivAt F (d t) t :=
    fun t ht ↦ hasDerivAt_regularizedMetricRadius G₀ hp₀ hsym₀ hη (hVD t ht)
  have hbound : ∀ t ∈ Ioo a b, d t ≤ √⟪G t (w t),w t⟫_ℝ := by
    intro t ht
    obtain ⟨d',hd₁,habs⟩ := regularizedMetricRadius_calibration G₀ (G t) hp₀ hsym₀
      (hp t ht) (hsym t ht) hη (hVD t ht) (hgauss t ht) (hspeed t ht)
    have heq : d t = d' := (hd' t ht).deriv.symm.trans hd₁.deriv
    exact (le_abs_self _).trans (heq.symm ▸ habs)
  have hdint : IntervalIntegrable d volume a b :=
    (uIcc_of_le hab ▸ hd).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hd' hdint
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo hab hdint hint hbound
  have hzero : F a = 0 := by simp [F,hV₀,regularizedMetricRadius_zero _ hη.le]
  rw [hFTC, hzero, sub_zero] at hle
  exact (metricRadius_sub_eta_le G₀ η (V b)).trans hle

end Falconer
