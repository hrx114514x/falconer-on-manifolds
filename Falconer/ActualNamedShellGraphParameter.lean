import Falconer.ActualNamedShellH
import Falconer.ActualGraphShellEnergyBridge
open Set MeasureTheory Filter Metric
open scoped ENNReal
namespace Falconer
noncomputable section

/-- Exact full radial line to the fixed actual B window. -/
theorem shellGraph_radial_rescale {R : ℝ} (hR : 0<R)
    (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r, f r ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))) =
      ENNReal.ofReal R*(∫⁻ t in Ioc (1/4:ℝ) 4, ENNReal.ofReal (graphShellBump t)*f (R*t)) := by
  let w (t : ℝ) := ENNReal.ofReal (graphShellBump t)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp graphShellBump.continuous.measurable
  let F (t : ℝ) := w t * f (R*t)
  have hF : Measurable F := hw.mul (hf.comp (measurable_const.mul measurable_id))
  have hwR : Measurable (fun r : ℝ => w (r/R)) := hw.comp (measurable_id.div_const _)
  change (∫⁻ r, f r ∂(volume.withDensity (fun r => w (r/R)))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hwR hf]
  have he : (fun r : ℝ => w (r/R)*f r) = fun r => F (R⁻¹*r) := by
    funext r
    unfold F
    rw [show R*(R⁻¹*r)=r by rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul],div_eq_inv_mul]
  change (∫⁻ r, w (r/R)*f r) = _
  rw [he]
  have hm : Measurable (fun r : ℝ => R⁻¹*r) := measurable_const.mul measurable_id
  rw [← lintegral_map hF hm,Real.map_volume_mul_left (inv_ne_zero hR.ne'),inv_inv,abs_of_pos hR,lintegral_smul_measure,smul_eq_mul]
  apply congrArg (fun t => ENNReal.ofReal R*t)
  rw [← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro t
  by_cases ht : t∈Ioc (1/4:ℝ) 4
  · rw [indicator_of_mem ht]
  · rw [indicator_of_not_mem ht]
    have hzero : graphShellBump t=0 := by
      apply image_eq_zero_of_nmem_tsupport
      intro h
      exact ht (Ioo_subset_Ioc_self (graphShellBump_properties.2.2.2 h))
    simp [F,w,hzero]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The independent-angle normalized shell is exactly the B parameter
measure with rescaled radial variable. The factor R is canceled once,
leaving the manuscript's child scale (R/P)^d. -/
theorem shellGraph_parameter_energy {R P : ℝ} (hR : 0<R) (hP : 0<P)
    (d : ℕ) (f g : ℝ×sphere (0:E) 1→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    let τ := (volume : Measure E).toSphere
    ENNReal.ofReal ((R/P)^d/R)*
      (∫⁻ r, (∫⁻ w, f (r,w) ∂τ)*(∫⁻ w, g (r,w) ∂τ)
        ∂(volume.withDensity (fun r => ENNReal.ofReal (graphShellBump (r/R))))) =
      ENNReal.ofReal ((R/P)^d)*
        (∫⁻ p : ActualGraphAngles E×ℝ, f (R*p.2,p.1.1)*g (R*p.2,p.1.2) ∂actualGraphParameterMeasure (τ.prod τ)) := by
  dsimp only
  let τ := (volume : Measure E).toSphere
  let F (r:ℝ) := (∫⁻ w, f (r,w) ∂τ)*(∫⁻ w, g (r,w) ∂τ)
  have hf' : Measurable (Function.uncurry (fun r : ℝ => fun w : sphere (0:E) 1 => f (r,w))) := hf
  have hg' : Measurable (Function.uncurry (fun r : ℝ => fun w : sphere (0:E) 1 => g (r,w))) := hg
  have hF : Measurable F := hf'.lintegral_prod_right.mul hg'.lintegral_prod_right
  change ENNReal.ofReal ((R/P)^d/R)*(∫⁻ r, F r ∂_) = _
  rw [shellGraph_radial_rescale hR F hF,← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0≤(R/P)^d/R)]
  have he : (R/P)^d/R*R=(R/P)^d := div_mul_cancel₀ _ hR.ne'
  rw [he]
  apply congrArg (fun t => ENNReal.ofReal ((R/P)^d)*t)
  let G (p : ActualGraphAngles E×ℝ) := f (R*p.2,p.1.1)*g (R*p.2,p.1.2)
  have hG : Measurable G :=
    (hf.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst.fst)).mul
      (hg.comp ((measurable_const.mul measurable_snd).prodMk measurable_fst.snd))
  have hw : Measurable (fun p : ActualGraphAngles E×ℝ => ENNReal.ofReal (graphShellBump p.2)) :=
    ENNReal.measurable_ofReal.comp (graphShellBump.continuous.measurable.comp measurable_snd)
  rw [actualGraphParameterMeasure,lintegral_withDensity_eq_lintegral_mul _ hw hG]
  change _ = ∫⁻ z : ActualGraphAngles E×ℝ, ENNReal.ofReal (graphShellBump z.2)*G z ∂(τ.prod τ).prod (volume.restrict (Ioc (1/4:ℝ) 4))
  rw [lintegral_prod_symm _ (hw.mul hG).aemeasurable]
  apply lintegral_congr
  intro t
  change ENNReal.ofReal (graphShellBump t)*F (R*t) = ∫⁻ x : ActualGraphAngles E, ENNReal.ofReal (graphShellBump t)*G (x,t) ∂τ.prod τ
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  unfold F
  have hf'' : Measurable (fun w : sphere (0:E) 1 => f (R*t,w)) := hf.comp (measurable_const.prodMk measurable_id)
  have hg'' : Measurable (fun w : sphere (0:E) 1 => g (R*t,w)) := hg.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod_mul hf''.aemeasurable hg''.aemeasurable).symm

/-- Exact named angular state as a tensor energy in the actual B
measure; this is the measure used by the cap partition and all
retained/discarded terms, not a comparison to a different window. -/
theorem shellNamedH_eq_graph_parameter
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (X Y : Set E) (M₁ M₂ : ℝ)
    (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
    (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (d : ℕ) {R P : ℝ} (hR : 0<R) (hP : 0<P) :
    let τ := (volume : Measure E).toSphere
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      ENNReal.ofReal ((R/P)^d)*
      (∫⁻ p : ActualGraphAngles E×ℝ,
        ‖nearShellTransform μ X M₁
          (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₁ (z.1.2,z.2))
          (fun z : (ℝ×sphere (0:E) 1)×E => b₁ (z.2,z.1.2)) (R*p.2,p.1.1)‖ₑ^2*
        ‖nearShellTransform ν Y M₂
          (fun z : (ℝ×sphere (0:E) 1)×E => z.1.1*Φ₂ (z.1.2,z.2))
          (fun z : (ℝ×sphere (0:E) 1)×E => b₂ (z.2,z.1.2)) (R*p.2,p.1.2)‖ₑ^2
        ∂actualGraphParameterMeasure (τ.prod τ)) := by
  let U (z : (ℝ×sphere (0:E) 1)×E) := z.1.1*Φ₁ (z.1.2,z.2)
  let V (z : (ℝ×sphere (0:E) 1)×E) := z.1.1*Φ₂ (z.1.2,z.2)
  let m (z : (ℝ×sphere (0:E) 1)×E) := b₁ (z.2,z.1.2)
  let n (z : (ℝ×sphere (0:E) 1)×E) := b₂ (z.2,z.1.2)
  have hU : Measurable U := measurable_fst.fst.mul
    (hΦ₁.comp ((measurable_subtype_coe.comp measurable_fst.snd).prodMk measurable_snd))
  have hV : Measurable V := measurable_fst.fst.mul
    (hΦ₂.comp ((measurable_subtype_coe.comp measurable_fst.snd).prodMk measurable_snd))
  have hm : Measurable m := hb₁.comp (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst.snd))
  have hn : Measurable n := hb₂.comp (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst.snd))
  exact shellGraph_parameter_energy hR hP d
    (fun z => ‖nearShellTransform μ X M₁ U m z‖ₑ^2)
    (fun z => ‖nearShellTransform ν Y M₂ V n z‖ₑ^2)
    ((nearShellTransform_measurable μ X M₁ U m hU hm).enorm.pow_const _)
    ((nearShellTransform_measurable ν Y M₂ V n hV hn).enorm.pow_const _)

end
end Falconer
