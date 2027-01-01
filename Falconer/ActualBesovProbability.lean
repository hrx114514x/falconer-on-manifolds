import Falconer.ActualChargedOriginalBesov
import Falconer.ActualChargedTransfer
import Falconer.SmoothPatchRankLocusLaw
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Normalize exactly the original finite positive Besov law; its support,
translation modulus and Fourier decay stay valid at the same exponent. -/
theorem ActualBesovPowerLaw.normalize
    (α : Measure ℝ) [IsFiniteMeasure α] (J : Set ℝ)
    (hpos : 0 < α univ) (hsupp : α Jᶜ=0) (hα : ActualBesovPowerLaw α) :
    let β := (α univ)⁻¹ • α
    IsProbabilityMeasure β ∧ β Jᶜ=0 ∧ ActualBesovPowerLaw β := by
  let k := (α univ)⁻¹
  let c := k.toReal
  let β := k • α
  have hk : k≠⊤ := ENNReal.inv_ne_top.mpr hpos.ne'
  have hc : 0≤c := ENNReal.toReal_nonneg
  obtain ⟨θ,hθ,hθ',f,hfm,hfi,hfn,hαf,D,C,hD,hC,hmod,hdec⟩ := hα
  let g := fun x : ℝ => c*f x
  have hgm : Measurable g := measurable_const.mul hfm
  have hgi : Integrable g := hfi.const_mul c
  have hgn (x:ℝ) : 0≤g x := mul_nonneg hc (hfn x)
  have hβg : β=volume.withDensity (fun x=>ENNReal.ofReal (g x)) := by
    dsimp only [β]
    rw [hαf,←withDensity_smul k hfm.ennreal_ofReal]
    congr 1
    funext x
    change k*ENNReal.ofReal (f x)=ENNReal.ofReal (c*f x)
    rw [←ENNReal.ofReal_toReal hk,←ENNReal.ofReal_mul hc]
  refine ⟨⟨?_⟩,?_,θ,hθ,hθ',g,hgm,hgi,hgn,hβg,c*D,c*C,by positivity,by positivity,?_,?_⟩
  · change (k • α) univ=1
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top α _)
  · change (k • α) Jᶜ=0
    rw [Measure.smul_apply,hsupp,smul_zero]
  · intro h
    calc
      _ = c*(∫ x, |f (x+h)-f x|) := by
        dsimp only [g]
        simp_rw [←mul_sub,abs_mul,abs_of_nonneg hc,integral_const_mul]
      _ ≤ c*(D*|h|^θ) := mul_le_mul_of_nonneg_left (hmod h) hc
      _ = _ := by ring
  · intro r
    have he : ‖spatialMeasureFourier β r‖=c*‖spatialMeasureFourier α r‖ := by
      unfold spatialMeasureFourier
      change ‖∫ x, spatialFourierChar x r ∂(k • α)‖=_
      rw [integral_smul_measure,norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    rw [he]
    calc
      _ ≤ c*(C*(1+|r|)^(-θ)) := mul_le_mul_of_nonneg_left (hdec r) hc
      _ = _ := by ring

/-- A strictly positive physical weight on a positive original relation
gives a positive finite weighted distance law supported in the actual
distance image whenever the original relation maps into it. -/
theorem actual_weighted_positive_relation_probability
    {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (Γ : Set X) (hΓ : MeasurableSet Γ) (hpos : 0 < m Γ)
    (D : X→ℝ) (hD : Measurable D) (J : Set ℝ) (hJ : MeasurableSet J)
    (hsub : Γ⊆D⁻¹' J)
    (w : ℝ→ℝ) (hw : Measurable w) (wmin wmax : ℝ)
    (hwmin : 0<wmin) (hlo : ∀ x,wmin≤w x) (hhi : ∀ x,w x≤wmax)
    (hBesov : ActualBesovPowerLaw (((m.restrict Γ).map D).withDensity (fun x=>ENNReal.ofReal (w x)))) :
    ∃ β : Measure ℝ,IsProbabilityMeasure β ∧ β Jᶜ=0 ∧ ActualBesovPowerLaw β := by
  let ν := (m.restrict Γ).map D
  let α := ν.withDensity (fun x=>ENNReal.ofReal (w x))
  haveI : IsFiniteMeasure α := charged_bounded_density_finite ν _ _ ENNReal.ofReal_lt_top
    (fun x=>ENNReal.ofReal_le_ofReal (hhi x))
  have hνpos : 0 < ν univ := by
    dsimp [ν]
    rw [Measure.map_apply hD MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hpos
  have hαpos : 0 < α univ := by
    dsimp [α]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have h := lintegral_mono (μ:=ν) (fun x=>ENNReal.ofReal_le_ofReal (hlo x))
    rw [lintegral_const] at h
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hwmin).ne' hνpos.ne').trans_le h
  have hνsupp : ν Jᶜ=0 := by
    dsimp [ν]
    rw [Measure.map_apply hD hJ.compl,Measure.restrict_apply (hD hJ.compl)]
    have he : (D ⁻¹' Jᶜ)∩Γ=∅ := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_compl_iff,not_mem_empty,iff_false]
      exact fun hx=>hx.1 (hsub hx.2)
    rw [he,measure_empty]
  have hαsupp : α Jᶜ=0 := withDensity_absolutelyContinuous ν _ hνsupp
  exact ⟨(α univ)⁻¹ • α,ActualBesovPowerLaw.normalize α J hαpos hαsupp hBesov⟩
end
end Falconer
