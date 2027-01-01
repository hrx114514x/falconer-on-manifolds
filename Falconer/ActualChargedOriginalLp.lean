import Falconer.ActualChargedMaskApproximation
import Falconer.SmoothPatchActualLp
import Falconer.SmoothPatchWeightedBesov
import Falconer.ActualLowNamedShellLawBridge

open Set MeasureTheory Filter
open scoped ENNReal NNReal symmDiff
namespace Falconer
set_option maxHeartbeats 2000000
noncomputable section

/-- Bounded positive physical weights preserve the same Lp density
after removing the weight, because the reciprocal is uniformly
bounded on the actual distance range. -/
theorem charged_remove_positive_weight_Lp
    (μ : Measure ℝ) (w : ℝ→ℝ) (hw : Measurable w)
    (wmin : ℝ) (hmin : 0<wmin) (hwmin : ∀ x,wmin≤w x)
    (p : ℝ≥0) (f : ℝ→ℝ) (hfm : Measurable f) (hfn : ∀ x,0≤f x)
    (hfi : Integrable f) (hfp : MemLp f (p:ℝ≥0∞) volume)
    (hμ : μ.withDensity (fun x=>ENNReal.ofReal (w x)) =
      volume.withDensity (fun x=>ENNReal.ofReal (f x))) :
    ∃ g : ℝ→ℝ, Measurable g ∧ (∀ x,0≤g x) ∧ Integrable g ∧
      MemLp g (p:ℝ≥0∞) volume ∧ μ=volume.withDensity (fun x=>ENNReal.ofReal (g x)) := by
  let g := fun x => (w x)⁻¹*f x
  have hgm : Measurable g := hw.inv.mul hfm
  have hwp : ∀ x,0<w x := fun x => hmin.trans_le (hwmin x)
  have hgn (x:ℝ) : 0≤g x := mul_nonneg (inv_nonneg.mpr (hwp x).le) (hfn x)
  have hbound (x:ℝ) : ‖g x‖≤wmin⁻¹*f x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hgn x)]
    exact mul_le_mul_of_nonneg_right (inv_le_inv₀ (hwp x) hmin |>.2 (hwmin x)) (hfn x)
  have hgi : Integrable g := (hfi.const_mul wmin⁻¹).mono' hgm.aestronglyMeasurable
    (Eventually.of_forall hbound)
  have hgp : MemLp g (p:ℝ≥0∞) volume := (hfp.const_mul wmin⁻¹).mono' hgm.aestronglyMeasurable
    (Eventually.of_forall hbound)
  refine ⟨g,hgm,hgn,hgi,hgp,?_⟩
  have hrec := patchWeighted_recover μ univ (Eventually.of_forall (fun _ => mem_univ _))
    w (fun x=> (w x)⁻¹) hw hw.inv (fun x _ => (hwp x).le)
    (fun x _ => mul_inv_cancel₀ (hwp x).ne')
  rw [hμ,←withDensity_mul _ hfm.ennreal_ofReal hw.inv.ennreal_ofReal] at hrec
  rw [← hrec]
  congr 1
  funext x
  change ENNReal.ofReal (f x)*ENNReal.ofReal (w x)⁻¹=ENNReal.ofReal ((w x)⁻¹*f x)
  rw [← ENNReal.ofReal_mul (hfn x),mul_comm]

/-- Fixed original target pair law with changing prepared rectangle
filters and actual fractional masks. Once the true masked annular
estimate holds, the original unweighted distance law has a strictly
better than L¹ density. The full TV comparison is derived from the
original preparation errors, and the bounded physical weight cancels. -/
theorem charged_masked_original_fixed_law_Lp
    {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (D : X→ℝ) (hD : Measurable D) (Γ : Set X) (hΓ : MeasurableSet Γ)
    (ΓN G : ℕ→Set X) (hΓN : ∀ n, MeasurableSet (ΓN n))
    (hG : ∀ n, MeasurableSet (G n)) (hsub : ∀ n, G n⊆ΓN n)
    (w : ℝ→ℝ) (hw : Measurable w) (wmin wmax : ℝ)
    (hmin : 0<wmin) (hwmin : ∀ y,wmin≤w y) (hwmax : ∀ y,w y≤wmax)
    (b : ℕ→X→ℝ≥0∞) (hb : ∀ n, Measurable (b n))
    (hb1 : ∀ n x,b n x≤1) (hbG : ∀ n x, x∈G n→b n x=1)
    [IsFiniteMeasure (m.withDensity (Γ.indicator (fun x=>ENNReal.ofReal (w (D x)))))]
    [∀ n,IsFiniteMeasure (m.withDensity ((ΓN n).indicator (fun x=>ENNReal.ofReal (w (D x))*b n x)))]
    (c d A B e γ : ℝ) (hA : 0≤A) (hB : 0≤B) (he : 0<e) (hγ : 0<γ)
    (hSupport : ∀ᵐ x ∂m.restrict Γ, D x∈Icc c d)
    (hRate : ∀ n : ℕ, m (Γ∆ΓN (n+1))+m (ΓN (n+1)\G (n+1)) ≤
      ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hShell : ∀ n : ℕ, let R := (2:ℝ)^(n+1)
      let τ := (m.withDensity ((ΓN (n+1)).indicator
        (fun x=>ENNReal.ofReal (w (D x))*b (n+1) x))).map D
      (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier τ r‖^2))≤
        ENNReal.ofReal (B*R^(-γ))) :
    ∃ p : ℝ≥0, 1<p ∧ ∃ f : ℝ→ℝ, Measurable f ∧
      (∀ x,0≤f x) ∧ Integrable f ∧ MemLp f (p:ℝ≥0∞) volume ∧
      (m.restrict Γ).map D=volume.withDensity (fun x=>ENNReal.ofReal (f x)) := by
  let w' := fun x:X => ENNReal.ofReal (w (D x))
  let targetLaw := (m.withDensity (Γ.indicator w')).map D
  let τ := fun n => (m.withDensity ((ΓN n).indicator (fun x=>w' x*b n x))).map D
  let ν := (m.restrict Γ).map D
  have hwmax' : 0<wmax := hmin.trans_le ((hwmin 0).trans (hwmax 0))
  have hw' : Measurable w' := (hw.comp hD).ennreal_ofReal
  have hW : ∀ x,w' x≤ENNReal.ofReal wmax := fun x=>ENNReal.ofReal_le_ofReal (hwmax _)
  haveI : IsFiniteMeasure targetLaw := by dsimp [targetLaw,w']; infer_instance
  haveI : ∀ n,IsFiniteMeasure (τ n) := by intro n; dsimp [τ,w']; infer_instance
  have hBase : m.withDensity (Γ.indicator w')=(m.restrict Γ).withDensity w' :=
    withDensity_indicator hΓ w'
  have htargetLaw : targetLaw=ν.withDensity (fun x=>ENNReal.ofReal (w x)) := by
    change (m.withDensity (Γ.indicator w')).map D = ((m.restrict Γ).map D).withDensity (fun x=>ENNReal.ofReal (w x))
    rw [hBase]
    exact actualLow_map_withDensity _ D hD _ hw.ennreal_ofReal
  have htargetLawSupport : ∀ᵐ y ∂targetLaw, y∈Icc c d := by
    change ∀ᵐ y ∂(m.withDensity (Γ.indicator w')).map D, y∈Icc c d
    rw [hBase]
    apply ae_map_iff hD.aemeasurable measurableSet_Icc |>.2
    exact (withDensity_absolutelyContinuous (m.restrict Γ) w').ae_le hSupport
  have hTV : ∀ n : ℕ, (targetLaw.toSignedMeasure-(τ (n+1)).toSignedMeasure).totalVariation univ≤
      ENNReal.ofReal ((wmax*A)*((2:ℝ)^(n+1))^(-e)) := by
    intro n
    have H := charged_masked_filter_tv m D hD Γ (ΓN (n+1)) (G (n+1)) hΓ (hΓN _) (hG _) (hsub _)
      w' (b (n+1)) hw' (hb _) (ENNReal.ofReal wmax) ENNReal.ofReal_lt_top hW (hb1 _) (hbG _)
    refine H.trans ((mul_le_mul_left' (hRate n) _).trans_eq ?_)
    rw [←ENNReal.ofReal_mul hwmax'.le]
    congr 1
    ring
  obtain ⟨p,hp,f,hfm,hfn,hfi,hfp,hftargetLaw⟩ := patchBand_fixed_law_memLp targetLaw τ c d (wmax*A) B e γ
    (by positivity) hB he hγ htargetLawSupport hTV hShell
  refine ⟨p,hp,?_⟩
  exact charged_remove_positive_weight_Lp ν w hw wmin hmin hwmin p f hfm hfn hfi hfp (htargetLaw.symm.trans hftargetLaw)
end
end Falconer
