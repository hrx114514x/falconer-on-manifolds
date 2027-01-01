import Falconer.ActualChargedOriginalLp
import Falconer.SmoothPatchActualBesov
open Set MeasureTheory Filter
open scoped ENNReal NNReal symmDiff
namespace Falconer
noncomputable section
set_option maxHeartbeats 2000000

/-- A finite original distance law has a nonnegative integrable density
with a positive Besov B^θ_{1,∞} translation modulus and pointwise
Fourier power decay. No norm bound is imposed separately as a premise. -/
def ActualBesovPowerLaw (μ : Measure ℝ) : Prop :=
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∃ f : ℝ → ℝ, Measurable f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
        μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧
          (∀ h : ℝ, (∫ x, |f (x+h)-f x|) ≤ D*|h|^θ) ∧
          (∀ r : ℝ, ‖spatialMeasureFourier μ r‖ ≤ C*(1+|r|)^(-θ))

/-- Fixed original target pair law with changing prepared rectangle
filters and actual fractional masks. Once the true masked annular
estimate holds, the original weighted distance law has an actual positive Besov translation modulus
and Fourier power decay. The full TV comparison is derived from the
original preparation errors. -/
theorem charged_masked_original_fixed_law_besov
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
    ActualBesovPowerLaw (((m.restrict Γ).map D).withDensity (fun x=>ENNReal.ofReal (w x))) := by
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
  rw [←htargetLaw]
  exact patchBand_fixed_law_besov targetLaw τ c d (wmax*A) B e γ
    (by positivity) hB he hγ htargetLawSupport hTV hShell
end
end Falconer
