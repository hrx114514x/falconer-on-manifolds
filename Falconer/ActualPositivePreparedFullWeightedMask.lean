import Falconer.ActualPositivePreparedShell
import Falconer.SmoothPatchPreparedMaskShell
import Falconer.ActualOuterPhysicalFourier
open Set MeasureTheory Filter
open scoped ENNReal symmDiff
namespace Falconer
noncomputable section
/-- Turn the actual full-product weighted prepared mask shell into
the common positive fixed-relation prepared input, with the literal
single rectangle as Γ_N at every depth. Clipping changes nothing
on the original compact positive distance range, and the weighted
plateau deficit pays the unweighted original error via its true
strict positive lower bound. -/
theorem actual_positive_prepared_of_full_weighted_mask
    {E : Type*} [MeasurableSpace E]
    (m : Measure (E×E)) [IsFiniteMeasure m]
    (Γ rel : Set (E×E)) (hΓ : MeasurableSet Γ)
    (hfull : m Γᶜ=0) (hpos : 0 < m rel)
    (D : E×E→ℝ) (hD : Measurable D) (nθ : ℕ)
    {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hSupp : ∀ᵐ p ∂m,D p∈Icc a b)
    (Gs : ℕ→Set (E×E)) (hGs : ∀ N,Gs N⊆Γ)
    (hMask : SmoothPatchPreparedMaskShell
      (m.withDensity (fun p=>ENNReal.ofReal ((D p)^(-(nθ:ℝ)/2)))) D Gs) :
    ActualPositivePreparedShell m D rel := by
  let w := clippedPhysicalDistanceWeight nθ a b
  let wmin := b^(-(nθ:ℝ)/2)
  let wmax := a^(-(nθ:ℝ)/2)
  have HW := clippedPhysicalDistanceWeight_properties nθ ha hab
  let mw := m.withDensity (fun p=>ENNReal.ofReal (w (D p)))
  have hwm : Measurable (fun p=>ENNReal.ofReal (w (D p))) := (HW.1.comp hD).ennreal_ofReal
  have hEq : mw=m.withDensity (fun p=>ENNReal.ofReal ((D p)^(-(nθ:ℝ)/2))) := by
    apply withDensity_congr_ae
    filter_upwards [hSupp] with p hp
    change ENNReal.ofReal (clippedPhysicalDistanceWeight nθ a b (D p))= _
    rw [HW.2.2.2 (D p) hp]
  rw [←hEq] at hMask
  obtain ⟨K,hK,mask,hmask,hmask1,hplateau,C,e,H,γ,hC,he,hH,hγ,hRate,hShell⟩ := hMask
  have hposΓ : 0 < m (Γ∩rel) := by
    have hm := measure_le_inter_add_diff m rel Γ
    have hdiff : m (rel\Γ)=0 := measure_mono_null (fun p hp=>hp.2) hfull
    rw [hdiff,add_zero] at hm
    exact hpos.trans_le (by simpa [inter_comm] using hm)
  refine ⟨Γ,hΓ,hposΓ,(fun _=>Γ),K,(fun N=>⟨hΓ,(hK N).1,(hK N).2.trans (hGs N)⟩),
    w,HW.1,wmin,wmax,HW.2.1,(fun y=>(HW.2.2.1 y).1),(fun y=>(HW.2.2.1 y).2),
    mask,hmask,hmask1,hplateau,a,b,wmin⁻¹*C,H,e,γ,mul_nonneg (inv_nonneg.mpr HW.2.1.le) hC,hH,he,hγ,?_,?_,?_⟩
  · exact ae_mono Measure.restrict_le_self hSupp
  · intro n
    have hcmp : ENNReal.ofReal wmin • m ≤ mw := by
      rw [←withDensity_const]
      exact withDensity_mono (Eventually.of_forall (fun p=>ENNReal.ofReal_le_ofReal ((HW.2.2.1 (D p)).1)))
    have hmin : 0<wmin := HW.2.1
    have hmin' : ENNReal.ofReal wmin≠0 := (ENNReal.ofReal_pos.mpr hmin).ne'
    have hmul : (ENNReal.ofReal wmin)⁻¹ * ENNReal.ofReal wmin=1 :=
      ENNReal.inv_mul_cancel hmin' ENNReal.ofReal_ne_top
    have hinv : (ENNReal.ofReal wmin)⁻¹=ENNReal.ofReal wmin⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hmin]
    have hbound : m (K (n+1))ᶜ≤ENNReal.ofReal ((wmin⁻¹*C)*((2:ℝ)^(n+1))^(-e)) := by
      calc
        _ = (ENNReal.ofReal wmin)⁻¹ * (ENNReal.ofReal wmin*m (K (n+1))ᶜ) := by rw [←mul_assoc,hmul,one_mul]
        _ ≤ (ENNReal.ofReal wmin)⁻¹ * mw (K (n+1))ᶜ :=
          mul_le_mul_left' (hcmp _) _
        _ ≤ _ := by
          refine (mul_le_mul_left' (hRate (n+1)) _).trans_eq ?_
          rw [hinv,←ENNReal.ofReal_mul (inv_nonneg.mpr hmin.le)]
          congr 1
          ring
    simpa [symmDiff_self] using
      (measure_mono (show Γ\K (n+1) ⊆ (K (n+1))ᶜ from fun _ hp=>hp.2)).trans hbound
  · intro n
    have heq : m.withDensity (Γ.indicator (fun p=>ENNReal.ofReal (w (D p))*mask (n+1) p)) =
        mw.withDensity (mask (n+1)) := by
      dsimp [mw]
      rw [←withDensity_mul _ hwm (hmask (n+1))]
      apply withDensity_congr_ae
      filter_upwards [ae_iff.mpr hfull] with p hp
      exact indicator_of_mem hp _
    simpa only [heq] using hShell n
end
end Falconer
