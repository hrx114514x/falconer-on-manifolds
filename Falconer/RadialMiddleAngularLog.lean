import Falconer.RadialMiddleAngularLaw
import Falconer.RadialLogBorel

/-! The actual reverse Log angular law is supported on the unit sphere
and retains the original cap estimates. Restriction to a bad set
of mass greater than R^{-β} costs exactly that one extra exponent. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal ContDiff
variable {X : Type*} [MeasurableSpace X]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialBadAngularLaw_test_le (ang : Measure E) (B A : Set E)
    {a L : ℝ≥0∞} (hm : a ≤ ang B) (h : ang A ≤ L) :
    radialBadAngularLaw ang B A ≤ a⁻¹*L := by
  rw [radialBadAngularLaw,Measure.smul_apply,smul_eq_mul]
  gcongr
  exact (Measure.restrict_le_self A).trans h

theorem radialLogAngularLaw_test_eq
    (ν : Measure E) (Γ : Set (X×E)) (hΓm : MeasurableSet Γ) (f : X → E) (hf : Measurable f)
    (Log : E×E → E) (O : Set (E×E)) (hO : IsOpen O)
    (hLog : ContDiffOn ℝ ∞ Log O) (hn : ∀ p ∈ O, Log p ≠ 0)
    (z : X) (hΓ : ∀ p, (z,p) ∈ Γ → (f z,p) ∈ O)
    (A : Set E) (hA : MeasurableSet A) :
    radialOriginalAngularLaw ν Γ (fun p => radialLogBorel Log O (f p.1,p.2)) z A =
      (ν.restrict (Prod.mk z ⁻¹' Γ)) {p | radialLogDirection Log (f z) p ∈ A} := by
  have hrev : Measurable (fun p : X×E => radialLogBorel Log O (f p.1,p.2)) :=
    (radialLogBorel_measurable Log O hO hLog hn).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  rw [radialOriginalAngularLaw_apply ν Γ _ hrev z A hA]
  have he : {p | radialLogBorel Log O (f z,p) ∈ A} ∩ (Prod.mk z ⁻¹' Γ) =
      {p | radialLogDirection Log (f z) p ∈ A} ∩ (Prod.mk z ⁻¹' Γ) := by
    ext p
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage]
    constructor <;> rintro ⟨h,hG⟩
    · exact ⟨by simpa [radialLogBorel_eq Log O _ (hΓ p hG)] using h,hG⟩
    · exact ⟨by simpa [radialLogBorel_eq Log O _ (hΓ p hG)] using h,hG⟩
  have hm : MeasurableSet (Prod.mk z ⁻¹' Γ) := hΓm.preimage measurable_prodMk_left
  rw [Measure.restrict_apply' hm,Measure.restrict_apply' hm,he]

theorem radialLogAngularLaw_bad_cap
    (ν : Measure E) [IsFiniteMeasure ν] (Γ : Set (X×E)) (hΓm : MeasurableSet Γ)
    (f : X → E) (hf : Measurable f)
    (Log : E×E → E) (O : Set (E×E)) (hO : IsOpen O)
    (hLog : ContDiffOn ℝ ∞ Log O) (hn : ∀ p ∈ O, Log p ≠ 0)
    (z : X) (hΓ : ∀ p, (z,p) ∈ Γ → (f z,p) ∈ O)
    (B : Set E) (hB : MeasurableSet B)
    {R β ε q : ℝ} (hR : 0<R) (rmin rmax : ℝ)
    (hcap : ∀ v r, rmin≤r → r≤rmax →
      (ν.restrict (Prod.mk z ⁻¹' Γ)) {p | radialLogDirection Log (f z) p ∈ closedBall v r} ≤
        ENNReal.ofReal (R^ε*r^q))
    (hm : ENNReal.ofReal (R^(-β)) ≤
      radialOriginalAngularLaw ν Γ (fun p => radialLogBorel Log O (f p.1,p.2)) z B) :
    let ang := radialOriginalAngularLaw ν Γ (fun p => radialLogBorel Log O (f p.1,p.2)) z
    let η := radialBadAngularLaw ang B
    IsProbabilityMeasure η ∧ η (B∩sphere (0:E) 1)ᶜ = 0 ∧
      ∀ v r, rmin≤r → r≤rmax → η (closedBall v r) ≤ ENNReal.ofReal (R^(ε+β)*r^q) := by
  let rev := fun p : X×E => radialLogBorel Log O (f p.1,p.2)
  let ang := radialOriginalAngularLaw ν Γ rev z
  let η := radialBadAngularLaw ang B
  have hrev : Measurable rev := (radialLogBorel_measurable Log O hO hLog hn).comp
    ((hf.comp measurable_fst).prodMk measurable_snd)
  haveI : IsFiniteMeasure ang := by unfold ang radialOriginalAngularLaw; infer_instance
  have hm0 : ang B ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)) hm).ne'
  have hsphere : ang (sphere (0:E) 1)ᶜ = 0 := by
    apply radialOriginalAngularLaw_support ν Γ hΓm rev hrev z _ isClosed_sphere.measurableSet
    intro p hp
    change radialLogBorel Log O (f z,p) ∈ sphere (0:E) 1
    rw [radialLogBorel_eq Log O _ (hΓ p hp),mem_sphere,dist_zero_right]
    exact radialLogDirection_norm Log (f z) p (hn _ (hΓ p hp))
  refine ⟨radialBadAngularLaw_prob ang B hm0,radialBadAngularLaw_support ang B hB _ hsphere,?_⟩
  intro v r hr hs
  have hc : ang (closedBall v r) ≤ ENNReal.ofReal (R^ε*r^q) := by
    rw [show ang = radialOriginalAngularLaw ν Γ rev z from rfl]
    exact (radialLogAngularLaw_test_eq ν Γ hΓm f hf Log O hO hLog hn z hΓ _ isClosed_closedBall.measurableSet).trans_le
      (hcap v r hr hs)
  apply (radialBadAngularLaw_test_le ang B (closedBall v r) hm hc).trans_eq
  rw [Real.rpow_neg hR.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR β),inv_inv,
    ← ENNReal.ofReal_mul (by positivity),← mul_assoc,← Real.rpow_add hR]
  congr 2 <;> ring

end
end Falconer
