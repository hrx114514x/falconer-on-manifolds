import Falconer.RadialMiddleRadius
import Falconer.RenBadSelection

/-! If a genuine original pin fibre charges its measurable bad
direction set, normalize only that restricted angular law. Its
sphere support and cap bounds are inherited from the same original
fibre, with a single explicit mass denominator. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def radialOriginalAngularLaw (ν : Measure Y) (Γ : Set (X×Y))
    (rev : X×Y → E) (z : X) : Measure E :=
  Measure.map (fun p => rev (z,p)) (ν.restrict (Prod.mk z ⁻¹' Γ))

theorem radialOriginalAngularLaw_apply (ν : Measure Y) (Γ : Set (X×Y))
    (rev : X×Y → E) (hrev : Measurable rev) (z : X) (B : Set E) (hB : MeasurableSet B) :
    radialOriginalAngularLaw ν Γ rev z B =
      (ν.restrict (Prod.mk z ⁻¹' Γ)) {p | rev (z,p) ∈ B} := by
  exact Measure.map_apply (hrev.comp measurable_prodMk_left) hB

theorem radialOriginalAngularLaw_support (ν : Measure Y) (Γ : Set (X×Y))
    (hΓ : MeasurableSet Γ) (rev : X×Y → E) (hrev : Measurable rev) (z : X)
    (V : Set E) (hV : MeasurableSet V)
    (hVΓ : ∀ p, (z,p) ∈ Γ → rev (z,p) ∈ V) :
    radialOriginalAngularLaw ν Γ rev z Vᶜ = 0 := by
  rw [radialOriginalAngularLaw_apply ν Γ rev hrev z Vᶜ hV.compl,
    Measure.restrict_apply' (hΓ.preimage measurable_prodMk_left)]
  have he : {p | rev (z,p) ∈ Vᶜ} ∩ (Prod.mk z ⁻¹' Γ) = ∅ := by
    ext p
    simp only [mem_inter_iff,mem_setOf_eq,mem_compl_iff,mem_preimage,mem_empty_iff_false,iff_false]
    exact fun hp => hp.1 (hVΓ p hp.2)
  rw [he,measure_empty]

def radialBadAngularLaw (ω : Measure E) (B : Set E) : Measure E :=
  (ω B)⁻¹ • ω.restrict B

theorem radialBadAngularLaw_prob (ω : Measure E) [IsFiniteMeasure ω] (B : Set E)
    (hm : ω B ≠ 0) : IsProbabilityMeasure (radialBadAngularLaw ω B) := by
  constructor
  simp only [radialBadAngularLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hm (measure_ne_top _ _)

theorem radialBadAngularLaw_support (ω : Measure E) (B : Set E) (hB : MeasurableSet B)
    (V : Set E) (hV : ω Vᶜ = 0) :
    radialBadAngularLaw ω B (B∩V)ᶜ = 0 := by
  rw [radialBadAngularLaw,Measure.smul_apply,Measure.restrict_apply' hB]
  have he : B ∩ (B∩V)ᶜ ⊆ Vᶜ := by
    intro p hp hpV
    exact hp.2 ⟨hp.1,hpV⟩
  have hzero : ω (B ∩ (B∩V)ᶜ)=0 := le_antisymm ((measure_mono he).trans_eq hV) (zero_le _)
  rw [inter_comm (B∩V)ᶜ B,hzero,smul_eq_mul,mul_zero]

theorem radialBadAngularLaw_cap_le (ω : Measure E) (B : Set E)
    {a L : ℝ≥0∞} (ha : 0<a) (hm : a ≤ ω B)
    (v : E) (r : ℝ) (hcap : ω (closedBall v r) ≤ L) :
    radialBadAngularLaw ω B (closedBall v r) ≤ a⁻¹*L := by
  rw [radialBadAngularLaw,Measure.smul_apply,smul_eq_mul]
  gcongr
  exact (Measure.restrict_le_self _).trans hcap

theorem radialOriginalAngularLaw_bad_contradiction
    (ν : Measure Y) [IsFiniteMeasure ν] (Γ : Set (X×Y)) (hΓ : MeasurableSet Γ)
    (rev : X×Y → E) (hrev : Measurable rev) (z : X)
    (B V : Set E) (hB : MeasurableSet B) (hV : MeasurableSet V)
    (hVΓ : ∀ p, (z,p) ∈ Γ → rev (z,p) ∈ V)
    {a : ℝ≥0∞} (ha : 0<a) (F : E → ℝ → ℝ≥0∞) (rmin rmax : ℝ)
    (hcap : ∀ v r, rmin≤r → r≤rmax →
      (ν.restrict (Prod.mk z ⁻¹' Γ)) {p | rev (z,p) ∈ closedBall v r} ≤ F v r)
    (hno : ∀ η : Measure E, IsProbabilityMeasure η → η (B∩V)ᶜ = 0 →
      (∀ v r, rmin≤r → r≤rmax → η (closedBall v r) ≤ a⁻¹*F v r) → False) :
    (ν.restrict (Prod.mk z ⁻¹' Γ)) {p | rev (z,p) ∈ B} ≤ a := by
  rw [← radialOriginalAngularLaw_apply ν Γ rev hrev z B hB]
  let ω := radialOriginalAngularLaw ν Γ rev z
  by_contra! h
  have hm : ω B ≠ 0 := (ha.trans h).ne'
  haveI : IsFiniteMeasure ω := by unfold ω radialOriginalAngularLaw; infer_instance
  let η := radialBadAngularLaw ω B
  have hη := radialBadAngularLaw_prob ω B hm
  exact hno η hη (radialBadAngularLaw_support ω B hB V
    (radialOriginalAngularLaw_support ν Γ hΓ rev hrev z V hV hVΓ))
    (fun v r hr hs => radialBadAngularLaw_cap_le ω B ha h.le v r
      (by rw [show ω = radialOriginalAngularLaw ν Γ rev z from rfl,
        radialOriginalAngularLaw_apply ν Γ rev hrev z _ isClosed_closedBall.measurableSet]
          exact hcap v r hr hs))

end
end Falconer
