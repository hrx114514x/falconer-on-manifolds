import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

/-! Outer deletion on the original opposite prepared fibres. The fibre
moment bound is an explicit analytic input, before restriction to any
opposite class. No division by that class's mass occurs. -/
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace Falconer
namespace OriginalFibreDeletion

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace Ω]

def fibre (Γ : Set (X × Y)) (x : X) : Set Y :=
  Prod.mk x ⁻¹' Γ

noncomputable def directionLaw (ν : Measure Y) (Γ : Set (X × Y))
    (w : X × Y → Ω) (x : X) : Measure Ω :=
  (ν.restrict (fibre Γ x)).map (fun y => w (x,y))

def bad (Γ : Set (X × Y)) (w : X × Y → Ω)
    (f : X × Ω → ℝ≥0∞) (T : ℝ≥0∞) : Set (X × Y) :=
  Γ ∩ {p | T < f (p.1,w p)}

theorem fibre_measurable {Γ : Set (X × Y)} (hΓ : MeasurableSet Γ) (x : X) :
    MeasurableSet (fibre Γ x) :=
  measurable_prodMk_left hΓ

theorem bad_measurable {Γ : Set (X × Y)} (hΓ : MeasurableSet Γ)
    {w : X × Y → Ω} (hw : Measurable w)
    {f : X × Ω → ℝ≥0∞} (hf : Measurable f) (T : ℝ≥0∞) :
    MeasurableSet (bad Γ w f T) :=
  hΓ.inter (measurableSet_lt measurable_const (hf.comp (measurable_fst.prodMk hw)))

theorem directionLaw_bad_mass (ν : Measure Y)
    {Γ : Set (X × Y)} (hΓ : MeasurableSet Γ)
    {w : X × Y → Ω} (hw : Measurable w)
    {f : X × Ω → ℝ≥0∞} (hf : Measurable f)
    (x : X) (T : ℝ≥0∞) :
    ν (fibre (bad Γ w f T) x) =
      directionLaw ν Γ w x {ω | T < f (x,ω)} := by
  have hfx : Measurable (fun ω => f (x,ω)) := hf.comp measurable_prodMk_left
  have hwy : Measurable (fun y => w (x,y)) := hw.comp measurable_prodMk_left
  have hS : MeasurableSet {ω | T < f (x,ω)} := measurableSet_lt measurable_const hfx
  rw [directionLaw, Measure.map_apply hwy hS, Measure.restrict_apply (hwy hS)]
  congr 1
  ext y
  simp only [fibre, bad, preimage_inter, mem_inter_iff, mem_preimage, mem_setOf_eq]
  exact and_comm

theorem bad_direction_markov (lam : Measure Ω) (f : Ω → ℝ≥0∞)
    (hf : Measurable f) {T ε : ℝ≥0∞} (hT : T ≠ 0) (hTf : T ≠ ⊤)
    (hmean : ∫⁻ ω, f ω ∂lam ≤ T*ε) :
    lam {ω | T < f ω} ≤ ε := by
  apply (ENNReal.mul_le_mul_left hT hTf).mp
  calc
    T * lam {ω | T < f ω} ≤ T * lam {ω | T ≤ f ω} :=
      mul_le_mul_left' (measure_mono (μ := lam) (show {ω | T < f ω} ⊆ {ω | T ≤ f ω} from by intro z hz; exact le_of_lt (show T < f z from hz))) T
    _ ≤ ∫⁻ ω, f ω ∂lam := mul_meas_ge_le_lintegral hf T
    _ ≤ T*ε := hmean

/-- First compute the mean against the original opposite fibre. Then
the discarded pair mass on any opposite class is bounded by integrating
the same bound over the original pin law. -/
theorem restricted_bad_mass_le (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {Γ : Set (X × Y)} (hΓ : MeasurableSet Γ)
    {w : X × Y → Ω} (hw : Measurable w)
    {f : X × Ω → ℝ≥0∞} (hf : Measurable f)
    {T ε : ℝ≥0∞} (hT : T ≠ 0) (hTf : T ≠ ⊤)
    (C : Set Y)
    (hmean : ∀ᵐ x ∂μ, ∫⁻ ω, f (x,ω) ∂directionLaw ν Γ w x ≤ T*ε) :
    (μ.prod ν) (bad Γ w f T ∩ Prod.snd ⁻¹' C) ≤ ε * μ univ := by
  calc
    _ ≤ (μ.prod ν) (bad Γ w f T) := measure_mono inter_subset_left
    _ = ∫⁻ x, ν (fibre (bad Γ w f T) x) ∂μ :=
      Measure.prod_apply (bad_measurable hΓ hw hf T)
    _ ≤ ∫⁻ _ : X, ε ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hmean] with x hx
      rw [directionLaw_bad_mass ν hΓ hw hf x T]
      exact bad_direction_markov _ _ (hf.comp measurable_prodMk_left) hT hTf hx
    _ = _ := lintegral_const ε

/-- Finite union accounting needs only the number of class/descriptor
indices, including duplicate or overlapping deletion sets. -/
theorem finite_deletion_union {I : Type*} (s : Finset I)
    (μ : Measure X) (A : I → Set X) (e : I → ℝ≥0∞)
    (he : ∀ i ∈ s, μ (A i) ≤ e i) :
    μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, e i :=
  (measure_biUnion_finset_le s A).trans (Finset.sum_le_sum he)

theorem finite_class_descriptor_deletion {I J : Type*}
    (s : Finset I) (t : Finset J)
    (μ : Measure X) (A : I × J → Set X) (ε M : ℝ≥0∞)
    (he : ∀ k ∈ s.product t, μ (A k) ≤ ε * M) :
    μ (⋃ k ∈ s.product t, A k) ≤
      ((s.card : ℝ≥0∞) * (t.card : ℝ≥0∞)) * (ε * M) := by
  calc
    _ ≤ ∑ _k ∈ s.product t, ε * M :=
      finite_deletion_union _ _ _ _ he
    _ = _ := by simp [Finset.card_product, nsmul_eq_mul]

/-- Class-indexed tests may have entirely different scoring functions
and thresholds. Their expectations are always taken with the same original
direction law, and a tiny (even empty) opposite class causes no loss. -/
theorem all_class_descriptor_bad_mass {I J : Type*}
    (s : Finset I) (t : Finset J)
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    {Γ : Set (X × Y)} (hΓ : MeasurableSet Γ)
    {w : X × Y → Ω} (hw : Measurable w)
    (C : I → Set Y) (f : I × J → X × Ω → ℝ≥0∞)
    (T : I × J → ℝ≥0∞) (ε : ℝ≥0∞)
    (hf : ∀ k ∈ s.product t, Measurable (f k))
    (hT : ∀ k ∈ s.product t, T k ≠ 0)
    (hTf : ∀ k ∈ s.product t, T k ≠ ⊤)
    (hmean : ∀ k ∈ s.product t, ∀ᵐ x ∂μ,
      ∫⁻ ω, f k (x,ω) ∂directionLaw ν Γ w x ≤ T k * ε) :
    (μ.prod ν) (⋃ k ∈ s.product t,
      bad Γ w (f k) (T k) ∩ Prod.snd ⁻¹' C k.1) ≤
      ((s.card : ℝ≥0∞) * (t.card : ℝ≥0∞)) * (ε * μ univ) := by
  apply finite_class_descriptor_deletion
  intro k hk
  exact restricted_bad_mass_le μ ν hΓ hw (hf k hk) (hT k hk) (hTf k hk)
    (C k.1) (hmean k hk)

/-- Two orientations combine in the original product measure, via
the coordinate swap, without introducing reciprocal class masses. -/
theorem two_orientation_union (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (D : Set (X × Y)) {E : Set (Y × X)}
    (hE : MeasurableSet E) {a b : ℝ≥0∞}
    (hD : (μ.prod ν) D ≤ a) (hEr : (ν.prod μ) E ≤ b) :
    (μ.prod ν) (D ∪ Prod.swap ⁻¹' E) ≤ a+b := by
  have hswap : (μ.prod ν) (Prod.swap ⁻¹' E) = (ν.prod μ) E := by
    rw [← Measure.map_apply measurable_swap hE, Measure.prod_swap]
  exact (measure_union_le _ _).trans (add_le_add hD (hswap ▸ hEr))

/-- A mask of modulus at most one has deficit supported on the deleted
pair set if its plateau includes all surviving pairs. This accounts
for smoothing without any estimate on its derivatives. -/
theorem mask_deficit_le (μ : Measure X) (Γ D : Set X)
    (hΓ : MeasurableSet Γ) (m : X → ℝ≥0∞) (hplateau : ∀ x ∈ Γ \ D, m x = 1) :
    (∫⁻ x in Γ, 1 - m x ∂μ) ≤ μ D := by
  calc
    _ ≤ ∫⁻ x, D.indicator (fun _ => (1:ℝ≥0∞)) x ∂μ.restrict Γ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hΓ] with x hx
      by_cases hd : x ∈ D
      · rw [indicator_of_mem hd]
        exact tsub_le_self
      · rw [indicator_of_not_mem hd, hplateau x ⟨hx,hd⟩, tsub_self]
    _ ≤ _ := (lintegral_indicator_one_le D).trans (Measure.restrict_apply_le Γ D)

end OriginalFibreDeletion
end Falconer
