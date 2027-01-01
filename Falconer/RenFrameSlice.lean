import Falconer.RenFrameEnvelope

/-! Fixed orthogonal frame families need not span the ambient space.
Integrate the inactive complementary coordinates by actual Fubini and
finite-factor Hölder, obtaining only the dimension-dependent constant. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000

variable {m l : ℕ} {ι : Type*}

def renFrameCrossBox (a : Fin l → ℝ) : Set (Fin l → ℝ) :=
  Icc (a-(fun _ => 1)) (a+(fun _ => 1))

theorem renFrameCrossBox_mem {a z : Fin l → ℝ} :
    z ∈ renFrameCrossBox a ↔ ∀ j, |z j-a j| ≤ 1 := by
  constructor
  · rintro ⟨h₁,h₂⟩ j
    have h₁' := h₁ j
    have h₂' := h₂ j
    change a j-1 ≤ z j at h₁'
    change z j ≤ a j+1 at h₂'
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    constructor <;> intro j
    · have hh := (abs_le.mp (h j)).1
      change a j-1 ≤ z j
      linarith
    · have hh := (abs_le.mp (h j)).2
      change z j ≤ a j+1
      linarith

theorem renFrameCrossBox_measurable (a : Fin l → ℝ) :
    MeasurableSet (renFrameCrossBox a) := isClosed_Icc.measurableSet

theorem renFrameCrossBox_volume (a : Fin l → ℝ) :
    volume (renFrameCrossBox a) = (2:ℝ≥0∞)^l := by
  unfold renFrameCrossBox
  rw [Real.volume_Icc_pi]
  have h (i : Fin l) : (a+(fun _ : Fin l => (1:ℝ))) i-(a-(fun _ : Fin l => (1:ℝ))) i = 2 := by
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  simp_rw [h]
  simp

def renFrameActive (T : Fin m → Finset ι) (c : ι → Fin l → ℝ)
    (z : Fin l → ℝ) (i : Fin m) : Finset ι :=
  (T i).filter (fun t => z ∈ renFrameCrossBox (c t))

def renFrameCrossCount (T : Fin m → Finset ι) (c : ι → Fin l → ℝ)
    (i : Fin m) (z : Fin l → ℝ) : ℝ≥0∞ :=
  ∑ t ∈ T i, (renFrameCrossBox (c t)).indicator (fun _ => (1:ℝ≥0∞)) z

theorem renFrameCrossCount_card (T : Fin m → Finset ι) (c : ι → Fin l → ℝ)
    (i : Fin m) (z : Fin l → ℝ) :
    renFrameCrossCount T c i z = ((renFrameActive T c z i).card:ℝ≥0∞) := by
  unfold renFrameCrossCount renFrameActive
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : z ∈ renFrameCrossBox (c t) <;> simp [h,Set.indicator_of_mem,Set.indicator_of_not_mem]

theorem renFrameCrossCount_bound (T : Fin m → Finset ι) (c : ι → Fin l → ℝ)
    (i : Fin m) (z : Fin l → ℝ) :
    renFrameCrossCount T c i z ≤ ((T i).card:ℝ≥0∞) := by
  rw [renFrameCrossCount_card]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

theorem renFrameCrossCount_measurable (T : Fin m → Finset ι) (c : ι → Fin l → ℝ)
    (i : Fin m) : Measurable (renFrameCrossCount T c i) :=
  Finset.measurable_sum _ fun t _ => measurable_const.indicator (renFrameCrossBox_measurable _)

theorem renFrameCrossCount_integral (T : Fin m → Finset ι) (c : ι → Fin l → ℝ)
    (i : Fin m) : (∫⁻ z, renFrameCrossCount T c i z) = (T i).card*(2:ℝ≥0∞)^l := by
  unfold renFrameCrossCount
  rw [lintegral_finset_sum _ (fun t _ => measurable_const.indicator (renFrameCrossBox_measurable _))]
  calc
    _ = ∑ t ∈ T i, (2:ℝ≥0∞)^l := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [lintegral_indicator_const (renFrameCrossBox_measurable _),one_mul,renFrameCrossBox_volume]
    _ = _ := by simp

def renFrameSliceCount (T : Fin m → Finset ι) (a : ι → Fin m → ℝ)
    (c : ι → Fin l → ℝ) (i : Fin m) (p : (Fin m → ℝ) × (Fin l → ℝ)) : ℝ≥0∞ :=
  ∑ t ∈ T i, (renFrameEnvelope i (a t) ×ˢ renFrameCrossBox (c t)).indicator (fun _ => (1:ℝ≥0∞)) p

theorem renFrameSliceCount_measurable (T : Fin m → Finset ι) (a : ι → Fin m → ℝ)
    (c : ι → Fin l → ℝ) (i : Fin m) :
    Measurable (renFrameSliceCount T a c i) :=
  Finset.measurable_sum _ fun t _ =>
    measurable_const.indicator ((renFrameEnvelope_measurable _ _).prod (renFrameCrossBox_measurable _))

theorem renFrameSliceCount_eq_active (T : Fin m → Finset ι) (a : ι → Fin m → ℝ)
    (c : ι → Fin l → ℝ) (i : Fin m) (x : Fin m → ℝ) (z : Fin l → ℝ) :
    renFrameSliceCount T a c i (x,z) = renFrameCount (renFrameActive T c z) a i x := by
  unfold renFrameSliceCount renFrameCount renFrameActive
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hz : z ∈ renFrameCrossBox (c t) <;> by_cases hx : x ∈ renFrameEnvelope i (a t) <;>
    simp [hz,hx,Set.indicator_of_mem,Set.indicator_of_not_mem]

/-- True crossing-coordinate envelope estimate for m=n+2 axes and any
number of remaining coordinates. -/
theorem renFrameSlice_global (n l : ℕ)
    (T : Fin (n+2) → Finset ι) (a : ι → Fin (n+2) → ℝ) (c : ι → Fin l → ℝ) :
    (∫⁻ p : (Fin (n+2) → ℝ) × (Fin l → ℝ), ∏ i, renFrameSliceCount T a c i p ^ (1/((n:ℝ)+1))) ≤
      (2:ℝ≥0∞)^(n+2+l)*∏ i, ((T i).card:ℝ≥0∞)^(1/((n:ℝ)+1)) := by
  let p : ℝ := 1/((n:ℝ)+1)
  let q : ℝ := 1/((n:ℝ)+2)
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hpq : 0 ≤ p-q := by
    dsimp [p,q]
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hsumq : ∑ _ : Fin (n+2), q = 1 := by
    simp [q,nsmul_eq_mul]; field_simp
  have hep : ((n+1:ℕ):ℝ)*p = 1 := by dsimp [p]; push_cast; field_simp
  have heq : ((n+2:ℕ):ℝ)*q = 1 := by dsimp [q]; push_cast; field_simp
  let g := renFrameCrossCount T c
  have hGm : ∀ i, Measurable (g i) := renFrameCrossCount_measurable T c
  have hFm : Measurable (fun v : (Fin (n+2) → ℝ) × (Fin l → ℝ) =>
      ∏ i, renFrameSliceCount T a c i v^p) :=
    Finset.measurable_prod _ fun i _ => (renFrameSliceCount_measurable T a c i).pow_const _
  change (∫⁻ v : (Fin (n+2) → ℝ) × (Fin l → ℝ), ∏ i, renFrameSliceCount T a c i v^p) ≤ _
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ hFm.aemeasurable]
  have hinner (z : Fin l → ℝ) :
      (∫⁻ x, ∏ i, renFrameSliceCount T a c i (x,z)^p) ≤
        (2:ℝ≥0∞)^(n+2)*∏ i, g i z^p := by
    simp_rw [renFrameSliceCount_eq_active]
    apply (renFrameCount_global n (renFrameActive T c z) a).trans_eq
    have hci (i : Fin (n+2)) : ((renFrameActive T c z i).card:ℝ≥0∞) = g i z :=
      (renFrameCrossCount_card T c i z).symm
    have he2 : ((2:ℝ≥0∞)^(n+1))^p = 2 := by
      rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,hep,ENNReal.rpow_one]
    change (∏ i, (((renFrameActive T c z i).card:ℝ≥0∞)*2^(n+1))^p) = _
    simp_rw [hci,ENNReal.mul_rpow_of_nonneg _ _ hp,he2]
    rw [Finset.prod_mul_distrib]
    simp [mul_comm]
  have hg_mono : ∀ z i, g i z^p ≤ ((T i).card:ℝ≥0∞)^(p-q)*g i z^q := by
    intro z i
    calc
      _ = g i z^((p-q)+q) := by congr 1; ring
      _ = _ := ENNReal.rpow_add_of_nonneg _ _ hpq hq
      _ ≤ _ := mul_le_mul_right' (ENNReal.rpow_le_rpow (renFrameCrossCount_bound T c i z) hpq) _
  have hGq : Measurable (fun z => ∏ i, g i z^q) :=
    Finset.measurable_prod _ fun i _ => (hGm i).pow_const _
  calc
    _ ≤ ∫⁻ z, (2:ℝ≥0∞)^(n+2)*∏ i, g i z^p := lintegral_mono hinner
    _ ≤ ∫⁻ z, ((2:ℝ≥0∞)^(n+2)*∏ i, ((T i).card:ℝ≥0∞)^(p-q))*∏ i, g i z^q := by
      apply lintegral_mono
      intro z
      change (2:ℝ≥0∞)^(n+2)*∏ i, g i z^p ≤ ((2:ℝ≥0∞)^(n+2)*∏ i, ((T i).card:ℝ≥0∞)^(p-q))*∏ i, g i z^q
      rw [mul_assoc,← Finset.prod_mul_distrib]
      exact mul_le_mul_left' (Finset.prod_le_prod' (fun i _ => hg_mono z i)) _
    _ = ((2:ℝ≥0∞)^(n+2)*∏ i, ((T i).card:ℝ≥0∞)^(p-q))*(∫⁻ z, ∏ i, g i z^q) :=
      lintegral_const_mul _ hGq
    _ ≤ ((2:ℝ≥0∞)^(n+2)*∏ i, ((T i).card:ℝ≥0∞)^(p-q))*
        ∏ i, ((∫⁻ z, g i z))^q := by
      apply mul_le_mul_left'
      exact ENNReal.lintegral_prod_norm_pow_le _ (fun i _ => (hGm i).aemeasurable) hsumq (fun _ _ => hq)
    _ = _ := by
      have hgi (i : Fin (n+2)) : (∫⁻ z, g i z) = (T i).card*(2:ℝ≥0∞)^l := renFrameCrossCount_integral T c i
      simp_rw [hgi,ENNReal.mul_rpow_of_nonneg _ _ hq]
      rw [Finset.prod_mul_distrib]
      have hconst : (∏ _ : Fin (n+2), ((2:ℝ≥0∞)^l)^q) = (2:ℝ≥0∞)^l := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        rw [← ENNReal.rpow_natCast (x := ((2:ℝ≥0∞)^l)^q),← ENNReal.rpow_mul,
          mul_comm q (n+2:ℕ),heq,ENNReal.rpow_one]
      rw [hconst]
      calc
        _ = ((2:ℝ≥0∞)^(n+2)*(2:ℝ≥0∞)^l)*
            ((∏ i, ((T i).card:ℝ≥0∞)^(p-q))*∏ i, ((T i).card:ℝ≥0∞)^q) := by ring
        _ = _ := by
          rw [← pow_add,← Finset.prod_mul_distrib]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [← ENNReal.rpow_add_of_nonneg _ _ hpq hq,sub_add_cancel]

end
end Falconer
