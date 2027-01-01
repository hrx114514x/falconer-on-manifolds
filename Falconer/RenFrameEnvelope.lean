import Falconer.RenFinnerFinite
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Coordinate-parallel tube envelopes. On each finite box their
one missing-coordinate masses cancel by Finner, and the rectangles
exhaust the entire physical coordinate space. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000

variable {m : ℕ} {ι : Type*}

def renFrameEnvelope (i : Fin m) (a : Fin m → ℝ) : Set (Fin m → ℝ) :=
  univ.pi (fun j => if j=i then univ else Icc (a j-1) (a j+1))

theorem renFrameEnvelope_mem {i : Fin m} {a x : Fin m → ℝ} :
    x ∈ renFrameEnvelope i a ↔ ∀ j, j ≠ i → |x j-a j| ≤ 1 := by
  simp only [renFrameEnvelope,Set.mem_pi,mem_univ,true_implies]
  constructor
  · intro h j hj
    have h' := h j
    rw [if_neg hj] at h'
    exact abs_le.mpr (by constructor <;> linarith [h'.1,h'.2])
  · intro h j
    by_cases hj : j=i
    · simp [hj]
    · rw [if_neg hj]
      have h' := abs_le.mp (h j hj)
      exact ⟨by linarith [h'.1],by linarith [h'.2]⟩

theorem renFrameEnvelope_measurable (i : Fin m) (a : Fin m → ℝ) :
    MeasurableSet (renFrameEnvelope i a) := by
  apply MeasurableSet.pi countable_univ
  intro j _
  split_ifs <;> simp

def renFrameCount (T : Fin m → Finset ι) (a : ι → Fin m → ℝ)
    (i : Fin m) (x : Fin m → ℝ) : ℝ≥0∞ :=
  ∑ t ∈ T i, (renFrameEnvelope i (a t)).indicator (fun _ => (1:ℝ≥0∞)) x

theorem renFrameCount_measurable (T : Fin m → Finset ι) (a : ι → Fin m → ℝ)
    (i : Fin m) : Measurable (renFrameCount T a i) :=
  Finset.measurable_sum _ fun t _ => measurable_const.indicator (renFrameEnvelope_measurable i (a t))

theorem renFrameCount_missing (T : Fin m → Finset ι) (a : ι → Fin m → ℝ)
    (i : Fin m) : renMissingCoord (renFrameCount T a i) i := by
  intro x y hxy
  unfold renFrameCount
  apply Finset.sum_congr rfl
  intro t _
  have he : x ∈ renFrameEnvelope i (a t) ↔ y ∈ renFrameEnvelope i (a t) := by
    simp only [renFrameEnvelope_mem]
    exact forall_congr' fun j => by
      by_cases hj : j=i
      · simp [hj]
      · rw [hxy j hj]
  by_cases hx : x ∈ renFrameEnvelope i (a t)
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (he.mp hx)]
  · rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem (fun h => hx (he.mpr h))]

/-- Projected cross-section envelope has measure at most 2^(m−1);
the missing axis contributes exactly μ(univ). -/
theorem renFrameEnvelope_finite_mass (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) (i : Fin m) (a : Fin m → ℝ) :
    renPiMeasure μ m (renFrameEnvelope i a) ≤ μ univ * (2:ℝ≥0∞)^(m-1) := by
  unfold renFrameEnvelope renPiMeasure
  rw [Measure.pi_pi]
  have hplate : ∀ j : Fin m,
      μ (if j=i then univ else Icc (a j-1) (a j+1)) ≤
        if j=i then μ univ else (2:ℝ≥0∞) := by
    intro j
    split_ifs
    · rfl
    · apply (hμ _).trans
      rw [Real.volume_Icc]
      have he : (a j+1)-(a j-1) = 2 := by ring
      rw [he]; norm_num
  apply (Finset.prod_le_prod' (fun j _ => hplate j)).trans
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),if_pos rfl]
  apply mul_le_mul_left'
  have h := Finset.card_erase_of_mem (Finset.mem_univ i)
  have hr : (∏ j ∈ Finset.univ.erase i, if j=i then μ univ else (2:ℝ≥0∞)) =
      (2:ℝ≥0∞)^(m-1) := by
    rw [← show (Finset.univ.erase i).card = m-1 from by simpa using h]
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  exact le_of_eq hr

theorem renFrameCount_finite_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≤ volume) (T : Fin m → Finset ι) (a : ι → Fin m → ℝ)
    (i : Fin m) :
    (∫⁻ x, renFrameCount T a i x ∂renPiMeasure μ m) ≤
      μ univ * ((T i).card*(2:ℝ≥0∞)^(m-1)) := by
  unfold renFrameCount
  rw [lintegral_finset_sum _ (fun t _ => measurable_const.indicator (renFrameEnvelope_measurable i (a t)))]
  calc
    _ ≤ ∑ _t ∈ T i, μ univ*(2:ℝ≥0∞)^(m-1) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [lintegral_indicator_const (renFrameEnvelope_measurable i (a t)),one_mul]
      exact renFrameEnvelope_finite_mass μ hμ i (a t)
    _ = _ := by simp; ring

/-- Actual global coordinate-envelope bound for all m≥2. This is
strong enough to handle tube families parallel to one orthonormal
frame in full dimension. -/
theorem renFrameCount_global (n : ℕ)
    (T : Fin (n+2) → Finset ι) (a : ι → Fin (n+2) → ℝ) :
    (∫⁻ x, ∏ i, renFrameCount T a i x ^ (1/((n:ℝ)+1))) ≤
      ∏ i, ((T i).card*(2:ℝ≥0∞)^(n+1))^(1/((n:ℝ)+1)) := by
  let f := fun x : Fin (n+2) → ℝ => ∏ i, renFrameCount T a i x^(1/((n:ℝ)+1))
  let B := fun R : ℕ => Set.univ.pi (fun _ : Fin (n+2) => Icc (-((R:ℝ)+1)) ((R:ℝ)+1))
  have hBmono : Monotone B := by
    intro p q hpq x hx
    apply (mem_pi.mp hx |> fun h => ?_)
    intro i hi
    have hq : (p:ℝ) ≤ q := by exact_mod_cast hpq
    have hp := h i (mem_univ i)
    exact ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hBcover : (⋃ R, B R) = Set.univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨R,hR⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.mpr ⟨R,?_⟩
    apply Set.mem_pi.mpr
    intro i hi
    have hx := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hx
    have hh := abs_le.mp (hx.trans hR)
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hbound (R : ℕ) : (∫⁻ x in B R, f x) ≤
      ∏ i, ((T i).card*(2:ℝ≥0∞)^(n+1))^(1/((n:ℝ)+1)) := by
    let μ := (volume : Measure ℝ).restrict (Icc (-((R:ℝ)+1)) ((R:ℝ)+1))
    letI : IsFiniteMeasure μ := ⟨by
      dsimp [μ]
      rw [Measure.restrict_apply_univ,Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
    have hμ : 0 < μ univ := by
      rw [Measure.restrict_apply_univ,Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) R])
    have hμle : μ ≤ volume := Measure.restrict_le_self
    have h := renFinner_finite μ hμ 0 n (renFrameCount T a)
      (renFrameCount_measurable T a) (renFrameCount_missing T a)
      (fun i => ((T i).card*(2:ℝ≥0∞)^(n+1)))
      (fun i => by simpa only [Nat.add_sub_cancel] using renFrameCount_finite_integral μ hμle T a i)
    change (∫⁻ x, f x ∂Measure.pi (fun _ : Fin (n+2) => (volume : Measure ℝ).restrict (Icc (-((R:ℝ)+1)) ((R:ℝ)+1)))) ≤ _ at h
    rw [← Measure.restrict_pi_pi (fun _ : Fin (n+2) => (volume : Measure ℝ))
      (fun _ => Icc (-((R:ℝ)+1)) ((R:ℝ)+1))] at h
    exact h
  change (∫⁻ x, f x) ≤ _
  calc
    _ = ∫⁻ x in (Set.univ : Set (Fin (n+2) → ℝ)), f x := by rw [Measure.restrict_univ]
    _ = ⨆ R, ∫⁻ x in B R, f x := by rw [← hBcover,setLIntegral_iUnion_of_directed f hBmono.directed_le]
    _ ≤ _ := iSup_le hbound

end
end Falconer
