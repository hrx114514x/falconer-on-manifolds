import Falconer.RenFrameEnvelope

/-! Global Loomis--Whitney / Finner for arbitrary measurable
cross-sections, not merely boxes. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 1500000

def renDeleteCoord {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : Fin n → ℝ :=
  fun j => x (i.succAbove j)

theorem renDeleteCoord_measurable {n : ℕ} (i : Fin (n+1)) : Measurable (renDeleteCoord i) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply _

theorem renDeleteCoord_missing {n : ℕ} (i : Fin (n+1))
    (g : (Fin n → ℝ) → ℝ≥0∞) :
    renMissingCoord (g ∘ renDeleteCoord i) i := by
  intro x y h
  change g (renDeleteCoord i x) = g (renDeleteCoord i y)
  apply congrArg g
  funext j
  exact h (i.succAbove j) (Fin.succAbove_ne _ _)

theorem renDeleteCoord_finite_integral {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : renPiMeasure μ n ≤ volume) (i : Fin (n+1)) (g : (Fin n → ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, g (renDeleteCoord i x) ∂renPiMeasure μ (n+1)) ≤ μ univ*(∫⁻ z, g z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have he : MeasurePreserving e (renPiMeasure μ (n+1)) (μ.prod (renPiMeasure μ n)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) i
  have hdel (x : Fin (n+1) → ℝ) : renDeleteCoord i x = (e x).2 := rfl
  simp_rw [hdel]
  rw [← he.lintegral_map_equiv (fun p : ℝ × (Fin n → ℝ) => g p.2)]
  rw [lintegral_prod _ (show AEMeasurable (fun p : ℝ × (Fin n → ℝ) => g p.2) (μ.prod (renPiMeasure μ n)) from (hg.comp measurable_snd).aemeasurable)]
  simp only [lintegral_const]
  rw [mul_comm]
  exact mul_le_mul_left' (lintegral_mono' hμ (fun _ => le_rfl)) _

theorem renFinner_global (n : ℕ) (g : Fin (n+2) → (Fin (n+1) → ℝ) → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) :
    (∫⁻ x, ∏ i, g i (renDeleteCoord i x)^(1/((n:ℝ)+1))) ≤
      ∏ i, (∫⁻ z, g i z)^(1/((n:ℝ)+1)) := by
  let f := fun x : Fin (n+2) → ℝ => ∏ i, g i (renDeleteCoord i x)^(1/((n:ℝ)+1))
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
  have hbound (R : ℕ) : (∫⁻ x in B R, f x) ≤ ∏ i, (∫⁻ z, g i z)^(1/((n:ℝ)+1)) := by
    let μ := (volume : Measure ℝ).restrict (Icc (-((R:ℝ)+1)) ((R:ℝ)+1))
    letI : IsFiniteMeasure μ := ⟨by
      dsimp [μ]
      rw [Measure.restrict_apply_univ,Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
    have hm : 0 < μ univ := by
      rw [Measure.restrict_apply_univ,Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) R])
    have hμle : renPiMeasure μ (n+1) ≤ volume := by
      unfold renPiMeasure μ
      rw [← Measure.restrict_pi_pi (fun _ : Fin (n+1) => (volume : Measure ℝ))]
      exact Measure.restrict_le_self
    have h := renFinner_finite μ hm 0 n (fun i => g i ∘ renDeleteCoord i)
      (fun i => (hg i).comp (renDeleteCoord_measurable i))
      (fun i => renDeleteCoord_missing i (g i)) (fun i => ∫⁻ z, g i z)
      (fun i => renDeleteCoord_finite_integral μ hμle i (g i) (hg i))
    change (∫⁻ x, f x ∂Measure.pi (fun _ : Fin (n+2) => μ)) ≤ _ at h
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
