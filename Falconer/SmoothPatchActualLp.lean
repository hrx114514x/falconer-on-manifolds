import Falconer.SmoothPatchBandLp
import Falconer.SmoothPatchActualBesov

/-! The actual fixed distance law has an L^{1+ε} density under the
same fixed-law band-size assumptions. The real nonnegative
representative is dominated by the same complex L¹/Lᵖ band sum. -/
open Set MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform
namespace Falconer
noncomputable section

theorem patchBand_actual_memLp_of_size (μ : Measure ℝ) [IsFiniteMeasure μ]
    (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c)
    (hsize : ∀ n, ‖patchBandL1 μ n‖ ≤ A*((2:ℝ)^(-c))^n) :
    ∃ p : ℝ≥0, 1 < p ∧ ∃ f : ℝ → ℝ, Measurable f ∧
      (∀ x, 0 ≤ f x) ∧ Integrable f ∧ MemLp f (p:ℝ≥0∞) volume ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  have hsum : Summable (fun n => ‖patchBandL1 μ n‖) := Summable.of_nonneg_of_le
    (fun n => norm_nonneg _) hsize
    ((summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).mul_left A)
  let h1 (n : ℕ) : MemLp (patchBandDensity μ (patchBandPiece n)) 1 volume :=
    memLp_one_iff_integrable.mpr (patchBandDensity_fourier μ (patchBandPiece n) 0).1
  have hsize' (n : ℕ) :
      (∫ x, ‖patchBandDensity μ (patchBandPiece n) x‖) ≤ A*((2:ℝ)^(-c))^n := by
    rw [← patchBandL1_norm]
    exact hsize n
  obtain ⟨p,hp,hpSum⟩ := patchBand_L1_sum_memLp_gt_one μ patchBandPiece 2 A c
    (by norm_num) hA hc patchBandPiece_outer hsize' h1 (by exact hsum.of_norm)
  let u : PatchL1 := ∑' n, patchBandL1 μ n
  have hu : MemLp (u : ℝ → ℂ) (p:ℝ≥0∞) volume := hpSum
  obtain ⟨g,hgm,hgi,hgae,hμ⟩ := patchBandL1_sum_measure μ hsum
  let f := fun x => max (g x) 0
  have hfm : Measurable f := hgm.max measurable_const
  have hfi : Integrable f := by
    apply hgi.norm.mono' hfm.aestronglyMeasurable
    filter_upwards [] with x
    dsimp [f]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hfp : MemLp f (p:ℝ≥0∞) volume := by
    apply hu.of_le hfm.aestronglyMeasurable
    filter_upwards [hgae] with x hx
    change g x = (u x).re at hx
    dsimp [f]
    rw [hx,abs_of_nonneg (le_max_right _ _)]
    exact max_le (Complex.re_le_norm _) (norm_nonneg _)
  refine ⟨p,hp,f,hfm,fun _ => le_max_right _ _,hfi,hfp,?_⟩
  rw [hμ]
  congr 1
  funext x
  dsimp [f]
  by_cases hx : 0 ≤ g x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx),ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx),ENNReal.ofReal_zero]

theorem patchBand_fixed_law_memLp
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : ℕ → Measure ℝ)
    [∀ n, IsFiniteMeasure (ν n)]
    (a b A B e γ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < e) (hγ : 0 < γ)
    (hμ : ∀ᵐ y ∂μ, y ∈ Icc a b)
    (hTV : ∀ n : ℕ, (μ.toSignedMeasure-(ν (n+1)).toSignedMeasure).totalVariation univ ≤
      ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e)))
    (hShell : ∀ n : ℕ, let R := (2:ℝ)^(n+1)
      (∫⁻ r in Icc (R/2) (2*R), ENNReal.ofReal (‖spatialMeasureFourier (ν (n+1)) r‖^2)) ≤
      ENNReal.ofReal (B*R^(-γ))) :
    ∃ p : ℝ≥0, 1 < p ∧ ∃ f : ℝ → ℝ, Measurable f ∧
      (∀ x, 0 ≤ f x) ∧ Integrable f ∧ MemLp f (p:ℝ≥0∞) volume ∧
      μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let c := min e (min (γ/2) 1)
  have hc : 0 < c := lt_min he (lt_min (by linarith) zero_lt_one)
  have hce : c ≤ e := min_le_left _ _
  have hcγ : c ≤ γ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M,hM,hsize,_,_⟩ := patchBand_fixed_l1_geometric μ ν a b A B e γ c 1
    hA hB hc hce hcγ (by simpa using hc1) hμ hTV hShell
  exact patchBand_actual_memLp_of_size μ M c hM hc hsize

end
end Falconer
