import Falconer.ActualShellCellKernel
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace BigOperators Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem shellCellFrame_measurable (p : ℝ×ℝ×E×E) : Measurable (shellCellFrame p) := by
  have h : shellCellFrame p = fun z : E×E =>
    shellRescaledFrame (p.1,p.2.1,p.2.2.1,p.2.2.2,z.1,z.2) := by
    funext z
    unfold shellCellFrame
    rw [shellPairInput_embedding]
  rw [h]
  unfold shellRescaledFrame shellLocalDiff radialNormalize
  fun_prop

theorem shellCell_stationary_symbol_measurable
    (p : ℝ×ℝ×E×E) (w₀ : FixedFrameMorseParameter E→E) (hw : Measurable w₀)
    (a₁ a₂ : E×E→ℂ) (ha₁ : Measurable a₁) (ha₂ : Measurable a₂) :
    Measurable (fun z : E×E => a₁ (z.1,w₀ (shellCellFrame p z))*star (a₂ (z.2,w₀ (shellCellFrame p z)))) := by
  have h := hw.comp (shellCellFrame_measurable p)
  exact (ha₁.comp (measurable_fst.prodMk h)).mul
    (Complex.continuous_conj.measurable.comp (ha₂.comp (measurable_snd.prodMk h)))

theorem shellCell_angularMask_measurable {N : ℕ} (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (a : E×E→ℂ) (ha : Measurable a) (i : Fin N) :
    Measurable (shellCellAngularMask e T a i) :=
  ha.comp (measurable_fst.prodMk ((gnomonicChart_contDiff (e i) (T i)).continuous.measurable.comp measurable_snd))

theorem shellCell_phase_measurable {N : ℕ} (p : ℝ×ℝ×E×E) (Φ : E×E→ℝ) (hΦ : Measurable Φ)
    (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E) (i : Fin N) :
    Measurable (shellCellPhase₁ p Φ e T i) ∧ Measurable (shellCellPhase₂ p Φ e T i) := by
  have hchart := (gnomonicChart_contDiff (e i) (T i)).continuous.measurable
  constructor
  · unfold shellCellPhase₁ realPhaseExp
    fun_prop
  · unfold shellCellPhase₂ realPhaseExp
    fun_prop

theorem shellCell_phase_borel_extension
    (Φ : E×E→ℝ) {O R : Set E} (hO : IsOpen O) (hR : IsOpen R)
    (hΦ : ContinuousOn Φ (O×ˢR)) :
    ∃ Φ' : E×E→ℝ, Measurable Φ' ∧ EqOn Φ' Φ (O×ˢR) := by
  classical
  exact ⟨(O×ˢR).piecewise Φ (fun _ => 0),
    hΦ.measurable_piecewise continuousOn_const (hO.prod hR).measurableSet,
    fun z hz => piecewise_eq_of_mem _ _ _ hz⟩

/-- Extend the actual distance formula measurably, preserving it on
the compact separated parameter family. -/
theorem shellCell_distance_borel_extension
    (p : ℝ×ℝ×E×E) {C : Set (FixedFrameMorseParameter E)}
    (hC : IsCompact C) (h : FixedFrameMorseParameter E→ℝ)
    (hh : ContinuousOn h C) :
    ∃ D : E×E→ℝ, Measurable D ∧
      ∀ z, shellCellFrame p z∈C →
        D z = (shellCellFrame p z).1*|(shellCellFrame p z).2.2.1| * h (shellCellFrame p z) := by
  classical
  let H := C.piecewise h (fun _ => 0)
  have hH : Measurable H := hh.measurable_piecewise continuousOn_const hC.measurableSet
  refine ⟨fun z => (shellCellFrame p z).1*|(shellCellFrame p z).2.2.1| * H (shellCellFrame p z), ?_,?_⟩
  · have hm := shellCellFrame_measurable p
    exact ((hm.fst.mul hm.snd.snd.fst.abs).mul (hH.comp hm))
  · intro z hz
    simp [H,hz]

/-- The actual normalized inverse remainder is exactly the quotient of
the assembled main by its Gaussian leading factor, rather than an
artificial error variable. -/
theorem shellCellMain_div_gaussian {N : ℕ} (p : ℝ×ℝ×E×E) (D : E×E→ℝ)
    (Ψ : ℝ×(E×E)→ℝ) (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (A : Fin N→FixedFrameMorseParameter E×V→ℝ)
    (S : Fin N→ℕ→Finset (ZoomInverseWord V))
    (g : Fin N→ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (a₁ a₂ : E×E→ℂ) (j : ℕ) (r : ℝ) (z : E×E) :
    let q := shellCellFrame p z
    shellCellMain p D Ψ e T A S g a₁ a₂ j r z / zoomInverseG (Module.finrank ℝ V) (r*D z) =
      ∑ i : Fin N, ∑ t ∈ Finset.range j,
        (((r*D z)⁻¹:ℝ):ℂ)^t *
          (zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) q
            (fun w => a₁ (z.1,w)*star (a₂ (z.2,w))) (r*(q.1*q.2.2.1)) t /
            zoomInverseG (Module.finrank ℝ V) (r*D z)) := by
  dsimp [shellCellMain]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  ring

end
end Falconer
