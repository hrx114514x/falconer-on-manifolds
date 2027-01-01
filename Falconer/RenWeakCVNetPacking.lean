import Falconer.RenPlaneNets
import Falconer.RenGramVolume
import Falconer.RenBasisGeom

namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- True spherical net, with unit representatives and polynomial cardinal. -/
theorem renWeakCV_direction_net (μ : Measure E) [μ.IsAddHaarMeasure]
    {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (sphere (0:E) 1),
      (S.card : ℝ) ≤ (2/η+1)^Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ S, ‖x-(y:E)‖ ≤ η := by
  have hA : sphere (0:E) 1 ⊆ closedBall 0 1 := fun x hx =>
    mem_closedBall.mpr (mem_sphere.mp hx).le
  obtain ⟨S,hS,hn⟩ := ren_bounded_test_net μ _ 1 η zero_le_one hη hA
  refine ⟨S,by simpa using hS,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hn ⟨x,by simpa [mem_sphere,dist_zero_right] using hx⟩
  exact ⟨y,hy,by change dist x (y:E) ≤ η at he; simpa [dist_eq_norm] using he⟩

/-- Squared Gram lower bound survives grouping in a sufficiently fine
direction net; the fixed power loss is harmless in the nonendpoint proof. -/
theorem renWeakCV_net_gram {m : ℕ} (v w : Fin m → E)
    {Δ η : ℝ} (hη : 0 ≤ η)
    (hv : ∀ i, ‖v i‖=1) (hw : ∀ i, ‖w i‖=1)
    (hclose : ∀ i, ‖v i-w i‖ ≤ η)
    (hGram : Δ ≤ (renGram v).det)
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*η) ≤ Δ/2) :
    Δ/2 ≤ (renGram w).det := by
  have H := renGram_det_unit_difference v w η hη
    (fun i => (hv i).le) (fun i => (hw i).le) hclose
  have H' := (le_abs_self ((renGram v).det-(renGram w).det)).trans (H.trans hsmall)
  linarith

/-- A bounded forward frame ensures each transformed cube contains
only polynomially many of the original separated centers. This uses
an actual preimage ball, not a separation hypothesis on new labels. -/
theorem renWeakCV_transformed_cell_packing (μ : Measure E) [μ.IsAddHaarMeasure]
    {d : ℕ} (F : (Fin d → ℝ) →L[ℝ] E)
    (P : Finset E) (y : E → (Fin d → ℝ))
    (z : Fin d → ℝ) {C w δ : ℝ}
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hF : ‖F‖ ≤ C)
    (hback : ∀ p ∈ P, F (y p)=p)
    (hcell : ∀ p ∈ P, ∀ i, |y p i-z i| ≤ w)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ dist p q) :
    (P.card : ℝ) ≤ (2*(C*w)/δ+1)^Module.finrank ℝ E := by
  apply card_separated_centers_in_ball μ P id (isometry_id) (F z)
    (mul_nonneg hC hw) hδ ?_ hsep
  intro p hp
  change dist p (F z) ≤ C*w
  rw [← hback p hp,dist_eq_norm,← map_sub]
  have hy : ‖y p-z‖ ≤ w := by
    apply (pi_norm_le_iff_of_nonneg hw).mpr
    intro i
    simpa [Real.norm_eq_abs] using hcell p hp i
  exact (F.le_opNorm _).trans (mul_le_mul hF hy (norm_nonneg _) hC)

end
end Falconer
