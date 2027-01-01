import Falconer.GnomonicCapCoordinates

/-! On a fixed positive frame patch the actual critical points are the
unique positive chart root and its antipode; no global argmax derivative
or compact parameter space of varying frames is needed. -/
open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff
namespace Falconer

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The pure covering/uniqueness step. A displacement cap may move inside
the fixed chart. Both signs use the same positive-chart zero test. -/
theorem angularCritical_exact_two_of_fixedCap
    (G : E → E) (e θ : E) (T : V →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (honto : ∀ v, ⟪e,v⟫_ℝ = 0 → ∃ u, T u = v)
    (F : V → ℝ) {b : V} {r ρ : ℝ}
    (hb : b ∈ ball (0 : V) r)
    (hρe : ρ + ‖θ-e‖ ≤ 1/2) (hsmall : (8/7 : ℝ) * (ρ + ‖θ-e‖) < r)
    (hlocal : ∀ w, ‖w‖ = 1 → G w = 0 → ‖w-θ‖ ≤ ρ ∨ ‖w+θ‖ ≤ ρ)
    (heven : ∀ w, ‖w‖ = 1 → G (-w) = G w)
    (hcoord : ∀ u ∈ ball (0 : V) r, G (gnomonicChart e T u) = 0 ↔ fderiv ℝ F u = 0)
    (huniq : ∀ u ∈ ball (0 : V) r, fderiv ℝ F u = 0 ↔ u = b) :
    ∀ w, ‖w‖ = 1 → (G w = 0 ↔ w = gnomonicChart e T b ∨ w = -gnomonicChart e T b) := by
  have hpos (w : E) (hw : ‖w‖ = 1) (hwc : ‖w-θ‖ ≤ ρ) (hz : G w = 0) :
      w = gnomonicChart e T b := by
    have hwe : ‖w-e‖ ≤ ρ + ‖θ-e‖ := by
      calc
        ‖w-e‖ = ‖(w-θ)+(θ-e)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w-θ‖+‖θ-e‖ := norm_add_le _ _
        _ ≤ ρ+‖θ-e‖ := add_le_add_right hwc _
    obtain ⟨u,hu,hub⟩ := exists_gnomonicCoord_of_chord e T he ho honto hw hρe hwe
    have huB : u ∈ ball (0 : V) r := by rw [mem_ball,dist_zero_right]; exact hub.trans_lt hsmall
    have heq := (huniq u huB).mp ((hcoord u huB).mp (hu.symm ▸ hz))
    simpa only [heq] using hu.symm
  have hb0 : G (gnomonicChart e T b) = 0 := (hcoord b hb).mpr ((huniq b hb).mpr rfl)
  intro w hw
  constructor
  · intro hw0
    rcases hlocal w hw hw0 with h | h
    · exact Or.inl (hpos w hw h hw0)
    · have hm : ‖-w - θ‖ ≤ ρ := by rwa [show -w - θ = -(w+θ) by abel,norm_neg]
      have hm0 := (heven w hw).trans hw0
      have heq := hpos (-w) (by simpa only [norm_neg] using hw) hm hm0
      exact Or.inr (by simpa only [neg_neg] using congrArg Neg.neg heq)
  · rintro (rfl | rfl)
    · exact hb0
    · exact (heven _ (norm_gnomonicChart e T he ho b)).trans hb0

/-- Frames on an overlap select the same positive root: an odd phase takes
opposite values at the two roots. This argument also covers collision
parameters when the blown-up (not zero raw) phase is used. -/
theorem positive_critical_roots_agree {f : E → ℝ} {G : E → E} {q q' : E}
    (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1)
    (hodd : ∀ w, ‖w‖ = 1 → f (-w) = -f w)
    (hcrit : ∀ w, ‖w‖ = 1 → (G w = 0 ↔ w = q ∨ w = -q))
    (hzero : G q' = 0) (hpos : 0 < f q) (hpos' : 0 < f q') :
    q' = q := by
  rcases (hcrit q' hq').mp hzero with h | h
  · exact h
  · rw [h,hodd q hq] at hpos'
    linarith

/-- Finite chart-local positive root selections with the same ambient
classification glue pointwise. The selection has no frame dependence. -/
theorem positive_stationary_graph_overlap {P : Type*} {F : P → E → ℝ} {G : P → E → E}
    {A B : Set P} {w u : P → E}
    (hA : ∀ p ∈ A, ‖w p‖ = 1 ∧ 0 < F p (w p) ∧
      ∀ z, ‖z‖ = 1 → (G p z = 0 ↔ z = w p ∨ z = -(w p)))
    (hB : ∀ p ∈ B, ‖u p‖ = 1 ∧ 0 < F p (u p) ∧ G p (u p) = 0)
    (hodd : ∀ p ∈ A ∩ B, ∀ z, ‖z‖ = 1 → F p (-z) = -F p z) :
    EqOn u w (A ∩ B) := by
  intro p hp
  exact positive_critical_roots_agree (hA p hp.1).1 (hB p hp.2).1 (hodd p hp)
    (hA p hp.1).2.2 (hB p hp.2).2.2 (hA p hp.1).2.1 (hB p hp.2).2.1

end Falconer
