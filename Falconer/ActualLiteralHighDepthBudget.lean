import Falconer.RenUniformSubpower
import Falconer.ActualNamedDescentFrames
open Filter
open scoped Topology
namespace Falconer
noncomputable section

/-- The first cutoff is a positive fraction of the global depth.
Consequently every later original positive D parent is sufficiently
small in the fixed normalized affine chart, uniformly over the actual
descended depth a. This chooses the Ptest collar before the actual
small phase parameter e and then takes N large. -/
theorem actualLiteral_high_depth_budget (e Rloc lam:ℝ)
    (he:0<e) (hRloc:0<Rloc) (hlam:0<lam) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ a:ℕ, lam*(N:ℝ)≤a→
      ((2:ℝ)^a)⁻¹≤e ∧ ((2:ℝ)^a)⁻¹*Rloc≤e/160 := by
  let ζ := min e (e/(160*Rloc))
  have hζ : 0<ζ := lt_min he (by positivity)
  obtain ⟨N₀,H⟩ := Filter.eventually_atTop.mp
    ((renDepthRadius_rpow_tendsto_zero lam hlam).eventually (gt_mem_nhds hζ))
  refine ⟨N₀,?_⟩
  intro N hN a ha
  have hsmall : ((2:ℝ)^a)⁻¹≤renDepthRadius N^lam := by
    unfold renDepthRadius
    rw [←inv_pow,←Real.rpow_natCast ((2:ℝ)⁻¹) a,←Real.rpow_natCast ((2:ℝ)⁻¹) N,
      ←Real.rpow_mul (by norm_num : (0:ℝ)≤(2:ℝ)⁻¹)]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    nlinarith
  have hsmall' := hsmall.trans (H N hN).le
  exact ⟨hsmall'.trans (min_le_left _ _),
    (mul_le_mul_of_nonneg_right (hsmall'.trans (min_le_right _ _)) hRloc.le).trans_eq (by field_simp <;> ring)⟩

/-- No transition ever returns to a coarser depth than the actual
initial outer cutoff. -/
theorem ActualNamedStep.initial_depth_mono {A:ℕ→ℝ} {q s N c:ℕ}
    (hq:0<q) (hs:0<s) {x y:ActualDescentFrame} {k:FalconerStep}
    (h:ActualNamedStep A q s N x y k) (hx:c≤x.start) : c≤y.start :=
  hx.trans (h.depths hq hs).1
end
end Falconer
