import Falconer.RenSamplingEventual

/-! Uniform original-law sampling: for fixed geometric bounds and
positive exponent slack the actual direction/point draws exist at
every sufficiently fine scale with no residual probability constants
or independently assumed successful draw. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [FiniteDimensional ℝ E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

/-- A single uniform N₀ works for all original laws, finite grid
lists, and radii with the displayed common prefactors. Bounds up to
radius one suffice. -/
theorem ren_uniform_original_draw
    (μE : Measure E) [μE.IsAddHaarMeasure]
    (μP : Measure (E →L[ℝ] E)) [μP.IsAddHaarMeasure]
    (R q t κ u C : ℝ) (hR : 0≤R) (hq : 0≤q) (ht : 0≤t)
    (hκ : 0≤κ) (hκq : κ≤q) (hu : 0<u) (hC : 1≤C) :
    ∃ N₀ : ℕ, ∀ N≥N₀,
      ∀ (α σ : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure σ],
      ∀ (hα : α univ≤1) (hσ : σ univ≤1)
        (G : Finset E) (m M : ℕ) (width : ℝ),
      σ (sphere (0:E) 1)ᶜ=0 → α (closedBall (0:E) R)ᶜ=0 →
      (ENNReal.ofReal (((renDepthRadius N)⁻¹)^(-u)) ≤
        σ (renBadDirections α G m width (ENNReal.ofReal (((renDepthRadius N)⁻¹)^(-u)))) ) →
      (∀ tag ∈ ({1,2}:Finset (Fin 3)), ∀ r : ℝ,
        renDepthRadius N≤r → r≤1 → ∀ B : Set E, renRawTest R M tag r B →
        σ B≤ENNReal.ofReal (C*((renDepthRadius N)⁻¹)^u*r^(if tag=1 then q else κ))) →
      (∀ r : ℝ, renDepthRadius N≤r → r≤1 → ∀ B : Set E, renRawTest R M 0 r B →
        α B≤ENNReal.ofReal (C*((renDepthRadius N)⁻¹)^u*r^t)) →
      let Q := (renDepthRadius N)⁻¹
      let c := Q^(-u)
      let n := ⌈Q^q⌉₊
      let p := ⌈Q^t⌉₊
      let B := renBadDirections α G m width (ENNReal.ofReal c)
      let rel := renBadSelectedRelation α G m width (ENNReal.ofReal c)
      ∃ l : Fin n → E, ∃ x : Fin p → E,
        (∀ i, l i ∈ B ∩ sphere (0:E) 1) ∧
        l ∉ renNetBad R M N ({1,2}:Finset (Fin 3)) (fun tag => if tag=1 then q else κ)
          (2*Q^(4*u)*n) ∧
        ENNReal.ofReal (c/4) ≤ α (renRichRegion rel l c) ∧
        (∀ j, x j ∈ renRichRegion rel l c ∩ closedBall (0:E) R) ∧
        x ∉ renNetBad R M N ({0}:Finset (Fin 3)) (fun _ => t) (2*Q^(4*u)*p) := by
  classical
  let d := Module.finrank ℝ E
  let p := Module.finrank ℝ (E →L[ℝ] E)
  let Cnet : ℝ := 3*((2*R+1)^d+3^d+3^p)
  let D : ℝ := (max d p+1:ℕ)
  obtain ⟨J,N₀,hJN⟩ := ren_eventual_dyadic_sampling_slack D Cnet C q t u hu
    (by dsimp [Cnet]; positivity) (by linarith)
  refine ⟨N₀,?_⟩
  intro N hN α σ instα instσ hα hσ G m M width hσunit hαball hbad hσtest hαtest
  let Q := (renDepthRadius N)⁻¹
  have hQ : 1≤Q := by
    rw [show Q=(2:ℝ)^N from renDepthRadius_inv_pow N]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨hJ,hslack⟩ := hJN N hN
  have htags (tag : Fin 3) (_ : tag∈({1,2}:Finset (Fin 3))) :
      0≤(if tag=1 then q else κ) ∧ (if tag=1 then q else κ)≤q := by
    by_cases he : tag=1 <;> simp [he,hq,hκ,hκq]
  apply ren_actual_all_radius_two_draw μE μP α σ hα G m M N width R q t u C
    hR hq ht hu.le (by linarith) hσunit hαball
    (fun tag => if tag=1 then q else κ) htags J hJ hbad
  · intro tag htag r hr hr2 B hB
    by_cases h : r≤1
    · exact hσtest tag htag r hr h B hB
    · exact ren_original_test_large_radius σ hσ hQ hC hu.le (htags tag htag).1
        (le_of_not_ge h) B
  · intro r hr hr2 B hB
    by_cases h : r≤1
    · exact hαtest r hr h B hB
    · exact ren_original_test_large_radius α hα hQ hC hu.le ht (le_of_not_ge h) B
  · exact hslack

end
end Falconer
