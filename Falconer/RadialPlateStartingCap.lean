import Falconer.RadialActualBootstrap
import Falconer.PlateActualGridBand
import Falconer.RadialLogStartingCap

/-! At and below the critical exponent in dimension two, the rank-one
plate power estimate supplies the strictly positive starting angular
cap exponent even when the trivial Frostman exponent s−1 is nonpositive.
The argument uses a line through one actual hit, and no normalized
conditional measure. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem radial_rankOne_plate_starting_cap
    (ν : Measure X) (hν : ν univ ≤ 1) (f : X → V) (A : Set X)
    (hunit : ∀ y ∈ A, ‖f y‖ = 1)
    {C ζ q : ℝ} (hC : 0 ≤ C) (hζ : 0 ≤ ζ) (hq : q ≤ ζ)
    (hband : ∀ H : Submodule ℝ V, Module.finrank ℝ H = 1 →
      ∀ u, 0 < u → u ≤ 1 →
      ν (A ∩ {y | ‖Hᗮ.orthogonalProjection (f y)‖ ≤ u}) ≤ ENNReal.ofReal (C*u^ζ))
    (w : V) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ν (A ∩ f ⁻¹' closedBall w r) ≤ ENNReal.ofReal (max 1 C*(2:ℝ)^ζ*r^q) := by
  classical
  let B := A ∩ f ⁻¹' closedBall w r
  by_cases hb : B.Nonempty
  · obtain ⟨z,hz⟩ := hb
    let H : Submodule ℝ V := ℝ ∙ f z
    have hf0 : f z ≠ 0 := by
      intro h
      have hh := hunit z hz.1
      simp [h] at hh
    have hH : Module.finrank ℝ H = 1 := finrank_span_singleton hf0
    have hsub : B ⊆ A ∩ {y | ‖Hᗮ.orthogonalProjection (f y)‖ ≤ 2*r} := by
      intro y hy
      have hz0 : Hᗮ.orthogonalProjection (f z) = 0 :=
        Submodule.orthogonalProjection_orthogonalComplement_singleton_eq_zero (f z)
      refine ⟨hy.1,?_⟩
      change ‖Hᗮ.orthogonalProjection (f y)‖ ≤ 2*r
      have hd : ‖f y-f z‖ ≤ 2*r := by
        rw [← dist_eq_norm]
        calc
          _ ≤ dist (f y) w+dist w (f z) := dist_triangle _ _ _
          _ ≤ r+r := add_le_add hy.2 (by rw [dist_comm]; exact hz.2)
          _ = _ := by ring
      have hproj : ‖Hᗮ.orthogonalProjection (f y-f z)‖ ≤ ‖f y-f z‖ :=
        (ContinuousLinearMap.le_opNorm Hᗮ.orthogonalProjection (f y-f z)).trans (by
          simpa using mul_le_mul_of_nonneg_right (Submodule.orthogonalProjection_norm_le Hᗮ) (norm_nonneg (f y-f z)))
      rw [map_sub,hz0,sub_zero] at hproj
      exact hproj.trans hd
    have hpow : r^ζ ≤ r^q := Real.rpow_le_rpow_of_exponent_ge hr hr1 hq
    by_cases hsmall : 2*r ≤ 1
    · calc
        ν B ≤ ENNReal.ofReal (C*(2*r)^ζ) := (measure_mono hsub).trans (hband H hH _ (by positivity) hsmall)
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            hpow (by positivity) (by positivity)
    · have hbig : 1 ≤ (2*r)^ζ := Real.one_le_rpow (le_of_lt (lt_of_not_ge hsmall)) hζ
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at hbig
      have hpow' := hbig.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2:ℝ)^ζ))
      exact ((measure_mono (subset_univ _)).trans hν).trans (by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hpow')
  · have hB : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hb
    change ν B ≤ _
    simp [hB]

/-- Both original pin tests acquire the starting s₀ power from their
actual rank-one plate caps. No assumption about the ambient dimension
is needed in the covering argument itself. -/
theorem radialOriginalPinTest_start_from_plate
    {Y : Type*} [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : X → Y → V) (π' : Y → X → V) (Γ : Set (X × Y))
    (hunit : ∀ p ∈ Γ, ‖π p.1 p.2‖ = 1 ∧ ‖π' p.2 p.1‖ = 1)
    {C ζ q : ℝ} (hC : 0 ≤ C) (hζ : 0 ≤ ζ) (hq : q ≤ ζ)
    (hplate : ∀ H : Submodule ℝ V, Module.finrank ℝ H = 1 →
      ∀ r, 0 < r → r ≤ 1 →
        (∀ x, ν ({y | (x,y) ∈ Γ} ∩ {y | ‖Hᗮ.orthogonalProjection (π x y)‖ ≤ r}) ≤
          ENNReal.ofReal (C*r^ζ)) ∧
        (∀ y, μ ({x | (x,y) ∈ Γ} ∩ {x | ‖Hᗮ.orthogonalProjection (π' y x)‖ ≤ r}) ≤
          ENNReal.ofReal (C*r^ζ))) :
    ∀ p r, 0 < r → r ≤ 1 →
      radialOriginalPinTest μ ν π π' Γ p r ≤ ENNReal.ofReal (max 1 C*(2:ℝ)^ζ*r^q) := by
  intro p r hr hr1
  cases p with
  | inl p =>
    obtain ⟨x,w⟩ := p
    exact radial_rankOne_plate_starting_cap ν (by simp) (π x) {y | (x,y) ∈ Γ}
      (fun y hy => (hunit (x,y) hy).1) hC hζ hq
      (fun H hH u hu hu1 => (hplate H hH u hu hu1).1 x) w hr hr1
  | inr p =>
    obtain ⟨y,w⟩ := p
    exact radial_rankOne_plate_starting_cap μ (by simp) (π' y) {x | (x,y) ∈ Γ}
      (fun x hx => (hunit (x,y) hx).2) hC hζ hq
      (fun H hH u hu hu1 => (hplate H hH u hu hu1).2 y) w hr hr1

end
end Falconer
