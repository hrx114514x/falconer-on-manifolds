import Falconer.PlateAmbientRadialEndpoint
import Falconer.RadialPlateStartingCap

/-! The finite coarse rank-one plate law supplies a uniform strictly
positive initial cap exponent at every finite resolution, including
the critical planar case. It is not replaced by a bound only on the
limiting relation. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem radial_rankOne_plate_starting_cap_depth
    (ν : Measure X) (hν : ν univ ≤ 1) (f : X → V) (A : Set X)
    (hunit : ∀ y ∈ A, ‖f y‖ = 1) (N : ℕ)
    {C ζ q : ℝ} (hC : 0 ≤ C) (hζ : 0 ≤ ζ) (hq : q ≤ ζ)
    (hband : ∀ H : Submodule ℝ V, Module.finrank ℝ H = 1 →
      ∀ u, radialDepthRadius N ≤ u → u ≤ 1 →
      ν (A ∩ {y | ‖Hᗮ.orthogonalProjection (f y)‖ ≤ u}) ≤ ENNReal.ofReal (C*u^ζ))
    (w : V) {r : ℝ} (hrmin : radialDepthRadius N ≤ r) (hr1 : r ≤ 1) :
    ν (A ∩ f ⁻¹' closedBall w r) ≤ ENNReal.ofReal (max 1 C*(2:ℝ)^ζ*r^q) := by
  classical
  have hr := (radialDepthRadius_pos N).trans_le hrmin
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
        ν B ≤ ENNReal.ofReal (C*(2*r)^ζ) := (measure_mono hsub).trans (hband H hH _ (hrmin.trans (by linarith [hr.le])) hsmall)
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


namespace FrostmanCube
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

theorem PlateAmbientFamily.rankOne_initial_cap
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E × E → E) (R : Set (E × E)) (omegaVal b : ℝ)
    (P : PlateAmbientFamily C D coord μ ν Log R 1 omegaVal b)
    (hζ : 0 ≤ omegaVal*b)
    (hunit : ∀ N p, p ∈ P.ΓN N → Log p ≠ 0 ∧ Log (p.2,p.1) ≠ 0)
    (q : ℝ) (hq : q ≤ omegaVal*b) :
    ∀ N p r, radialDepthRadius N ≤ r → r ≤ 1 →
      radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log)
        (P.ΓN N) p r ≤ ENNReal.ofReal (max 1 P.cap_const*(2:ℝ)^(omegaVal*b)*r^q) := by
  intro N p r hr hr1
  cases p with
  | inl p =>
    obtain ⟨x,w⟩ := p
    exact radial_rankOne_plate_starting_cap_depth ν (by simp) (radialLogDirection Log x)
      {y | (x,y) ∈ P.ΓN N} (fun y hy => radialLogDirection_norm Log x y (hunit N (x,y) hy).1)
      N P.cap_const_pos.le hζ hq
      (fun H hH u hu hu1 => (P.cap N u hu hu1).1 x ⟨H,hH⟩) w hr hr1
  | inr p =>
    obtain ⟨y,w⟩ := p
    exact radial_rankOne_plate_starting_cap_depth μ (by simp) (radialLogDirection Log y)
      {x | (x,y) ∈ P.ΓN N} (fun x hx => radialLogDirection_norm Log y x (hunit N (x,y) hx).2)
      N P.cap_const_pos.le hζ hq
      (fun H hH u hu hu1 => (P.cap N u hu hu1).2 y ⟨H,hH⟩) w hr hr1

end FrostmanCube
end
end Falconer
