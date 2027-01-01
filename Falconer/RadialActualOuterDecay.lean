import Falconer.RadialActualOuterGrid

/-! Reverse-fibre annular power estimate with explicit radius clipping and
constant absorption. It is in the exact forward/reverse directional-law
form needed by the actual original outer witness score. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {X P V : Type*} [MeasurableSpace X] [MeasurableSpace P]
  [PseudoMetricSpace V]

theorem radialOriginalReverse_twoCap_power
    (ν : Measure P) (hν : ν univ ≤ 1)
    (Γ : Set (X × P)) (rev : X → P → V) (z : X)
    (hΓz : MeasurableSet (Prod.mk z ⁻¹' Γ))
    (A : Set P) (v w : V)
    (N j k : ℕ) (hN : 0 < N) (hkj : k ≤ j) (hjN : j ≤ N)
    {q ε C e : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) (hC : 1 ≤ C)
    (hconst : 2*C^q ≤ ((2:ℝ)^N)^(e-ε))
    (hcap : ∀ v r, radialDepthRadius N ≤ r → r ≤ 1 →
      (ν.restrict (Prod.mk z ⁻¹' Γ)) ((rev z) ⁻¹' closedBall v r) ≤
        ENNReal.ofReal (((2:ℝ)^N)^ε*r^q))
    (hgeo : {p | (z,p) ∈ Γ} ∩ A ⊆
      (rev z) ⁻¹' (closedBall v (C*(2:ℝ)^(-((j:ℝ)-(k:ℝ)))) ∪
        closedBall w (C*(2:ℝ)^(-((j:ℝ)-(k:ℝ))))))
    (hA : MeasurableSet A) :
    (ν.restrict (Prod.mk z ⁻¹' Γ)) A ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-q*((j:ℝ)/N-(k:ℝ)/N)+e)) := by
  let R := (2:ℝ)^N
  let ρ := ν.restrict (Prod.mk z ⁻¹' Γ)
  let r := C*(2:ℝ)^(-((j:ℝ)-(k:ℝ)))
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hres : radialDepthRadius N ≤ r := by
    calc
      _ ≤ (2:ℝ)^(-((j:ℝ)-(k:ℝ))) := by
        unfold radialDepthRadius
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hj' : (j:ℝ) ≤ N := by exact_mod_cast hjN
        linarith [Nat.cast_nonneg (α:=ℝ) k]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
  have hr : 0 < r := (radialDepthRadius_pos N).trans_le hres
  have hsub : ρ A ≤ ENNReal.ofReal (2*R^ε*r^q) := by
    by_cases hr1 : r ≤ 1
    · have hA' : ρ A = ν ({p | (z,p) ∈ Γ} ∩ A) := by
        dsimp [ρ]; rw [Measure.restrict_apply hA,inter_comm]; rfl
      have hgeo' : {p | (z,p) ∈ Γ} ∩ A ⊆
          ({p | (z,p) ∈ Γ} ∩ (rev z) ⁻¹' closedBall v r) ∪
          ({p | (z,p) ∈ Γ} ∩ (rev z) ⁻¹' closedBall w r) := by
        intro p hp
        have hg := hgeo hp
        rcases hg with hg|hg
        · exact Or.inl ⟨hp.1,hg⟩
        · exact Or.inr ⟨hp.1,hg⟩
      have hball (u : V) : ν ({p | (z,p) ∈ Γ} ∩ (rev z) ⁻¹' closedBall u r) ≤
          ENNReal.ofReal (R^ε*r^q) := by
        have h := hcap u r hres hr1
        rw [Measure.restrict_apply' hΓz,inter_comm] at h
        exact h
      calc
        _ = _ := hA'
        _ ≤ ν ({p | (z,p) ∈ Γ} ∩ (rev z) ⁻¹' closedBall v r)+
            ν ({p | (z,p) ∈ Γ} ∩ (rev z) ⁻¹' closedBall w r) :=
          (measure_mono hgeo').trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (R^ε*r^q)+ENNReal.ofReal (R^ε*r^q) := add_le_add (hball v) (hball w)
        _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    · have hpow := Real.one_le_rpow (le_of_lt (lt_of_not_ge hr1)) hq
      have hpow' := Real.one_le_rpow hR hε
      exact ((measure_mono (subset_univ _)).trans ((Measure.restrict_apply_le _ _).trans hν)).trans
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hpow')]))
  apply hsub.trans
  apply ENNReal.ofReal_le_ofReal
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  calc
    _ = (2*C^q)*R^ε*(2:ℝ)^(-((j:ℝ)-(k:ℝ))*q) := by
      dsimp [r]; rw [Real.mul_rpow hC0.le (by positivity),← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      ring
    _ ≤ R^(e-ε)*R^ε*(2:ℝ)^(-((j:ℝ)-(k:ℝ))*q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hR0,sub_add_cancel]
      dsimp [R]
      rw [← Real.rpow_natCast (2:ℝ) N,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
        ← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      congr 1
      field_simp [hN0.ne']
      ring

end
end Falconer
