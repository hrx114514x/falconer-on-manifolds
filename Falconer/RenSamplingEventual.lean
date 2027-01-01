import Falconer.RenActualAdapter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The probabilistic net argument's moment is chosen once in terms
of the fixed exponent slack. All scale conditions then follow
uniformly for sufficiently fine dyadic resolution. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal

theorem renDepthRadius_inv_pow (N : ℕ) :
    (renDepthRadius N)⁻¹=(2:ℝ)^N := by
  unfold renDepthRadius
  rw [inv_pow,inv_inv]

/-- One fixed integer moment J works for both the angular and point
laws at every sufficiently large R. Cnet is a geometric-net prefactor,
D its dimension exponent. No scale-dependent moment is chosen. -/
theorem ren_eventual_sampling_slack (D Cnet C q t u : ℝ)
    (hu : 0<u) (hCnet : 0≤Cnet) (hC : 0≤C) :
    ∃ J : ℕ, ∀ᶠ R : ℝ in atTop, 1≤R ∧ (2:ℝ)*J≤R^(4*u) ∧
      ∀ a : ℝ, (a=q ∨ a=t) →
        (Cnet*R^D)*(2*((4*C)*2^a)*R^(-2*u))^J < R^(-u)/4 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((D+u)/(2*u))
  let gap := 2*u*(J:ℝ)-D-u
  have hgap : 0<gap := by
    have h := (div_lt_iff₀ (by positivity : 0<2*u)).mp hJ
    dsimp [gap]
    linarith
  let Aq := Cnet*(2*((4*C)*2^q))^J
  let At := Cnet*(2*((4*C)*2^t))^J
  refine ⟨J,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0<4*u)).eventually_ge_atTop ((2:ℝ)*J),
    (tendsto_rpow_atTop hgap).eventually_gt_atTop (4*max Aq At)] with R hR hsize hbig
  have hR0 : 0<R := by linarith
  refine ⟨hR,hsize,?_⟩
  intro a ha
  let A := Cnet*(2*((4*C)*2^a))^J
  have hA : A≤max Aq At := by
    rcases ha with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hh : 4*A<R^gap := (mul_le_mul_of_nonneg_left hA (by norm_num)).trans_lt hbig
  have hprod : (4*A)*R^(D-2*u*(J:ℝ))<R^gap*R^(D-2*u*(J:ℝ)) :=
    mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hR0 _)
  rw [← Real.rpow_add hR0,show gap+(D-2*u*(J:ℝ))=-u by dsimp [gap]; ring] at hprod
  calc
    _ = A*R^(D-2*u*(J:ℝ)) := by
      dsimp [A]
      rw [mul_pow,← Real.rpow_mul_natCast hR0.le,
        show D-2*u*(J:ℝ)=D+(-2*u)*(J:ℝ) by ring,Real.rpow_add hR0]
      ring
    _ < _ := by linarith

theorem ren_eventual_dyadic_sampling_slack (D Cnet C q t u : ℝ)
    (hu : 0<u) (hCnet : 0≤Cnet) (hC : 0≤C) :
    ∃ J N₀ : ℕ, ∀ N≥N₀,
      let Q := (renDepthRadius N)⁻¹
      (2:ℝ)*J≤Q^(4*u) ∧ ∀ a : ℝ, (a=q ∨ a=t) →
        (Cnet*Q^D)*(2*((4*C)*2^a)*Q^(-2*u))^J < Q^(-u)/4 := by
  obtain ⟨J,hJ⟩ := ren_eventual_sampling_slack D Cnet C q t u hu hCnet hC
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually hJ
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨J,N₀,?_⟩
  intro N hN
  rw [renDepthRadius_inv_pow]
  exact (hN₀ N hN).2

/-- Bounds at radii up to 1 suffice for the sampling tests that
occasionally enlarge to radius up to 2: mass≤1 and nonnegative
exponents control the larger radii trivially. -/
theorem ren_original_test_large_radius {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (hμ : μ univ≤1) {Q C u b r : ℝ}
    (hQ : 1≤Q) (hC : 1≤C) (hu : 0≤u) (hb : 0≤b) (hr : 1≤r)
    (S : Set X) :
    μ S≤ENNReal.ofReal (C*Q^u*r^b) := by
  have hp := Real.one_le_rpow hQ hu
  have hq := Real.one_le_rpow hr hb
  have hOne : 1≤C*Q^u*r^b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hp) hq
  exact (measure_mono (subset_univ _)).trans (hμ.trans
    (by simpa using ENNReal.ofReal_le_ofReal hOne))

end
end Falconer
