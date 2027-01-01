import Falconer.SmoothPatchPrepared
import Falconer.RadialActualBootstrap

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Half-radius tests from the retained relation control every radius
down to 2⁻ᴺ. Coarse radii use probability one. -/
theorem smoothPatch_retained_finite_all_radius
    (μ : Measure E) [IsProbabilityMeasure μ] (π : E × E → E)
    (A B : Set E) (R S σ : ℝ) (hR : 1 ≤ R) (hS : 0 ≤ S) (hσ : 0 ≤ σ)
    (N : ℕ) (r : ℝ) (hr : radialDepthRadius N ≤ r) (hr1 : r ≤ 1) (y v : E) :
    μ {x | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧ dist (π (y,x)) v ≤ r} ≤
      ENNReal.ofReal ((4:ℝ)^S*R^(σ/2)*r^S) := by
  have hrp : 0 < r := (radialDepthRadius_pos N).trans_le hr
  by_cases hh : r ≤ 1/2
  · have hN : 1 ≤ N := by
      by_contra! h
      have he : N = 0 := by omega
      subst N
      simp [radialDepthRadius] at hr
      linarith
    obtain ⟨k,hk,hkr,hk2⟩ := radial_find_enlarged_depth (m := 1) (n := N) hN
      (r := r) hr (by norm_num; exact hh)
    obtain ⟨hk1,hkN⟩ := Finset.mem_Icc.mp hk
    let j := k-1
    have hj : j ∈ Finset.range N := Finset.mem_range.mpr (by dsimp [j]; omega)
    have he : j+1 = k := by dsimp [j]; omega
    have hhalf : ((2:ℝ)^(-(j:ℝ)))/2 = (2:ℝ)^(-(k:ℝ)) := by
      rw [radial_dyadic_depth_succ j,he]
      ring
    have hbound : (2:ℝ)^(-(j:ℝ)) ≤ 4*r := by linarith
    refine (measure_mono (show _ ⊆ {x | (x,y) ∈ smoothPatchRetained μ π A B R S σ N ∧
      dist (π (y,x)) v ≤ ((2:ℝ)^(-(j:ℝ)))/2} from fun x hx => ⟨hx.1,hx.2.trans (hhalf.symm ▸ hkr)⟩)).trans ?_
    apply (smoothPatch_retained_cap μ π A B R S σ N j hj y v).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ R^(σ/2)*(4*r)^S := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbound hS) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hrp.le]; ring
  · apply (measure_mono (subset_univ _)).trans
    rw [measure_univ,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h₁ : 1 ≤ (4*r)^S := Real.one_le_rpow (by linarith) hS
    have h₂ : 1 ≤ R^(σ/2) := Real.one_le_rpow hR (by positivity)
    rw [show (4:ℝ)^S*R^(σ/2)*r^S = (4*r)^S*R^(σ/2) by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hrp.le]; ring]
    exact one_le_mul_of_one_le_of_one_le h₁ h₂

/-- Prepared two-sided actual metric-normalized direction data hit the
exact finite cap test used by the analytic stage, including all
real radii. A constant full product rectangle has no approximation loss. -/
theorem smoothPatch_actual_metric_available
    (G : E → E →L[ℝ] E) (Log : E × E → E) (V : Set (E × E))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0)
    (h₁ : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ V)
    (h₂ : ∀ x ∈ A, ∀ y ∈ B, (y,x) ∈ V)
    (hsep : Disjoint A B)
    (hπ : Measurable (smoothPatchBorelDirection G Log V))
    (s t S Kx Ky L C : ℝ) (hS : 0 ≤ S) (hSt : S < t) (hst : t < s)
    (hKx : 0 ≤ Kx) (hKy : 0 ≤ Ky) (hL : 0 < L) (hC : 0 < C)
    (hFx : ∀ x : E, ∀ a : ℝ, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (Kx*a^t))
    (hFy : ∀ y : E, ∀ a : ℝ, 0 < a → ν (closedBall y a) ≤ ENNReal.ofReal (Ky*a^s))
    (hInv : ∀ x ∈ A, ∀ y ∈ B, ∀ w ∈ B, dist y w ≤ L *
      dist (smoothPatchMetricDirection G Log (x,y)) (smoothPatchMetricDirection G Log (x,w)))
    (hcap : ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ B, x ≠ z → ∀ r ≥ 0,
      ‖smoothPatchMetricDirection G Log (y,x) - smoothPatchMetricDirection G Log (y,z)‖ ≤ r →
      ‖smoothPatchMetricDirection G Log (x,z) - smoothPatchMetricDirection G Log (x,y)‖ ≤ C*r/dist x z ∨
      ‖smoothPatchMetricDirection G Log (x,z) - (-smoothPatchMetricDirection G Log (x,y))‖ ≤ C*r/dist x z) :
    radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν
      (fun x y => smoothPatchBorelDirection G Log V (x,y))
      (fun y x => smoothPatchBorelDirection G Log V (y,x))) (A ×ˢ B) S := by
  intro σ hσ
  let π := smoothPatchBorelDirection G Log V
  let D := (max 1 (2*Ky*(2*L*C)^s))*Kx*(2:ℝ)^t/(1-(2:ℝ)^(t-s))
  let D' := D/(1-(2:ℝ)^(-(t-S)))
  have hD : 0 ≤ D := by
    dsimp [D]
    have hd : 0 < 1-(2:ℝ)^(t-s) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hst))
    positivity
  have hD' : 0 ≤ D' := by
    dsimp [D']
    have hd : 0 < 1-(2:ℝ)^(-(t-S)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (sub_pos.mpr hSt)))
    positivity
  let K := max ((4:ℝ)^S) (Ky*(2*L)^s)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let ρ := ENNReal.ofReal ((2:ℝ)^(-σ/2))
  have hρ : ρ < 1 := by
    unfold ρ
    rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (Real.log K/((σ/2)*Real.log 2))
  have hlogpos : 0 < (σ/2)*Real.log 2 := mul_pos (half_pos hσ) (Real.log_pos (by norm_num))
  refine ⟨ENNReal.ofReal D',ρ,N₀,ENNReal.ofReal_lt_top,hρ,?_⟩
  intro N hN
  let R : ℝ := 2^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  let Γ := smoothPatchRetained μ π A B R S σ N
  obtain ⟨hΓm,hΓloss,hforward,hback⟩ := smoothPatch_actual_prepared
    G Log V μ ν A B hA hB hμ hν h₁ h₂ hsep hπ s t S σ R Kx Ky L C
    (hS.trans hSt.le) hst hSt (zero_lt_one.trans_le hR) hKx hKy hL hC hFx hFy hInv hcap N
  refine ⟨Γ,hΓm,fun p hp => hp.1,?_,?_⟩
  · refine (measure_mono (show (A ×ˢ B) \ Γ ⊆ Γᶜ from fun _ hp => hp.2)).trans (hΓloss.trans_eq ?_)
    change ENNReal.ofReal (D*R^(-σ/2)/(1-(2:ℝ)^(-(t-S)))) = ENNReal.ofReal D' * ρ^N
    rw [← ENNReal.ofReal_pow (by positivity) N,← ENNReal.ofReal_mul hD']
    congr 1
    change D*R^(-σ/2)/(1-(2:ℝ)^(-(t-S))) = D/(1-(2:ℝ)^(-(t-S)))*((2:ℝ)^(-σ/2))^N
    have he : R^(-σ/2) = ((2:ℝ)^(-σ/2))^N := by
      rw [show R = (2:ℝ)^N from rfl,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1; ring
    rw [he]
    ring
  · intro p r hr hr1
    have hrp := (radialDepthRadius_pos N).trans_le hr
    have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
    have hKbudget : K ≤ (2:ℝ)^((σ/2)*N) := by
      have hlog := (div_lt_iff₀ hlogpos).mp (hN₀.trans_le hN')
      rw [← Real.exp_log hK,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpower : R^(σ/2) = (2:ℝ)^((σ/2)*N) := by
      rw [show R = (2:ℝ)^N from rfl,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      congr 1; ring
    have hKfinal : K*R^(σ/2)*r^S ≤ (2:ℝ)^(σ*N)*r^S := by
      rw [hpower]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (mul_le_mul_of_nonneg_right hKbudget (by positivity)).trans_eq ?_
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      congr 1; ring
    cases p with
    | inl p =>
      obtain ⟨x,v⟩ := p
      change ν {y | (x,y) ∈ Γ ∧ dist (π (x,y)) v ≤ r} ≤ _
      refine (hforward x v r hrp.le).trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans ?_ hKfinal
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*L) hrp.le,←mul_assoc]
      calc
        _ ≤ (Ky*(2*L)^s)*r^S := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hrp hr1 (hSt.le.trans hst.le)) (by positivity)
        _ ≤ K*r^S := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ _ := by have hh := Real.one_le_rpow hR (by linarith : 0 ≤ σ/2)
                    have hk := mul_le_mul_of_nonneg_left hh hK.le
                    rw [mul_one] at hk
                    exact mul_le_mul_of_nonneg_right hk (by positivity)
    | inr p =>
      obtain ⟨y,v⟩ := p
      change μ {x | (x,y) ∈ Γ ∧ dist (π (y,x)) v ≤ r} ≤ _
      apply (smoothPatch_retained_finite_all_radius μ π A B R S σ hR hS hσ.le N r hr hr1 y v).trans
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (by positivity)).trans hKfinal

end Falconer
