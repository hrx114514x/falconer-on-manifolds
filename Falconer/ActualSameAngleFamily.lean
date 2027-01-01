import Falconer.SmoothPatchSameAngleBothPins
import Falconer.RadialFamilyBootstrap
open Set Metric MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace Topology
namespace Falconer
variable {E : Type} [PseudoMetricSpace E] [MeasurableSpace E]
theorem smoothPatch_radialAvailableFamily_two_direction_transfer
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Set (E × E)) (Fam : ℕ→Set (E×E)) (hFam : ∀ N,Fam N⊆Γ) (π π' ρ ρ' : E → E → E)
    (S K : ℝ) (hS : 0 ≤ S) (hK : 1 ≤ K)
    (h₁ : ∀ x y z, (x,y) ∈ Γ → (x,z) ∈ Γ →
      dist (π x y) (π x z) ≤ K * dist (ρ x y) (ρ x z))
    (h₂ : ∀ y x z, (x,y) ∈ Γ → (z,y) ∈ Γ →
      dist (π' y x) (π' y z) ≤ K * dist (ρ' y x) (ρ' y z))
    (h : radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν π π') Fam S) :
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν ρ ρ') Fam S := by
  intro e he
  obtain ⟨C,q,N₀,hC,hq,havail⟩ := h (e/2) (half_pos he)
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (Real.log ((2*K)^S)/((e/2)*Real.log 2))
  have hlogpos : 0 < (e/2)*Real.log 2 := mul_pos (half_pos he) (Real.log_pos (by norm_num))
  have hKp : 0 < K := zero_lt_one.trans_le hK
  refine ⟨C,q,max N₀ N₁,hC,hq,?_⟩
  intro N hN
  obtain ⟨A,hAm,hAs,hAloss,hAcap⟩ := havail N ((le_max_left _ _).trans hN)
  refine ⟨A,hAm,hAs,hAloss,?_⟩
  intro p r hr hr1
  have hrp := (radialDepthRadius_pos N).trans_le hr
  have hN' : (N₁:ℝ) ≤ N := by exact_mod_cast ((le_max_right N₀ N₁).trans hN)
  have hbudget : (2*K)^S ≤ (2:ℝ)^((e/2)*N) := by
    have hlog := (div_lt_iff₀ hlogpos).mp (hN₁.trans_le hN')
    rw [← Real.exp_log (show 0 < (2*K)^S by positivity),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hRpow : (2:ℝ)^((e/2)*N)*(2*K*r)^S ≤ (2:ℝ)^(e*N)*r^S := by
    rw [show 2*K*r = (2*K)*r from rfl,Real.mul_rpow (by positivity : 0 ≤ 2*K) hrp.le,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (mul_le_mul_of_nonneg_left hbudget (by positivity)).trans_eq ?_
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 1; ring
  by_cases hlarge : 1 < 2*K*r
  · apply (radialOriginalPinTest_mass_le_one μ ν ρ ρ' A p r).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by positivity)) (Real.one_le_rpow hlarge.le hS)).trans hRpow
  have hRdepth : radialDepthRadius N ≤ 2*K*r := hr.trans (by nlinarith)
  cases p with
  | inl p =>
    obtain ⟨x,v⟩ := p
    let U := {y | (x,y) ∈ A ∧ dist (ρ x y) v ≤ r}
    change ν U ≤ _
    by_cases hnon : U.Nonempty
    · obtain ⟨y,hy⟩ := hnon
      have hsub : U ⊆ {z | (x,z) ∈ A ∧ dist (π x z) (π x y) ≤ 2*K*r} := by
        intro z hz
        refine ⟨hz.1,?_⟩
        calc
          _ ≤ K*dist (ρ x z) (ρ x y) := h₁ x z y (hFam N (hAs hz.1)) (hFam N (hAs hy.1))
          _ ≤ K*(r+r) := mul_le_mul_of_nonneg_left
            ((dist_triangle _ v _).trans (add_le_add hz.2 (by rw [dist_comm]; exact hy.2))) hKp.le
          _ = _ := by ring
      apply (measure_mono hsub).trans
      exact (hAcap (Sum.inl (x,π x y)) _ hRdepth (le_of_not_gt hlarge)).trans
        (ENNReal.ofReal_le_ofReal hRpow)
    · rw [Set.not_nonempty_iff_eq_empty.mp hnon,measure_empty]
      exact bot_le
  | inr p =>
    obtain ⟨y,v⟩ := p
    let U := {x | (x,y) ∈ A ∧ dist (ρ' y x) v ≤ r}
    change μ U ≤ _
    by_cases hnon : U.Nonempty
    · obtain ⟨x,hx⟩ := hnon
      have hsub : U ⊆ {z | (z,y) ∈ A ∧ dist (π' y z) (π' y x) ≤ 2*K*r} := by
        intro z hz
        refine ⟨hz.1,?_⟩
        calc
          _ ≤ K*dist (ρ' y z) (ρ' y x) := h₂ y z x (hFam N (hAs hz.1)) (hFam N (hAs hx.1))
          _ ≤ K*(r+r) := mul_le_mul_of_nonneg_left
            ((dist_triangle _ v _).trans (add_le_add hz.2 (by rw [dist_comm]; exact hx.2))) hKp.le
          _ = _ := by ring
      apply (measure_mono hsub).trans
      exact (hAcap (Sum.inr (y,π' y x)) _ hRdepth (le_of_not_gt hlarge)).trans
        (ENNReal.ofReal_le_ofReal hRpow)
    · rw [Set.not_nonempty_iff_eq_empty.mp hnon,measure_empty]
      exact bot_le

section BothPins
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [CompleteSpace H] [MeasurableSpace H]

/-- The same oriented parameter (not independently chosen reverse
parameter) is used at BOTH endpoints, exactly as the two masks in (A).
At the second pin the actual eikonal velocity is the negative original
Log direction. Distances of two such velocities are unchanged by the
sign. -/
theorem smoothPatch_actual_same_angle_family_available
    (G : H → H →L[ℝ] H) (Log : H × H → H) (D Φ : H × H → ℝ)
    (O U : Set H) (hO : IsOpen O) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O ×ˢ U))
    (hSphere : ∀ q : H, ‖q‖ = 1 → q ∈ O)
    (A B : Set H) (hA : IsCompact A) (hB : IsCompact B)
    (hAU : A ⊆ U) (hBU : B ⊆ U)
    (w : H → H → H)
    (hrow : ∀ x ∈ A, ∀ y ∈ B,
      HasFDerivAt (fun u => D (u,y))
        (-(innerSL ℝ (G x (smoothPatchMetricDirection G Log (x,y))))) x ∧
      HasFDerivAt (fun v => D (x,v))
        (-(innerSL ℝ (G y (smoothPatchMetricDirection G Log (y,x))))) y)
    (hpos : ∀ x ∈ A, ∀ y ∈ B, 0 < coordinateMetricSpeed G x (Log (x,y)) ∧
      0 < coordinateMetricSpeed G y (Log (y,x)))
    (hW : ∀ x ∈ A, ∀ y ∈ B,
      ‖w x y‖ = 1 ∧ D (x,y) = Φ (w x y,y)-Φ (w x y,x) ∧
      (∀ᶠ u in 𝓝 x, Φ (w x y,y)-Φ (w x y,u) ≤ D (u,y)) ∧
      (∀ᶠ v in 𝓝 y, Φ (w x y,v)-Φ (w x y,x) ≤ D (x,v)))
    (μ ν : Measure H) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : ℝ) (hS : 0 ≤ S)
    (Fam : ℕ→Set (H×H)) (hFam : ∀ N,Fam N⊆A×ˢB)
    (havail : radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν
      (radialLogDirection Log) (radialLogDirection Log)) Fam S) :
    radialAvailableFamily (μ.prod ν) (radialOriginalPinTest μ ν w (fun y x => w x y)) Fam S := by
  let K := A ∪ B
  have hK : IsCompact K := hA.union hB
  have hKU : K ⊆ U := union_subset hAU hBU
  obtain ⟨m,hm,M,hM,hcmp⟩ := coordinateMetricSpeed_bounds_of_compact_positive hK
    (hG.continuousOn.mono hKU) (fun x hx => hp x (hKU hx))
  obtain ⟨L,hL,hLip⟩ := smoothPatch_eikonal_velocity_uniform G Φ O U K hO hU hK hKU hSphere hG hp hΦ
  let C := max 1 (2*M*L)
  have hvel (x y : H) (hx : x ∈ A) (hy : y ∈ B) :
      smoothPatchEikonalVelocity G Φ (w x y,x) = smoothPatchMetricDirection G Log (x,y) ∧
      smoothPatchEikonalVelocity G Φ (w x y,y) = -smoothPatchMetricDirection G Log (y,x) := by
    obtain ⟨hw,he,hdomx,hdomy⟩ := hW x hx y hy
    have hd (p : H) (hp' : p ∈ U) : DifferentiableAt ℝ (fun z => Φ (w x y,z)) p := by
      have hh := hΦ.contDiffAt ((hO.prod hU).mem_nhds
        (show (w x y,p) ∈ O ×ˢ U from ⟨hSphere _ hw,hp'⟩))
      exact (hh.comp p (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
    obtain ⟨hrowx,hrowy⟩ := hrow x hx y hy
    obtain ⟨hcovx,hcovy⟩ := smoothPatch_common_phase_log_covectors G Log D Φ (w x y) x y
      hrowx hrowy _ _ (hd x (hAU hx)).hasFDerivAt (hd y (hBU hy)).hasFDerivAt hdomx hdomy he
    refine ⟨smoothPatch_eikonal_velocity_of_covector G Φ _ x _ (hp x (hAU hx)) hcovx,?_⟩
    apply smoothPatch_eikonal_velocity_of_covector G Φ _ y _ (hp y (hBU hy))
    simpa only [map_neg] using hcovy
  apply smoothPatch_radialAvailableFamily_two_direction_transfer μ ν (A ×ˢ B) Fam hFam
    (radialLogDirection Log) (radialLogDirection Log) w (fun y x => w x y) S C hS
    (le_max_left _ _) _ _ havail
  · intro x y z hxy hxz
    have hh := smoothPatch_common_parameter_pin_lipschitz G Φ Log x y z (w x y) (w x z)
      L M hL.le hM (fun v => (hcmp x (Or.inl hxy.1) v).2)
      (hLip x (Or.inl hxy.1) _ _ (hW x hxy.1 y hxy.2).1 (hW x hxz.1 z hxz.2).1)
      (hvel x y hxy.1 hxy.2).1 (hvel x z hxz.1 hxz.2).1
      (hpos x hxy.1 y hxy.2).1 (hpos x hxz.1 z hxz.2).1
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro y x z hxy hzy
    have hh := hLip y (Or.inr hxy.2) (w x y) (w z y)
      (hW x hxy.1 y hxy.2).1 (hW z hzy.1 y hzy.2).1
    rw [(hvel x y hxy.1 hxy.2).2,(hvel z y hzy.1 hzy.2).2,dist_neg_neg,dist_eq_norm] at hh
    have hxyP := (hpos x hxy.1 y hxy.2).2
    have hzyP := (hpos z hzy.1 y hzy.2).2
    have hnorm := radial_euclid_norm_metric_lipschitz G y hM (fun v => (hcmp y (Or.inr hxy.2) v).2)
      (smoothPatchMetricDirection G Log (y,x)) (smoothPatchMetricDirection G Log (y,z))
      (radialMetricNorm_unit G y _ hxyP) (radialMetricNorm_unit G y _ hzyP)
    have hEx : radialEuclidNorm (smoothPatchMetricDirection G Log (y,x)) = radialLogDirection Log y x :=
      radialEuclidNorm_metric G y _ hxyP
    have hEz : radialEuclidNorm (smoothPatchMetricDirection G Log (y,z)) = radialLogDirection Log y z :=
      radialEuclidNorm_metric G y _ hzyP
    rw [hEx,hEz] at hnorm
    change dist (radialLogDirection Log y x) (radialLogDirection Log y z) ≤ C*dist (w x y) (w z y)
    rw [dist_eq_norm]
    exact (hnorm.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
end BothPins
end Falconer
