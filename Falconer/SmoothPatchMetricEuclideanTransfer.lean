import Falconer.SmoothPatchDirectionActual
import Falconer.RadialLogStartingCap
import Falconer.IntrinsicCollarConstruction
import Falconer.RadialActualBootstrap
import Falconer.SmoothPatchDirectionBorel

open Set Metric MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Uniform metric normalization is Lipschitz on genuine Euclidean
unit vectors, by the quadratic identity, not a global differentiability
assumption at the singular vector zero. -/
theorem smoothPatch_metric_normalize_unit_lipschitz
    (G : E → E →L[ℝ] E) (x u v : E) (m M : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hG : ‖G x‖ ≤ M)
    (hμ : ∀ z : E, m*‖z‖ ≤ coordinateMetricSpeed G x z)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖(((coordinateMetricSpeed G x u)⁻¹ : ℝ) • u : E) - (((coordinateMetricSpeed G x v)⁻¹ : ℝ) • v : E)‖ ≤
      (1/m+M/m^3)*‖u-v‖ := by
  let a := coordinateMetricSpeed G x u
  let b := coordinateMetricSpeed G x v
  have ha : m ≤ a := by simpa [a,hu] using hμ u
  have hb : m ≤ b := by simpa [b,hv] using hμ v
  have hap := hm.trans_le ha
  have hbp := hm.trans_le hb
  have ha2 : a^2 = ⟪G x u,u⟫_ℝ := by
    unfold a coordinateMetricSpeed
    have hh := Real.sqrt_nonneg ⟪G x u,u⟫_ℝ
    have hp : 0 ≤ ⟪G x u,u⟫_ℝ := by
      by_contra! hn
      have he := Real.sqrt_eq_zero_of_nonpos hn.le
      change 0 < √⟪G x u,u⟫_ℝ at hap
      linarith
    exact Real.sq_sqrt hp
  have hb2 : b^2 = ⟪G x v,v⟫_ℝ := by
    unfold b coordinateMetricSpeed
    have hp : 0 ≤ ⟪G x v,v⟫_ℝ := by
      by_contra! hn
      have he := Real.sqrt_eq_zero_of_nonpos hn.le
      change 0 < √⟪G x v,v⟫_ℝ at hbp
      linarith
    exact Real.sq_sqrt hp
  have hlin : a^2-b^2 = ⟪G x (u-v),u⟫_ℝ + ⟪G x v,u-v⟫_ℝ := by
    rw [ha2,hb2,map_sub,inner_sub_left,inner_sub_right]
    ring
  have h1 : |⟪G x (u-v),u⟫_ℝ| ≤ M*‖u-v‖ := by
    calc
      _ ≤ ‖G x (u-v)‖*‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by rw [hu,mul_one]; exact ((G x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
  have h2 : |⟪G x v,u-v⟫_ℝ| ≤ M*‖u-v‖ := by
    calc
      _ ≤ ‖G x v‖*‖u-v‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (((G x).le_opNorm _).trans (by rw [hv,mul_one]; exact hG)) (norm_nonneg _)
  have hdiff : |a-b| ≤ M/m*‖u-v‖ := by
    have hh := (abs_add_le _ _).trans (add_le_add h1 h2)
    rw [← hlin,show a^2-b^2 = (a-b)*(a+b) by ring,abs_mul,abs_of_pos (add_pos hap hbp)] at hh
    have ht : 2*m*|a-b| ≤ |a-b| *(a+b) := by nlinarith [mul_nonneg (abs_nonneg (a-b)) (show 0 ≤ a+b-2*m by linarith)]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hm).2 (by linarith)
  have hInvA : a⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hap hm).2 ha
  have hrecip : |a⁻¹-b⁻¹| ≤ M/m^3*‖u-v‖ := by
    have he : a⁻¹-b⁻¹ = (b-a)/(a*b) := by field_simp
    rw [he,abs_div,abs_of_pos (mul_pos hap hbp),abs_sub_comm]
    calc
      _ ≤ (M/m*‖u-v‖)/(a*b) := div_le_div_of_nonneg_right hdiff (by positivity)
      _ ≤ (M/m*‖u-v‖)/(m*m) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul ha hb hm.le hap.le)
      _ = _ := by field_simp [hm.ne']; ring <;> simp
  have he : a⁻¹ • u-b⁻¹ • v = a⁻¹ • (u-v)+(a⁻¹-b⁻¹) • v := by
    simp only [smul_sub,sub_smul]
    abel
  change ‖a⁻¹ • u-b⁻¹ • v‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖a⁻¹ • (u-v)‖ + ‖(a⁻¹-b⁻¹) • v‖ := norm_add_le _ _
    _ = a⁻¹*‖u-v‖ + |a⁻¹-b⁻¹| := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hap),hv,mul_one]
    _ ≤ m⁻¹*‖u-v‖ + M/m^3*‖u-v‖ := add_le_add (mul_le_mul_of_nonneg_right hInvA (norm_nonneg _)) hrecip
    _ = _ := by ring
theorem smoothPatch_metric_of_euclid_direction
    (G : E → E →L[ℝ] E) (Log : E × E → E) (x y : E)
    (h : Log (x,y) ≠ 0) :
    smoothPatchMetricDirection G Log (x,y) =
      (coordinateMetricSpeed G x (radialLogDirection Log x y))⁻¹ • radialLogDirection Log x y := by
  have hn : 0 < ‖Log (x,y)‖ := norm_pos_iff.mpr h
  unfold smoothPatchMetricDirection radialLogDirection
  rw [coordinateMetricSpeed_smul,abs_inv,abs_of_pos hn,smul_smul,mul_inv_rev]
  congr 1
  rw [inv_inv]
  by_cases hz : coordinateMetricSpeed G x (Log (x,y)) = 0
  · simp [hz]
  · field_simp [hz,hn.ne']

theorem smoothPatch_metric_direction_distance_le
    (G : E → E →L[ℝ] E) (Log : E × E → E) (x y z : E) (m M : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hG : ‖G x‖ ≤ M)
    (hμ : ∀ w : E, m*‖w‖ ≤ coordinateMetricSpeed G x w)
    (hy : Log (x,y) ≠ 0) (hz : Log (x,z) ≠ 0) :
    dist (smoothPatchMetricDirection G Log (x,y)) (smoothPatchMetricDirection G Log (x,z)) ≤
      (1/m+M/m^3)*dist (radialLogDirection Log x y) (radialLogDirection Log x z) := by
  rw [smoothPatch_metric_of_euclid_direction G Log x y hy,smoothPatch_metric_of_euclid_direction G Log x z hz,
    dist_eq_norm,dist_eq_norm]
  exact smoothPatch_metric_normalize_unit_lipschitz G x _ _ m M hm hM hG hμ
    (radialLogDirection_norm _ _ _ hy) (radialLogDirection_norm _ _ _ hz)
/-- A cap in a second direction representation is contained in an
enlarged cap in the first representation by selecting any hit.
The same original retained relations and geometric loss work. -/
theorem smoothPatch_radialAvailable_direction_transfer
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Γ : Set (E × E)) (π ρ : E → E → E)
    (S K : ℝ) (hS : 0 ≤ S) (hK : 1 ≤ K)
    (h₁ : ∀ x y z, (x,y) ∈ Γ → (x,z) ∈ Γ →
      dist (π x y) (π x z) ≤ K * dist (ρ x y) (ρ x z))
    (h₂ : ∀ y x z, (x,y) ∈ Γ → (z,y) ∈ Γ →
      dist (π y x) (π y z) ≤ K * dist (ρ y x) (ρ y z))
    (h : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν π π) Γ S) :
    radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν ρ ρ) Γ S := by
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
  · apply (radialOriginalPinTest_mass_le_one μ ν ρ ρ A p r).trans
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
          _ ≤ K*dist (ρ x z) (ρ x y) := h₁ x z y (hAs hz.1) (hAs hy.1)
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
    let U := {x | (x,y) ∈ A ∧ dist (ρ y x) v ≤ r}
    change μ U ≤ _
    by_cases hnon : U.Nonempty
    · obtain ⟨x,hx⟩ := hnon
      have hsub : U ⊆ {z | (z,y) ∈ A ∧ dist (π y z) (π y x) ≤ 2*K*r} := by
        intro z hz
        refine ⟨hz.1,?_⟩
        calc
          _ ≤ K*dist (ρ y z) (ρ y x) := h₂ y z x (hAs hz.1) (hAs hx.1)
          _ ≤ K*(r+r) := mul_le_mul_of_nonneg_left
            ((dist_triangle _ v _).trans (add_le_add hz.2 (by rw [dist_comm]; exact hx.2))) hKp.le
          _ = _ := by ring
      apply (measure_mono hsub).trans
      exact (hAcap (Sum.inr (y,π y x)) _ hRdepth (le_of_not_gt hlarge)).trans
        (ENNReal.ofReal_le_ofReal hRpow)
    · rw [Set.not_nonempty_iff_eq_empty.mp hnon,measure_empty]
      exact bot_le
theorem smoothPatch_actual_euclidean_available
    (G : E → E →L[ℝ] E) (Log : E × E → E) (V : Set (E × E))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [BorelSpace E] [SecondCountableTopology E]
    (A B : Set E) (S m M : ℝ) (hS : 0 ≤ S) (hm : 0 < m) (hM : 0 ≤ M)
    (hG : ∀ x ∈ A ∪ B, ‖G x‖ ≤ M ∧ ∀ z : E, m*‖z‖ ≤ coordinateMetricSpeed G x z)
    (h₁ : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∈ V ∧ (y,x) ∈ V ∧ x ≠ y ∧ Log (x,y) ≠ 0 ∧ Log (y,x) ≠ 0)
    (h : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν
      (fun x y => smoothPatchBorelDirection G Log V (x,y))
      (fun y x => smoothPatchBorelDirection G Log V (y,x))) (A ×ˢ B) S) :
    radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν (radialLogDirection Log)
      (radialLogDirection Log)) (A ×ˢ B) S := by
  let K := max 1 (1/m+M/m^3)
  apply smoothPatch_radialAvailable_direction_transfer μ ν (A ×ˢ B)
    (fun x y => smoothPatchBorelDirection G Log V (x,y)) (radialLogDirection Log) S K hS
    (le_max_left _ _) _ _ h
  · intro x y z hy hz
    obtain ⟨hyV,_,hyne,hyL,_⟩ := h₁ x hy.1 y hy.2
    obtain ⟨hzV,_,hzne,hzL,_⟩ := h₁ x hz.1 z hz.2
    change dist (smoothPatchBorelDirection G Log V (x,y)) (smoothPatchBorelDirection G Log V (x,z)) ≤ _
    rw [smoothPatchBorelDirection_eq G Log V x y hyV hyne,smoothPatchBorelDirection_eq G Log V x z hzV hzne]
    have hh := hG x (Or.inl hy.1)
    exact (smoothPatch_metric_direction_distance_le G Log x y z m M hm hM hh.1 hh.2 hyL hzL).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro y x z hx hz
    obtain ⟨_,hxV,hxne,_,hxL⟩ := h₁ x hx.1 y hx.2
    obtain ⟨_,hzV,hzne,_,hzL⟩ := h₁ z hz.1 y hz.2
    change dist (smoothPatchBorelDirection G Log V (y,x)) (smoothPatchBorelDirection G Log V (y,z)) ≤ _
    rw [smoothPatchBorelDirection_eq G Log V y x hxV hxne.symm,smoothPatchBorelDirection_eq G Log V y z hzV hzne.symm]
    have hh := hG y (Or.inr hx.2)
    exact (smoothPatch_metric_direction_distance_le G Log y x z m M hm hM hh.1 hh.2 hxL hzL).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
end Falconer
