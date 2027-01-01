import Falconer.RadialLogCollarStart
import Falconer.SmoothPatchTwoPointUniform
import Falconer.PlateReverseRay

/-! Euclidean-normalized versions of the genuine two-point cap inclusion.
The metric-unit and coordinate-unit directions are connected by a
uniform bi-Lipschitz comparison on each tangent sphere, not identified. -/
namespace Falconer
noncomputable section
open Set Metric
open scoped NNReal ENNReal ContDiff InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]

def radialMetricNorm (G : E → E →L[ℝ] E) (x v : E) : E :=
  (coordinateMetricSpeed G x v)⁻¹ • v

def radialEuclidNorm (v : E) : E := ‖v‖⁻¹ • v

theorem radialEuclidNorm_pos_smul (v : E) {a : ℝ} (ha : 0 < a) :
    radialEuclidNorm (a • v) = radialEuclidNorm v := by
  by_cases hz : v = 0
  · simp [hz,radialEuclidNorm]
  unfold radialEuclidNorm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,smul_smul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hz]

theorem radialMetricNorm_pos_smul (G : E → E →L[ℝ] E) (x v : E) {a : ℝ}
    (ha : 0 < a) : radialMetricNorm G x (a • v) = radialMetricNorm G x v := by
  unfold radialMetricNorm
  rw [coordinateMetricSpeed_smul,abs_of_pos ha,smul_smul]
  by_cases hz : coordinateMetricSpeed G x v = 0
  · simp [hz]
  · congr 1
    field_simp

theorem radialEuclidNorm_neg (v : E) : radialEuclidNorm (-v) = -radialEuclidNorm v := by
  simp [radialEuclidNorm,smul_neg]

theorem radialMetricNorm_unit (G : E → E →L[ℝ] E) (x v : E)
    (h : 0 < coordinateMetricSpeed G x v) :
    coordinateMetricSpeed G x (radialMetricNorm G x v) = 1 := by
  unfold radialMetricNorm
  rw [coordinateMetricSpeed_smul,abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne']

theorem radialMetricNorm_euclid (G : E → E →L[ℝ] E) (x v : E) (h : v ≠ 0) :
    radialMetricNorm G x (radialEuclidNorm v) = radialMetricNorm G x v :=
  radialMetricNorm_pos_smul G x v (inv_pos.mpr (norm_pos_iff.mpr h))

theorem radialEuclidNorm_metric (G : E → E →L[ℝ] E) (x v : E)
    (h : 0 < coordinateMetricSpeed G x v) :
    radialEuclidNorm (radialMetricNorm G x v) = radialEuclidNorm v :=
  radialEuclidNorm_pos_smul v (inv_pos.mpr h)

/-- From coordinate unit sphere to metric unit sphere, the normalization
map is uniformly Lipschitz under actual pointwise metric comparison. -/
theorem radial_metric_norm_lipschitz (G : E → E →L[ℝ] E) (x : E)
    (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hlo : ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v)
    (hhi : ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖radialMetricNorm G x u-radialMetricNorm G x v‖ ≤
      ((1+M/m)/m)*‖u-v‖ := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hnu : m ≤ coordinateMetricSpeed G x u := by simpa [hu] using hlo u
  have hnv : m ≤ coordinateMetricSpeed G x v := by simpa [hv] using hlo v
  have hnv0 := hm.trans_le hnv
  have hunit := radialMetricNorm_unit G x v hnv0
  have hrec : coordinateMetricSpeed G x v • radialMetricNorm G x v = v := by
    rw [radialMetricNorm,smul_smul,mul_inv_cancel₀ hnv0.ne',one_smul]
  have h := patchMetricNormalize_nonneg_ray G x hp hsym m M hm hM hlo hhi
    u (radialMetricNorm G x v) hu0 hunit (coordinateMetricSpeed G x v) hnv0.le
  rw [hrec] at h
  exact h.trans (by
    rw [div_mul_eq_mul_div, mul_comm ((1+M/m)) ‖u-v‖]
    rw [mul_comm ‖u-v‖ (1+M/m)]
    exact div_le_div_of_nonneg_left (by positivity) hm hnu)

/-- From metric unit sphere to Euclidean unit sphere, a lower bound on
Euclidean radii gives the antipodal-compatible normalization estimate. -/
theorem radial_euclid_norm_metric_lipschitz (G : E → E →L[ℝ] E) (x : E)
    {M : ℝ} (hM : 0 < M) (hhi : ∀ v, coordinateMetricSpeed G x v ≤ M*‖v‖)
    (u v : E) (hu : coordinateMetricSpeed G x u = 1)
    (hv : coordinateMetricSpeed G x v = 1) :
    ‖radialEuclidNorm u-radialEuclidNorm v‖ ≤ (2*M)*‖u-v‖ := by
  have hlow (w : E) (hw : coordinateMetricSpeed G x w = 1) : 1/M ≤ ‖w‖ := by
    rw [div_le_iff₀ hM,mul_comm]; simpa [hw] using hhi w
  have h := plate_coordinate_normalization_shift u v (div_pos zero_lt_one hM)
    (hlow u hu) (hlow v hv)
  unfold radialEuclidNorm
  apply h.trans
  rw [div_div_eq_mul_div]
  ring_nf
  exact le_rfl

/-- Two-point result in the exact Euclidean directional coordinates used
by the radial plate and Ren arguments. The metric proof's antipodal
comparison is transported through uniformly controlled normalization. -/
theorem radial_actual_euclidean_twoPoint
    {G : E → E →L[ℝ] E} {S T : Set (E × E)} {W : Set E}
    (hW : IsOpen W) (hG : ContDiffOn ℝ ∞ G W)
    (hp : ∀ x ∈ W, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ W, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (Exp Log : E × E → E) (Ray : ℝ × (E × E) → E × E)
    (x₀ : E) (hx₀ : x₀ ∈ W) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T)
    (hE : ContDiffOn ℝ ∞ Exp S) (hL : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hr : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hl : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hscale : ∀ z ∈ S, ∀ t, |t| ≤ 1 → (Ray (t,z)).1 = Exp (scaleSprayVelocity t z))
    (hF : ∀ z ∈ S, Ray (0,z) = z ∧
       ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ W ∧
          HasDerivAt (fun s => (Ray (s,z)).1) (Ray (t,z)).2 t ∧
          HasDerivAt (fun s => (Ray (s,z)).2)
            (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ > 0, ∃ K > 0,
      ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
        x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
        ‖radialLogDirection Log y x - radialLogDirection Log y x'‖ ≤ r →
          ‖radialLogDirection Log x x' - radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
          ‖radialLogDirection Log x x' - (-radialLogDirection Log x y)‖ ≤ K*r/dist x x' := by
  obtain ⟨δ₁,hδ₁,K₁,hK₁,htwo⟩ := smoothPatch_actual_uniform_twoPoint
    hW hG hp hsym Exp Log Ray x₀ hx₀ hS hT hS0 hT0 hE hL hRay hzero hr hl hscale hF
  obtain ⟨ε,hε,δ₂,hδ₂,A,hA,B,hB,m,hm,M,hM,hεR,hδε,hSε,hTε,hWε,hExp,hLog,hcmp,hpos,hsmall⟩ :=
    smoothPatch_metric_local_bounds Exp Log x₀ hS hT hW hS0 hT0 hx₀ hE hL
      hG.continuousOn hp hzero (fun p h => (hr p h).2) (fun p h => (hl p h).2)
      (R₀:=1) (by norm_num)
  let δ := min δ₁ δ₂
  let C := (1+M/m)/m
  have hC : 0 < C := by positivity
  refine ⟨δ,lt_min hδ₁ hδ₂,(2*M)*K₁*C,by positivity,?_⟩
  intro x hx x' hx' y hy hxx' hyx hyx' r hr0 hclose
  have hx₁ := closedBall_subset_closedBall (min_le_left δ₁ δ₂) hx
  have hx'₁ := closedBall_subset_closedBall (min_le_left δ₁ δ₂) hx'
  have hy₁ := closedBall_subset_closedBall (min_le_left δ₁ δ₂) hy
  have hx₂ := closedBall_subset_closedBall (min_le_right δ₁ δ₂) hx
  have hx'₂ := closedBall_subset_closedBall (min_le_right δ₁ δ₂) hx'
  have hy₂ := closedBall_subset_closedBall (min_le_right δ₁ δ₂) hy
  have hxe := closedBall_subset_closedBall hδε hx₂
  have hye := closedBall_subset_closedBall hδε hy₂
  have hposyx := hpos y hy₂ x hx₂ hyx
  have hposyx' := hpos y hy₂ x' hx'₂ hyx'
  have hposxx' := hpos x hx₂ x' hx'₂ hxx'
  have hposxy := hpos x hx₂ y hy₂ hyx.symm
  have hn0 (z w : E) (h : 0 < coordinateMetricSpeed G z (Log (z,w))) : Log (z,w) ≠ 0 := by
    intro hz
    simp [hz,coordinateMetricSpeed] at h
  have hin := radial_metric_norm_lipschitz G y (hp y (hWε hye)) (hsym y (hWε hye))
    hm hM.le (fun v => (hcmp y hye v).1) (fun v => (hcmp y hye v).2)
    (radialLogDirection Log y x) (radialLogDirection Log y x')
    (radialLogDirection_norm Log y x (hn0 y x hposyx))
    (radialLogDirection_norm Log y x' (hn0 y x' hposyx'))
  change ‖radialMetricNorm G y (radialEuclidNorm (Log (y,x))) -
    radialMetricNorm G y (radialEuclidNorm (Log (y,x')))‖ ≤ _ at hin
  rw [radialMetricNorm_euclid G y _ (hn0 y x hposyx),
    radialMetricNorm_euclid G y _ (hn0 y x' hposyx')] at hin
  have hind : ‖radialMetricNorm G y (Log (y,x)) - radialMetricNorm G y (Log (y,x'))‖ ≤ C*r :=
    hin.trans (mul_le_mul_of_nonneg_left hclose hC.le)
  have ht := htwo x hx₁ x' hx'₁ y hy₁ hxx' hyx hyx' (C*r) (by positivity) hind
  let u := radialMetricNorm G x (Log (x,x'))
  let v := radialMetricNorm G x (Log (x,y))
  have hu : coordinateMetricSpeed G x u = 1 := radialMetricNorm_unit G x _ hposxx'
  have hv : coordinateMetricSpeed G x v = 1 := radialMetricNorm_unit G x _ hposxy
  change ‖u-v‖ ≤ K₁*(C*r)/dist x x' ∨ ‖u-(-v)‖ ≤ K₁*(C*r)/dist x x' at ht
  have heu : radialEuclidNorm u = radialLogDirection Log x x' :=
    radialEuclidNorm_metric G x _ hposxx'
  have hev : radialEuclidNorm v = radialLogDirection Log x y :=
    radialEuclidNorm_metric G x _ hposxy
  have hscale' : (2*M)*(K₁*(C*r)/dist x x') = (2*M)*K₁*C*r/dist x x' := by ring
  rcases ht with h|h
  · left
    have h' := radial_euclid_norm_metric_lipschitz G x hM (fun w => (hcmp x hxe w).2) u v hu hv
    rw [heu,hev] at h'
    exact h'.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq hscale')
  · right
    have hv' : coordinateMetricSpeed G x (-v) = 1 := by
      rw [← neg_one_smul ℝ v,coordinateMetricSpeed_smul,hv]; norm_num
    have h' := radial_euclid_norm_metric_lipschitz G x hM (fun w => (hcmp x hxe w).2) u (-v) hu hv'
    rw [heu,radialEuclidNorm_neg,hev] at h'
    exact h'.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq hscale')

end
end Falconer
