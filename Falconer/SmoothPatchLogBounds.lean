import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Uniform derivative and Lipschitz estimates for the unnormalized
exponential and logarithm on compact joint product collars. In
particular the log bound holds on segments crossing the diagonal. -/
open Set Metric Filter
open scoped Topology
open scoped ContDiff
namespace Falconer
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smoothPatch_joint_lipschitz_on
    (f : E × E → F) {U K : Set (E × E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hK : IsCompact K) (hconv : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ q ∈ K, dist (f p) (f q) ≤ C * dist p q := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono hsub)
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun p hp q hq => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)))
    (fun z hz => (hB z hz).trans (le_max_right _ _)) hq hp

/-- On a closed product ball around the diagonal, every fixed-pin
logarithm is Lipschitz with the same constant. -/
theorem smoothPatch_joint_slice_lipschitz
    (f : E × E → F) {U : Set (E × E)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x₀ v₀ : E} {ε : ℝ} (hsub : closedBall (x₀,v₀) ε ⊆ U) :
    ∃ C > (0 : ℝ), ∀ x ∈ closedBall x₀ ε,
      ∀ p ∈ closedBall v₀ ε, ∀ q ∈ closedBall v₀ ε,
        dist (f (x,p)) (f (x,q)) ≤ C * dist p q := by
  obtain ⟨C,hC,h⟩ := smoothPatch_joint_lipschitz_on f hU hf
    (isCompact_closedBall (x₀,v₀) ε) (convex_closedBall _ _) hsub
  refine ⟨C,hC,fun x hx p hp q hq => ?_⟩
  have hm (u : E) (hu : u ∈ closedBall v₀ ε) : (x,u) ∈ closedBall (x₀,v₀) ε := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨mem_closedBall.mp hx,mem_closedBall.mp hu⟩
  simpa [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg : 0 ≤ dist p q)]
    using h (x,p) (hm p hp) (x,q) (hm q hq)

/-- Actual inverse equations plus a Lipschitz exponential yield the
lower bound on the unnormalized log, including the coincident case.
In particular the normalizing radius cannot vanish at distinct points. -/
theorem smoothPatch_log_lower_of_local_exp
    (Exp Log : E × E → E) {x y : E} {C : ℝ} (hC : 0 < C)
    (hzero : Exp (x,0) = x) (hinv : Exp (x,Log (x,y)) = y)
    (hLip : dist (Exp (x,Log (x,y))) (Exp (x,0)) ≤ C * dist (Log (x,y)) 0) :
    C⁻¹ * dist x y ≤ ‖Log (x,y)‖ := by
  rw [hinv,hzero,dist_zero_right,dist_comm y x] at hLip
  calc
    _ ≤ C⁻¹ * (C * ‖Log (x,y)‖) := mul_le_mul_of_nonneg_left hLip (by positivity)
    _ = _ := by rw [←mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]

/-- Both uniform constants and one smaller compact product ball are
chosen before pinning points. This enables derivative bounds on the
straight segments in tangent coordinates and log arguments. -/
theorem smoothPatch_local_exp_log_lipschitz
    (Exp Log : E × E → E) {S T : Set (E × E)}
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (x₀ : E) (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T) :
    ∃ ε > (0 : ℝ), ∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
      closedBall (x₀,(0:E)) ε ⊆ S ∧ closedBall (x₀,x₀) ε ⊆ T ∧
      (∀ x ∈ closedBall x₀ ε, ∀ u ∈ closedBall (0:E) ε, ∀ v ∈ closedBall (0:E) ε,
        dist (Exp (x,u)) (Exp (x,v)) ≤ A * dist u v) ∧
      (∀ x ∈ closedBall x₀ ε, ∀ y ∈ closedBall x₀ ε, ∀ z ∈ closedBall x₀ ε,
        dist (Log (x,y)) (Log (x,z)) ≤ B * dist y z) := by
  obtain ⟨a,ha,haS⟩ := Metric.isOpen_iff.mp hS _ hS0
  obtain ⟨b,hb,hbT⟩ := Metric.isOpen_iff.mp hT _ hT0
  let ε := min (a/2) (b/2)
  have hε : 0 < ε := lt_min (half_pos ha) (half_pos hb)
  have hs : closedBall (x₀,(0:E)) ε ⊆ S :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self ha))).trans haS
  have ht : closedBall (x₀,x₀) ε ⊆ T :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hb))).trans hbT
  obtain ⟨A,hA,h₁⟩ := smoothPatch_joint_slice_lipschitz Exp hS hExp hs
  obtain ⟨B,hB,h₂⟩ := smoothPatch_joint_slice_lipschitz Log hT hLog ht
  exact ⟨ε,hε,A,hA,B,hB,hs,ht,h₁,h₂⟩

/-- On a sufficiently small common support ball the initial vector
obtained by taking the longer of the two metric radii stays uniformly
small, even if their ratio is very large. This is the quantitative
domain step for following a ray to the other endpoint's radius. -/
theorem smoothPatch_scaled_log_source_small
    (Log : E × E → E) (ρ : E × E → ℝ) (x₀ : E)
    (hL : ContinuousAt Log (x₀,x₀)) (hzero : Log (x₀,x₀) = 0)
    {R m M ε : ℝ} (hR : 0 < R) (hm : 0 < m) (hM : 0 < M) (hε : 0 < ε)
    (hcmp : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      m * ‖Log (x,y)‖ ≤ ρ (x,y) ∧ ρ (x,y) ≤ M * ‖Log (x,y)‖) :
    ∃ δ > (0 : ℝ), δ ≤ min R ε ∧
      ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ, ∀ z ∈ closedBall x₀ δ,
        0 < ρ (y,x) →
        (y, max (ρ (y,x)) (ρ (y,z)) • ((ρ (y,x))⁻¹ • Log (y,x))) ∈
          closedBall (x₀,(0:E)) ε := by
  have hpos : 0 < m*ε/M := div_pos (mul_pos hm hε) hM
  have he : ∀ᶠ p in 𝓝 (x₀,x₀), Log p ∈ ball (0:E) (m*ε/M) :=
    hL.eventually_mem (by rw [hzero]; exact ball_mem_nhds 0 hpos)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (b/2) (min R ε)
  have hδ : 0 < δ := lt_min (half_pos hb) (lt_min hR hε)
  have hδ' : δ ≤ min R ε := min_le_right _ _
  have hδR : δ ≤ R := hδ'.trans (min_le_left _ _)
  have hδε : δ ≤ ε := hδ'.trans (min_le_right _ _)
  have hδb : δ < b := (min_le_left _ _).trans_lt (half_lt_self hb)
  refine ⟨δ,hδ,hδ',fun x hx y hy z hz ha => ?_⟩
  have hsmall (p q : E) (hp : p ∈ closedBall x₀ δ) (hq : q ∈ closedBall x₀ δ) :
      ‖Log (p,q)‖ < m*ε/M := by
    have hpq : (p,q) ∈ ball (x₀,x₀) b := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨(mem_closedBall.mp hp).trans_lt hδb,(mem_closedBall.mp hq).trans_lt hδb⟩
    exact mem_ball_zero_iff.mp (hb' hpq)
  have hcmp' (p q : E) (hp : p ∈ closedBall x₀ δ) (hq : q ∈ closedBall x₀ δ) :=
    hcmp p (closedBall_subset_closedBall hδR hp) q (closedBall_subset_closedBall hδR hq)
  have hax := (hcmp' y x hy hx).1
  have hbound (p : E) (hp : p ∈ closedBall x₀ δ) : ρ (y,p) ≤ m*ε := by
    calc
      _ ≤ M*‖Log (y,p)‖ := (hcmp' y p hy hp).2
      _ ≤ M*(m*ε/M) := mul_le_mul_of_nonneg_left (hsmall y p hy hp).le hM.le
      _ = _ := by field_simp
  have hn : 0 ≤ max (ρ (y,x)) (ρ (y,z)) := ha.le.trans (le_max_left _ _)
  have hu : ‖(ρ (y,x))⁻¹ • Log (y,x)‖ ≤ m⁻¹ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),←div_eq_inv_mul]
    apply (div_le_iff₀ ha).mpr
    calc
      _ ≤ m⁻¹ * (m*‖Log (y,x)‖) := by rw [←mul_assoc,inv_mul_cancel₀ hm.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hax (by positivity)
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_zero_right]
  refine ⟨(mem_closedBall.mp hy).trans hδε,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
  calc
    _ ≤ max (ρ (y,x)) (ρ (y,z)) * m⁻¹ := mul_le_mul_of_nonneg_left hu hn
    _ ≤ (m*ε)*m⁻¹ := mul_le_mul_of_nonneg_right (max_le (hbound x hx) (hbound z hz)) (by positivity)
    _ = ε := by field_simp

/-- Given the outer joint compact collar, uniformly shrink the supports so
all exponential arguments needed for two-point comparison, including
the longer-radius initial vector and all its contractions, lie in the
prescribed small source ball; the resulting endpoints stay in the
prescribed larger coordinate ball. -/
theorem smoothPatch_scaled_log_exp_small
    (Exp Log : E × E → E) (ρ : E × E → ℝ) (x₀ : E)
    (hE : ContinuousAt Exp (x₀,0)) (hE0 : Exp (x₀,0) = x₀)
    (hL : ContinuousAt Log (x₀,x₀)) (hL0 : Log (x₀,x₀) = 0)
    {R m M ε η : ℝ} (hR : 0 < R) (hm : 0 < m) (hM : 0 < M)
    (hε : 0 < ε) (hη : 0 < η)
    (hcmp : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      m*‖Log (x,y)‖ ≤ ρ (x,y) ∧ ρ (x,y) ≤ M*‖Log (x,y)‖) :
    ∃ δ > (0 : ℝ), δ ≤ min R ε ∧
      ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ, ∀ z ∈ closedBall x₀ δ,
        0 < ρ (y,x) → ∀ t : ℝ, |t| ≤ 1 →
        let v := max (ρ (y,x)) (ρ (y,z)) • ((ρ (y,x))⁻¹ • Log (y,x))
        (y,t • v) ∈ closedBall (x₀,(0:E)) ε ∧
          Exp (y,t • v) ∈ ball x₀ η := by
  have he : ∀ᶠ p in 𝓝 (x₀,(0:E)), Exp p ∈ ball x₀ η :=
    hE.eventually_mem (by rw [hE0]; exact ball_mem_nhds x₀ hη)
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp he
  let e := min ε (b/2)
  have he : 0 < e := lt_min hε (half_pos hb)
  have heε : e ≤ ε := min_le_left _ _
  have heb : e < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  obtain ⟨δ,hδ,hδ',h⟩ :=
    smoothPatch_scaled_log_source_small Log ρ x₀ hL hL0 hR hm hM he hcmp
  refine ⟨δ,hδ,(hδ'.trans (min_le_min_left R heε)),fun x hx y hy z hz ha t ht => ?_⟩
  dsimp only
  let v := max (ρ (y,x)) (ρ (y,z)) • ((ρ (y,x))⁻¹ • Log (y,x))
  have hv : (y,v) ∈ closedBall (x₀,(0:E)) e := h x hx y hy z hz ha
  rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_zero_right] at hv
  have htv : ‖t • v‖ ≤ e := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hv.2
  have hpair : (y,t • v) ∈ closedBall (x₀,(0:E)) e := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_zero_right]
    exact ⟨hv.1,htv⟩
  exact ⟨closedBall_subset_closedBall heε hpair,hb' (closedBall_subset_ball heb hpair)⟩

end Falconer
