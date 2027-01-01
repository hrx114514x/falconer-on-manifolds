import Falconer.SmoothPatchLogBounds
import Falconer.IntrinsicCollarConstruction

/-! Common compact collars and uniform metric/logarithmic radius bounds
for the actual inverse geodesic chart. The support ball is chosen only
after all outer bounds and a safe source radius have been fixed. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Positive metric radius for distinct endpoints follows from the
genuine inverse equations, even before identifying the intrinsic distance. -/
theorem smoothPatch_log_radius_pos {G : E → E →L[ℝ] E} (Exp Log : E × E → E)
    {x y : E} (hxy : x ≠ y) (hp : ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hz : Exp (x,0) = x) (hinv : Exp (x,Log (x,y)) = y) :
    0 < coordinateMetricSpeed G x (Log (x,y)) := by
  apply Real.sqrt_pos.2
  apply hp
  intro he
  rw [he,hz] at hinv
  exact hxy hinv

/-- The actual uniform Lipschitz and metric speed comparison, plus
shrinking to the longer-radius input, are obtained simultaneously.
The external safe source radius R₀ can be the radius supplied by the
signed-ray shift collar. -/
theorem smoothPatch_metric_local_bounds
    {G : E → E →L[ℝ] E} {S T : Set (E × E)} {W : Set E}
    (Exp Log : E × E → E) (x₀ : E)
    (hS : IsOpen S) (hT : IsOpen T) (hW : IsOpen W)
    (hS0 : (x₀,0) ∈ S) (hT0 : (x₀,x₀) ∈ T) (hW0 : x₀ ∈ W)
    (hE : ContDiffOn ℝ ∞ Exp S) (hL : ContDiffOn ℝ ∞ Log T)
    (hG : ContinuousOn G W)
    (hp : ∀ x ∈ W, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hzero : ∀ x, (x,0) ∈ S → Exp (x,0) = x)
    (hRight : ∀ p ∈ T, Exp (p.1,Log p) = p.2)
    (hLeft : ∀ p ∈ S, Log (p.1,Exp p) = p.2)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ A > (0 : ℝ), ∃ B > (0 : ℝ),
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ε < R₀ ∧ δ ≤ ε ∧
      closedBall (x₀,(0:E)) ε ⊆ S ∧ closedBall (x₀,x₀) ε ⊆ T ∧
      closedBall x₀ ε ⊆ W ∧
      (∀ x ∈ closedBall x₀ ε, ∀ u ∈ closedBall (0:E) ε, ∀ v ∈ closedBall (0:E) ε,
        dist (Exp (x,u)) (Exp (x,v)) ≤ A*dist u v) ∧
      (∀ x ∈ closedBall x₀ ε, ∀ u ∈ closedBall x₀ ε, ∀ v ∈ closedBall x₀ ε,
        dist (Log (x,u)) (Log (x,v)) ≤ B*dist u v) ∧
      (∀ x ∈ closedBall x₀ ε, ∀ v, m*‖v‖ ≤ coordinateMetricSpeed G x v ∧
        coordinateMetricSpeed G x v ≤ M*‖v‖) ∧
      (∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ, x ≠ y →
        0 < coordinateMetricSpeed G x (Log (x,y))) ∧
      ∀ x ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ, ∀ z ∈ closedBall x₀ δ,
        let ρ := fun x y => coordinateMetricSpeed G x (Log (x,y))
        0 < ρ y x → ∀ t : ℝ, |t| ≤ 1 →
        let v := max (ρ y x) (ρ y z) • ((ρ y x)⁻¹ • Log (y,x))
        (y,t • v) ∈ closedBall (x₀,(0:E)) ε ∧
          Exp (y,t • v) ∈ ball x₀ ε := by
  obtain ⟨c,hc,hcW⟩ := Metric.isOpen_iff.mp hW x₀ hW0
  obtain ⟨r,hr,A,hA,B,hB,hs,ht,hLipE,hLipL⟩ :=
    smoothPatch_local_exp_log_lipschitz Exp Log hS hT hE hL x₀ hS0 hT0
  let ε := min r (min (c/2) (R₀/2))
  have hε : 0 < ε := lt_min hr (lt_min (half_pos hc) (half_pos hR₀))
  have hεr : ε ≤ r := min_le_left _ _
  have hεc : ε < c := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hc)
  have hεR : ε < R₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR₀)
  have hSε : closedBall (x₀,(0:E)) ε ⊆ S := (closedBall_subset_closedBall hεr).trans hs
  have hTε : closedBall (x₀,x₀) ε ⊆ T := (closedBall_subset_closedBall hεr).trans ht
  have hWε : closedBall x₀ ε ⊆ W := (closedBall_subset_ball hεc).trans hcW
  obtain ⟨m,hm,M,hM,hcmp⟩ := coordinateMetricSpeed_bounds_of_compact_positive
    (isCompact_closedBall x₀ ε) (hG.mono hWε) (fun x hx => hp x (hWε hx))
  have hL0 : Log (x₀,x₀) = 0 := by
    simpa [hzero x₀ hS0] using hLeft (x₀,0) hS0
  let ρ : E × E → ℝ := fun p => coordinateMetricSpeed G p.1 (Log p)
  obtain ⟨δ,hδ,hδ',hsmall⟩ := smoothPatch_scaled_log_exp_small Exp Log ρ x₀
    (hE.continuousOn.continuousAt (hS.mem_nhds hS0)) (hzero x₀ hS0)
    (hL.continuousOn.continuousAt (hT.mem_nhds hT0)) hL0
    hε hm hM hε hε (fun x hx y _ => hcmp x hx (Log (x,y)))
  have hδε : δ ≤ ε := hδ'.trans (min_le_left _ _)
  have hsub {p : E} : closedBall p ε ⊆ closedBall p r := closedBall_subset_closedBall hεr
  refine ⟨ε,hε,δ,hδ,A,hA,B,hB,m,hm,M,hM,hεR,hδε,hSε,hTε,hWε,
    fun x hx u hu v hv => hLipE x (hsub hx) u (hsub hu) v (hsub hv),
    fun x hx u hu v hv => hLipL x (hsub hx) u (hsub hu) v (hsub hv),
    hcmp,?_,?_⟩
  · intro x hx y hy hxy
    have hxe := closedBall_subset_closedBall hδε hx
    have hye := closedBall_subset_closedBall hδε hy
    apply smoothPatch_log_radius_pos Exp Log hxy (hp x (hWε hxe))
    · apply hzero
      apply hSε
      rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_self]
      exact ⟨mem_closedBall.mp hxe,hε.le⟩
    · apply hRight (x,y)
      apply hTε
      rw [mem_closedBall,Prod.dist_eq,max_le_iff]
      exact ⟨mem_closedBall.mp hxe,mem_closedBall.mp hye⟩
  · exact hsmall

end Falconer
