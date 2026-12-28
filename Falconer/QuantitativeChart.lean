import Falconer.NormalChartDifferential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform image and uniqueness estimates for coordinate maps close to a linear isomorphism. -/

open Set Metric
open scoped NNReal Topology

namespace Falconer

variable {E F P : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem approximatesLinearOn_of_fderiv_close
    {f : E → F} {L : E →L[ℝ] F} {s : Set E} {c : ℝ≥0}
    (hs : Convex ℝ s) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hc : ∀ x ∈ s, ‖fderiv ℝ f x - L‖ ≤ (c : ℝ)) :
    ApproximatesLinearOn f L s c := by
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_fderiv_le' hd hc hs hy hx

theorem family_chart_unique_preimage
    [CompleteSpace E] (f : P → E → F) (L : E ≃L[ℝ] F)
    {s : Set E} {b : E} {R : ℝ} {c : ℝ≥0}
    (hs : Convex ℝ s) (hR : 0 ≤ R) (hball : closedBall b R ⊆ s)
    (hd : ∀ p x, x ∈ s → DifferentiableAt ℝ (f p) x)
    (hc : ∀ p x, x ∈ s → ‖fderiv ℝ (f p) x - (L : E →L[ℝ] F)‖ ≤ (c : ℝ))
    (hsmall : c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹)
    {z₀ : F} (hcenter : ∀ p, f p b = z₀)
    (p : P) {z : F}
    (hz : z ∈ closedBall z₀ (( (‖(L.symm : F →L[ℝ] E)‖₊ : ℝ)⁻¹ - c) * R)) :
    ∃! x, x ∈ closedBall b R ∧ f p x = z := by
  have ha := approximatesLinearOn_of_fderiv_close hs (hd p) (hc p)
  have hinj := ha.injOn (f' := L) (Or.inr hsmall)
  have hsurj := ha.surjOn_closedBall_of_nonlinearRightInverse L.toNonlinearRightInverse hR hball
  have hz' : z ∈ closedBall (f p b)
      (((L.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - c) * R) := by
    rw [hcenter p]
    exact hz
  obtain ⟨x, hx, hfx⟩ := hsurj hz'
  exact ⟨x, ⟨hx, hfx⟩, fun y hy => hinj (hball hy.1) (hball hx) (hy.2.trans hfx.symm)⟩

theorem family_chart_antilipschitz
    (f : P → E → F) (L : E ≃L[ℝ] F) {s : Set E} {c : ℝ≥0}
    (hs : Convex ℝ s)
    (hd : ∀ p x, x ∈ s → DifferentiableAt ℝ (f p) x)
    (hc : ∀ p x, x ∈ s → ‖fderiv ℝ (f p) x - (L : E →L[ℝ] F)‖ ≤ (c : ℝ))
    (hsmall : c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹) (p : P) :
    AntilipschitzWith (‖(L.symm : F →L[ℝ] E)‖₊⁻¹ - c)⁻¹ (s.restrict (f p)) :=
  (approximatesLinearOn_of_fderiv_close hs (hd p) (hc p)).antilipschitz
    (f' := L) (Or.inr hsmall)

/-- Any fiber differential within the same quantitative error of the
reference has a continuous linear inverse. -/
theorem exists_continuousLinearEquiv_of_norm_sub_le
    [CompleteSpace E] [CompleteSpace F] (L : E ≃L[ℝ] F) (D : E →L[ℝ] F) {c : ℝ≥0}
    (hc : ‖D - (L : E →L[ℝ] F)‖ ≤ (c : ℝ))
    (hsmall : c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹) :
    ∃ T : E ≃L[ℝ] F, (T : E →L[ℝ] F) = D := by
  have ha : ApproximatesLinearOn D (L : E →L[ℝ] F) univ c := by
    intro x _ y _
    rw [← D.map_sub]
    exact ((D - (L : E →L[ℝ] F)).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hi : Function.Injective D :=
    Set.injective_iff_injOn_univ.mpr (ha.injOn (f' := L) (Or.inr hsmall))
  have ho : Function.Surjective D := ha.surjective (f' := L) (Or.inr hsmall)
  have hk : LinearMap.ker (D : E →ₗ[ℝ] F) = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hr : LinearMap.range (D : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.mpr ho
  exact ⟨ContinuousLinearEquiv.ofBijective D hk hr, ContinuousLinearEquiv.coe_ofBijective D hk hr⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- When applied to a gradient in a small pole chart, this gives a linear
lower bound away from a critical point, and rules out any second zero. -/
theorem norm_sub_le_mul_norm_of_chart_zero
    {G : E → F} {s : Set E} {K : ℝ≥0}
    (hG : AntilipschitzWith K (s.restrict G))
    {x q : E} (hx : x ∈ s) (hq : q ∈ s) (hzero : G q = 0) :
    ‖x - q‖ ≤ (K : ℝ) * ‖G x‖ := by
  have h := hG.le_mul_dist ⟨x, hx⟩ ⟨q, hq⟩
  change dist x q ≤ (K : ℝ) * dist (G x) (G q) at h
  simpa only [dist_eq_norm, hzero, sub_zero] using h

/-- Quantitative fiber closeness suffices for a jointly smooth local inverse.
The parameter derivative is unrestricted. -/
theorem exists_joint_local_inverse_of_fiber_close
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [CompleteSpace E] [CompleteSpace F]
    (f : P × E → F) (p : P × E) (L : E ≃L[ℝ] F)
    {D : (P × E) →L[ℝ] F} {n : WithTop ℕ∞} {c : ℝ≥0} (hn : 1 ≤ n)
    (hf : ContDiffAt ℝ n f p) (hD : HasFDerivAt f D p)
    (hc : ‖D.comp (ContinuousLinearMap.inr ℝ P E) - (L : E →L[ℝ] F)‖ ≤ (c : ℝ))
    (hsmall : c < ‖(L.symm : F →L[ℝ] E)‖₊⁻¹) :
    ∃ e : PartialHomeomorph (P × E) (P × F),
      p ∈ e.source ∧ (p.1, f p) ∈ e.target ∧
      (e : P × E → P × F) = (fun z => (z.1, f z)) ∧
      ContDiffAt ℝ n e.symm (p.1, f p) ∧ ∀ y ∈ e.target, (e.symm y).1 = y.1 := by
  obtain ⟨T, hT⟩ := exists_continuousLinearEquiv_of_norm_sub_le
    L (D.comp (ContinuousLinearMap.inr ℝ P E)) hc hsmall
  apply exists_joint_local_inverse_of_fiber_derivative f p T hn hf hD
  intro u
  change ((D.comp (ContinuousLinearMap.inr ℝ P E)) u) = (T : E →L[ℝ] F) u
  rw [hT]

/-- Local parameter-retaining inverses agree with a chosen inverse on a
common open target whenever the fiber map is injective on the open source. -/
theorem contDiffOn_chosen_joint_inverse
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [CompleteSpace E] [CompleteSpace F]
    (f : P × E → F) (g : P × F → P × E)
    {S : Set E} {U : Set (P × F)} (hS : IsOpen S) (hU : IsOpen U)
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hG : ∀ y ∈ U, (g y).1 = y.1 ∧ (g y).2 ∈ S ∧ f (g y) = y.2)
    (hinj : ∀ p, InjOn (fun x => f (p,x)) S)
    (hf : ∀ y ∈ U, ContDiffAt ℝ n f (g y))
    (hD : ∀ y ∈ U, ∃ (D : (P × E) →L[ℝ] F) (L : E ≃L[ℝ] F),
      HasFDerivAt f D (g y) ∧ ∀ u : E, D (0,u) = L u) :
    ContDiffOn ℝ n g U := by
  intro y hy
  obtain ⟨D, L, hd, hL⟩ := hD y hy
  obtain ⟨e, heSrc, het, hef, hes, hep⟩ :=
    exists_joint_local_inverse_of_fiber_derivative f (g y) L hn (hf y hy) hd hL
  have hgy : ((g y).1, f (g y)) = y := Prod.ext (hG y hy).1 (hG y hy).2.2
  rw [hgy] at het hes
  have heg : e.symm y = g y := by
    have hey : e (g y) = y := (congrFun hef (g y)).trans hgy
    exact (congrArg e.symm hey.symm).trans (e.left_inv heSrc)
  have hmem : ∀ᶠ z in 𝓝 y, (e.symm z).2 ∈ S :=
    hes.continuousAt.snd (hS.mem_nhds (by
      change (e.symm y).2 ∈ S
      rw [heg]
      exact (hG y hy).2.1))
  apply (hes.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hU.mem_nhds hy, e.open_target.mem_nhds het, hmem] with z hz hzt hzs
  have h₁ := (hG z hz).1.trans (hep z hzt).symm
  have h₂ : f (e.symm z) = z.2 := by
    have he := e.right_inv hzt
    rw [show e (e.symm z) = ((e.symm z).1, f (e.symm z)) from congrFun hef _] at he
    exact congrArg Prod.snd he
  refine Prod.ext h₁ (hinj z.1 (hG z hz).2.1 hzs ?_)
  change f (z.1, (g z).2) = f (z.1, (e.symm z).2)
  calc
    f (z.1, (g z).2) = f (g z) :=
      congrArg f (Prod.ext (hG z hz).1.symm rfl)
    _ = z.2 := (hG z hz).2.2
    _ = f (e.symm z) := h₂.symm
    _ = f (z.1, (e.symm z).2) :=
      congrArg f (Prod.ext (hep z hzt) rfl)

end Falconer
