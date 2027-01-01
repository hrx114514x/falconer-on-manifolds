import Falconer.ZoomGnomonicHessian
import Falconer.GnomonicCapCoordinates
import Falconer.NormalizedSegmentOdd
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Criticality of a chosen compact-sphere maximizer on a fixed gnomonic
frame. There is no differentiation of the argmax selection. -/
open Set Filter
open scoped InnerProductSpace Topology
namespace Falconer
set_option linter.unusedSectionVars false

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem gnomonic_fderiv_zero_of_unit_max (f : E → ℝ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (horth : ∀ u, ⟪e,T u⟫_ℝ = 0) (z : V)
    (hmax : ∀ w : E, ‖w‖ = 1 → f w ≤ f (gnomonicChart e T z)) :
    fderiv ℝ (fun u => f (gnomonicChart e T u)) z = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  filter_upwards with u
  exact hmax _ (norm_gnomonicChart e T he horth u)

theorem zoomGnomonic_fderiv_zero_of_unit_max (Ψ : ℝ × (E × E) → ℝ)
    (ε : ℝ) (e : E) (T : V →ₗᵢ[ℝ] E) (y : E) (t : ℝ)
    (he : ‖e‖ = 1) (horth : ∀ u, ⟪e,T u⟫_ℝ = 0) (z : V)
    (hmax : ∀ w : E, ‖w‖ = 1 →
      zoomSegmentPhase Ψ (ε,((w,y),(t,e))) ≤
        zoomSegmentPhase Ψ (zoomGnomonicInput (ε,((e,T.toContinuousLinearMap),(y,t)),z))) :
    fderiv ℝ (fun u =>
      zoomSegmentPhase Ψ (zoomGnomonicInput (ε,((e,T.toContinuousLinearMap),(y,t)),u))) z = 0 :=
  gnomonic_fderiv_zero_of_unit_max
    (fun w => zoomSegmentPhase Ψ (ε,((w,y),(t,e)))) e T he horth z hmax

/-- Uniform C⁰ closeness to the flat angular phase places an actual
sphere maximum in the fixed positive gnomonic cap. Its height is positive,
and its coordinate is a genuine stationary witness there. -/
theorem exists_zoomGnomonic_positive_witness [CompleteSpace E]
    (Ψ : ℝ × (E × E) → ℝ) (ε : ℝ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (y : E) (t : ℝ) (he : ‖e‖ = 1) (horth : ∀ u, ⟪e,T u⟫_ℝ = 0)
    (honto : ∀ w : E, ⟪e,w⟫_ℝ = 0 → ∃ u, T u = w)
    {ρ b : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/2) (hbρ : 4*b < ρ^2) (hb : b < 1)
    (hC : ContinuousOn (fun w => zoomSegmentPhase Ψ (ε,((w,y),(t,e))))
      (Metric.sphere (0 : E) 1))
    (hflat : ∀ w, ‖w‖ = 1 →
      |zoomSegmentPhase Ψ (ε,((w,y),(t,e))) - ⟪w,e⟫_ℝ| ≤ b) :
    ∃ z : V, ‖z‖ ≤ (8/7:ℝ)*ρ ∧
      0 < zoomSegmentPhase Ψ (zoomGnomonicInput (ε,((e,T.toContinuousLinearMap),(y,t)),z)) ∧
      (∀ w, ‖w‖ = 1 → zoomSegmentPhase Ψ (ε,((w,y),(t,e))) ≤
        zoomSegmentPhase Ψ (zoomGnomonicInput (ε,((e,T.toContinuousLinearMap),(y,t)),z))) ∧
      fderiv ℝ (fun u => zoomSegmentPhase Ψ
        (zoomGnomonicInput (ε,((e,T.toContinuousLinearMap),(y,t)),u))) z = 0 := by
  let f : E → ℝ := fun w => zoomSegmentPhase Ψ (ε,((w,y),(t,e)))
  have hn (w : E) : w ∈ Metric.sphere (0 : E) 1 ↔ ‖w‖ = 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    ⟨e,(hn e).mpr he⟩ hC
  have hp : f e ≤ f w := hm ((hn e).mpr he)
  have hC₀ := norm_sub_lt_of_linear_preferred ((hn w).mp hw) he hρ hbρ hflat hp
  obtain ⟨z,hz,hzn⟩ := exists_gnomonicCoord_of_chord e T he horth honto
    ((hn w).mp hw) hρ' hC₀.le
  have hz' : zoomSegmentPhase Ψ (zoomGnomonicInput (ε,((e,T.toContinuousLinearMap),(y,t)),z)) = f w := by
    change f (gnomonicChart e T z) = f w
    rw [hz]
  have hpos : 0 < f w := by
    have hc := (abs_le.mp (hflat e he)).1
    rw [real_inner_self_eq_norm_sq,he,one_pow] at hc
    change -b ≤ f e - 1 at hc
    linarith
  refine ⟨z,hzn,hz'.symm ▸ hpos,fun q hq => ?_,?_⟩
  · rw [hz']
    exact hm ((hn q).mpr hq)
  · apply zoomGnomonic_fderiv_zero_of_unit_max Ψ ε e T y t he horth z
    intro u hu
    rw [hz']
    exact hm ((hn u).mpr hu)

/-- Thicken Hessian control at a fixed parameter over a compact fiber.
This step allows analytic variation in an open parameter neighborhood
without asserting that the manifold of orthonormal frames is open. -/
theorem exists_open_parameter_of_compact_strict_bound
    {P A : Type*} [TopologicalSpace P] [TopologicalSpace A]
    {U : Set (P × A)} {K : Set A} {p : P} {F : P × A → ℝ} {τ : ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hF : ContinuousOn F U)
    (hsub : ({p} : Set P) ×ˢ K ⊆ U) (hτ : ∀ a ∈ K, F (p,a) < τ) :
    ∃ W : Set P, IsOpen W ∧ p ∈ W ∧ W ×ˢ K ⊆ U ∧
      ∀ q ∈ W, ∀ a ∈ K, F (q,a) < τ := by
  have hS : IsOpen (U ∩ F ⁻¹' Iio τ) :=
    hF.isOpen_inter_preimage hU isOpen_Iio
  have hp : ({p} : Set P) ×ˢ K ⊆ U ∩ F ⁻¹' Iio τ := by
    rintro ⟨q,a⟩ hy
    have hqp : q = p := hy.1
    exact ⟨hsub hy, hqp.symm ▸ hτ a hy.2⟩
  obtain ⟨W,Z,hW,_,hpW,hKZ,hWZ⟩ := generalized_tube_lemma isCompact_singleton hK hS hp
  have h := (Set.prod_mono Subset.rfl hKZ).trans hWZ
  exact ⟨W,hW,hpW (mem_singleton p),h.trans inter_subset_left,
    fun q hq a ha => (h ⟨hq,ha⟩).2⟩

end Falconer
