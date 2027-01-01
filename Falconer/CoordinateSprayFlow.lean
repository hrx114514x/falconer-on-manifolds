import Falconer.CoordinateMetricInverse
import Falconer.FlowLocal

/-! The pinned Lean 4.19 smooth flow applied to the concrete metric spray. -/
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

noncomputable def metricSprayCoefficient (G : E → E →L[ℝ] E) (x : E) :
    E →L[ℝ] E →L[ℝ] E :=
  coordinateChristoffel (G x).inverse (fderiv ℝ G x)

noncomputable def metricSprayField (G : E → E →L[ℝ] E) (p : E × E) : E × E :=
  (p.2, -metricSprayCoefficient G p.1 p.2 p.2)

theorem contDiffOn_metricSprayField {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) :
    ContDiffOn ℝ ∞ (metricSprayField G) (U ×ˢ (univ : Set E)) := by
  have hC : ContDiffOn ℝ ∞ (fun p : E × E ↦ metricSprayCoefficient G p.1)
      (U ×ˢ (univ : Set E)) :=
    (contDiffOn_metric_coordinateChristoffel hU hG hp).comp contDiff_fst.contDiffOn
      (fun _ hx ↦ hx.1)
  exact contDiff_snd.contDiffOn.prodMk
    (((hC.clm_apply contDiff_snd.contDiffOn).clm_apply contDiff_snd.contDiffOn).neg)

/-- A jointly smooth local flow for the actual coordinate spray of any
positive metric operator field on a finite-dimensional Euclidean chart. -/
theorem exists_smooth_metricSprayFlow {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ r > (0 : ℝ), ∃ F : ℝ × (E × E) → E × E,
      ContDiffOn ℝ ∞ F (Ioo (-r) r ×ˢ ball (x₀,0) r) ∧
      (∀ p ∈ ball (x₀,0) r, F (0,p) = p ∧
        ∀ t ∈ Ioo (-r) r, (F (t,p)).1 ∈ U ∧
          HasDerivAt (fun s : ℝ ↦ (F (s,p)).1) (F (t,p)).2 t ∧
          HasDerivAt (fun s : ℝ ↦ (F (s,p)).2)
            (-metricSprayCoefficient G (F (t,p)).1 (F (t,p)).2 (F (t,p)).2) t) := by
  obtain ⟨r,hr,F,hF,H⟩ :=
    exists_contDiffOn_coordinate_flow (hU.prod isOpen_univ)
      (contDiffOn_metricSprayField hU hG hp) (x₀ := (x₀,(0:E))) ⟨hx,mem_univ _⟩
  refine ⟨r,hr,F,hF,fun p hp' ↦ ⟨(H p hp').1,?_⟩⟩
  intro t ht
  obtain ⟨hU',hD⟩ := (H p hp').2 t ht
  have ha := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t hD
  have hb := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t hD
  exact ⟨hU'.1,ha,hb⟩

end Falconer
