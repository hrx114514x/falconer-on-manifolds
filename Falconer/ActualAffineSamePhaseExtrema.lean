import Falconer.ActualAngularExtrema
import Falconer.ActualIntrinsicRay
open Set Metric Filter ChartedSpace
open scoped ContDiff InnerProductSpace Topology Manifold
namespace Falconer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Full signed extrema of the SAME actual intrinsic phase from its
radial invariance, oddness and critical-path identity. -/
theorem actualAffineIntrinsic_same_phase_signed_extrema
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] (z : M) (Q : M→E→ℝ) (scale : ℝ) (o:E) (Lnorm:E≃L[ℝ] E)
    {O C : Set E} (hO : IsOpen O) (hOC : O⊆C) (hC₀ : ∀ w∈C, w≠0)
    (hSphere : ∀ w:E, ‖w‖=1 → w∈O) (hnz : ∃ w:E, ‖w‖≠0)
    {r : ℝ} (hr : 0<r) (Φ : E×E→ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢball (0:E) (9*r)))
    (hinv : ∀ w w' x, w∈O → w'∈O → x∈ball (0:E) (9*r) →
      radialNormalize w'=radialNormalize w → Φ (w',x)=Φ (w,x))
    (hodd : ∀ w x, w∈O → -w∈O → x∈ball (0:E) (9*r) → Φ (-w,x)= -Φ (w,x))
    (hcrit : ∀ w∈O, ‖w‖=1 → ∀ x∈closedBall (0:E) r, ∀ y∈closedBall (0:E) r,
      fderiv ℝ (fun u => Φ (u,y)-Φ (u,x)) w=0 →
      sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y)) =>
        scale * path.length) '' univ)=|Φ (w,y)-Φ (w,x)|) :
    ∀ x∈closedBall (0:E) r, ∀ y∈closedBall (0:E) r,
      let D := sInf ((fun path : IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y)) =>
        scale * path.length) '' univ)
      let f := fun q => Φ (q,y)-Φ (q,x)
      ∃ w:E, ‖w‖=1 ∧ f w=D ∧ f (-w)= -D ∧ ∀ q:E, ‖q‖=1 → -D≤f q ∧ f q≤D := by
  intro x hx y hy
  dsimp only
  have hsmall : closedBall (0:E) r⊆ball 0 (9*r) := closedBall_subset_ball (by linarith)
  have hx' := hsmall hx
  have hy' := hsmall hy
  let f : E→ℝ := fun q => Φ (q,y)-Φ (q,x)
  have hf : ContDiffOn ℝ ∞ f O := by
    apply ContDiffOn.sub
    · exact hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq => ⟨hq,hy'⟩)
    · exact hΦ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq => ⟨hq,hx'⟩)
  have hunit (q:E) (hq : ‖q‖≠0) : ‖radialNormalize q‖=1 := by
    change ‖(‖q‖⁻¹:ℝ) • q‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hq]
  have hnunit (q:E) (hq : ‖q‖=1) : radialNormalize q=q := by
    change (‖q‖⁻¹:ℝ) • q=q
    rw [hq,inv_one,one_smul]
  obtain ⟨u,hu⟩ := hnz
  refine exists_angular_signed_extrema f _ (radialNormalize u) (hunit u hu)
    (hf.continuousOn.mono (fun q hq => hSphere q hq)) ?_ ?_ (fderiv ℝ f) ?_ ?_
  · intro q hq
    have hneg := hSphere (-q) (by simpa only [norm_neg] using hq)
    dsimp [f]
    rw [hodd q y (hSphere q hq) hneg hy',hodd q x (hSphere q hq) hneg hx']
    ring
  · intro w hw
    filter_upwards [hO.mem_nhds (hSphere w hw)] with q hq
    have hq' := hunit q (norm_ne_zero_iff.mpr (hC₀ q (hOC hq)))
    have heq := hnunit (radialNormalize q) hq'
    change f q=f (radialNormalize q)
    dsimp [f]
    rw [hinv q (radialNormalize q) y hq (hSphere _ hq') hy' heq,
      hinv q (radialNormalize q) x hq (hSphere _ hq') hx' heq]
  · intro q hq
    exact (hf.differentiableOn (by simp) q (hSphere q hq)).differentiableAt
      (hO.mem_nhds (hSphere q hq)) |>.hasFDerivAt
  · intro q hq hd
    exact (hcrit q (hSphere q hq) hq x hx y hy hd).symm
end Falconer
