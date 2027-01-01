import Falconer.ActualRejectedFrameCompact
import Falconer.ActualRejectedNormedChart

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform physical paired slope identity for a fixed genuine frame.
The full parameter derivative is evaluated only on the coordinate
direction; pole and frame are held fixed. -/
theorem actualGraphFrameSlope_pair_apply
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (q : E) (T : V→ₗᵢ[ℝ] E) (e : ℝ) (x y : E) (a v : V)
    (hx : (e,(gnomonicChart q T a,x))∈U) (hy : (e,(gnomonicChart q T a,y))∈U) :
    (rejectedChartSlope ψ (gnomonicChart q T) e x a -
      rejectedChartSlope ψ (gnomonicChart q T) e y a) v =
    (rejectedNormedChartSlope ψ actualGraphFrameChart e x ((q,T.toContinuousLinearMap),a) -
      rejectedNormedChartSlope ψ actualGraphFrameChart e y ((q,T.toContinuousLinearMap),a)) ((0,0),v) := by
  let g := actualGraphFrameChart (E:=E) (V:=V)
  let p : ActualGraphFrame E V × V := ((q,T.toContinuousLinearMap),a)
  let w : ActualGraphFrame E V × V := ((0,0),v)
  have hd₁ := actualRejected_slice_hasDerivAt hU hψ (gnomonicChart q T)
    (gnomonicChart_contDiff q T) e x y a v 0 (by simpa using hx) (by simpa using hy)
  have hd₂ := actualRejectedNormed_slice_hasDerivAt hU hψ g actualGraphFrameChart_contDiff
    e x y p w 0 (by simpa [g,p,w,actualGraphFrameChart_eq] using hx)
    (by simpa [g,p,w,actualGraphFrameChart_eq] using hy)
  have he : (fun t : ℝ => e*(ψ (e,(g (p+t • w),x))-ψ (e,(g (p+t • w),y)))) =
      fun t => e*(ψ (e,(gnomonicChart q T (a+t • v),x))-ψ (e,(gnomonicChart q T (a+t • v),y))) := by
    funext t
    simp [p,w,g,actualGraphFrameChart_eq]
  rw [he] at hd₂
  simpa [p,w,g] using hd₁.unique hd₂

/-- Compact varying actual frames give a uniform derivative-drift
constant for all poles and orthogonal tangent frames, with no
artificial zero-direction convex hull. -/
theorem actualRejectedChartSlope_drift_uniform_frame
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w : E, ‖w‖=1 → ∀ x∈S, (e,(w,x))∈U) :
    ∃ C ≥ (0:ℝ), ∀ q:E, ‖q‖=1 → ∀ T:V→ₗᵢ[ℝ] E, (∀ v, ⟪q,T v⟫_ℝ=0) →
      ∀ e∈I, ∀ a∈closedBall (0:V) 1, ∀ a₀∈closedBall (0:V) 1,
      ∀ x∈S, ∀ y∈S, ∀ x₀∈S, ∀ y₀∈S,
      ‖(rejectedChartSlope ψ (gnomonicChart q T) e x a-rejectedChartSlope ψ (gnomonicChart q T) e y a) -
        (rejectedChartSlope ψ (gnomonicChart q T) e x₀ a₀-rejectedChartSlope ψ (gnomonicChart q T) e y₀ a₀)‖ ≤
        C*(‖e • x-e • x₀‖+‖e • y-e • y₀‖+‖e • x₀-e • y₀‖*‖a-a₀‖) := by
  let W := (actualGraphFrameSet : Set (ActualGraphFrame E V)) ×ˢ closedBall (0:V) 1
  let g := actualGraphFrameChart (E:=E) (V:=V)
  have hW : IsCompact W := actualGraphFrameSet_compact.prod (isCompact_closedBall _ _)
  have hG (e : ℝ) (he : e∈I) (a : ActualGraphFrame E V × V) (ha : a∈W)
      (x : E) (hx : x∈S) : (e,(g a,x))∈U :=
    hdom e he _ (actualGraphFrameChart_unit a ha.1) x hx
  obtain ⟨C,hC,HC⟩ := actualRejectedNormedChartSlope_drift_nonconvex hU hψ g
    actualGraphFrameChart_contDiff hI hW hS hcS hG
  refine ⟨C,hC,?_⟩
  intro q hq T hT e he a ha a₀ ha₀ x hx y hy x₀ hx₀ y₀ hy₀
  let p := (q,T.toContinuousLinearMap)
  have hp : p∈actualGraphFrameSet := actualGraphFrame_mem q hq T hT
  have H := HC e he (p,a) ⟨hp,ha⟩ (p,a₀) ⟨hp,ha₀⟩ x hx y hy x₀ hx₀ y₀ hy₀
  have hdist : ‖(p,a)-(p,a₀)‖=‖a-a₀‖ := by simp [Prod.norm_def,max_eq_right (norm_nonneg _)]
  rw [hdist] at H
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [ContinuousLinearMap.sub_apply]
  let L := (rejectedNormedChartSlope ψ g e x (p,a)-rejectedNormedChartSlope ψ g e y (p,a)) -
    (rejectedNormedChartSlope ψ g e x₀ (p,a₀)-rejectedNormedChartSlope ψ g e y₀ (p,a₀))
  have Hx : (e,(gnomonicChart q T a,x))∈U := hdom e he _ (norm_gnomonicChart q T hq hT a) x hx
  have Hy : (e,(gnomonicChart q T a,y))∈U := hdom e he _ (norm_gnomonicChart q T hq hT a) y hy
  have Hx₀ : (e,(gnomonicChart q T a₀,x₀))∈U := hdom e he _ (norm_gnomonicChart q T hq hT a₀) x₀ hx₀
  have Hy₀ : (e,(gnomonicChart q T a₀,y₀))∈U := hdom e he _ (norm_gnomonicChart q T hq hT a₀) y₀ hy₀
  have h₁ := actualGraphFrameSlope_pair_apply hU hψ q T e x y a v Hx Hy
  have h₂ := actualGraphFrameSlope_pair_apply hU hψ q T e x₀ y₀ a₀ v Hx₀ Hy₀
  simp only [ContinuousLinearMap.sub_apply] at h₁ h₂
  rw [h₁,h₂]
  change ‖L ((0,0),v)‖≤_
  have hn : ‖(((0,0),v) : ActualGraphFrame E V × V)‖=‖v‖ := by
    simp [Prod.norm_def,max_eq_right (norm_nonneg _)]
  exact (L.le_opNorm ((0,0),v)).trans (by rw [hn]; exact mul_le_mul_of_nonneg_right H (norm_nonneg _))

/-- All genuine frame parameters, all unit longitudinal axes, and all
transverse lines in the enlarged cap fit a single compact paired
physical derivative bound. -/
theorem actualRejected_scalar_IBP_jet_uniform_frame
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w : E, ‖w‖=1 → ∀ x∈S, (e,(w,x))∈U) :
    ∃ Q:ℕ→ℝ, (∀ j,0≤Q j) ∧ ∀ q:E, ‖q‖=1 → ∀ T:V→ₗᵢ[ℝ] E,
      (∀ v, ⟪q,T v⟫_ℝ=0) →
      ∀ e∈I, ∀ x∈S, ∀ y∈S, ∀ z:V, ‖z‖≤1 → ∀ v:V, ‖v‖=1 → ∀ t∈Icc (-1:ℝ) 1,
      ∀ τ>0, ∀ W≥1, ‖e • x-e • y‖/τ≤W → ∀ j>0,
      ‖iteratedFDeriv ℝ j (deriv (fun t =>
        e*(ψ (e,(gnomonicChart q T (z+t • v),x))-ψ (e,(gnomonicChart q T (z+t • v),y))))) t‖≤τ*(Q j*W^j) := by
  let K₀ := (I ×ˢ (((actualGraphFrameSet : Set (ActualGraphFrame E V)) ×ˢ closedBall (0:V) 1) ×ˢ
    sphere (0:V) 1)) ×ˢ Icc (-1:ℝ) 1
  let f (p : (ℝ × (ActualGraphFrame E V × V) × V) × ℝ) :
      (ℝ × (ActualGraphFrame E V × V) × (ActualGraphFrame E V × V)) × ℝ :=
    ((p.1.1,p.1.2.1,((0,0),p.1.2.2)),p.2)
  let K := f '' K₀
  have hK₀ : IsCompact K₀ := (hI.prod ((actualGraphFrameSet_compact.prod
    (isCompact_closedBall _ _)).prod (isCompact_sphere _ _))).prod isCompact_Icc
  have hf : Continuous f := by unfold f; fun_prop
  have hK : IsCompact K := hK₀.image hf
  let g := actualGraphFrameChart (E:=E) (V:=V)
  have hGK : ∀ p∈K,∀ x∈S,(p.1.1,(g (p.1.2.1+p.2 • p.1.2.2),x))∈U := by
    rintro p ⟨z,hz,rfl⟩ x hx
    apply hdom _ hz.1.1 _ _ x hx
    apply actualGraphFrameChart_unit
    simpa [f] using hz.1.2.1.1
  obtain ⟨Q,hQ,HQ⟩ := actualRejectedNormed_scalar_IBP_jet_budget hU hψ g
    actualGraphFrameChart_contDiff hK hS hcS hGK
  refine ⟨Q,hQ,?_⟩
  intro q hq T hT e he x hx y hy z hz v hv t ht τ hτ W hW hxy j hj
  let p := ((e,((q,T.toContinuousLinearMap),z),v),t)
  have hp : p∈K₀ := ⟨⟨he,⟨⟨actualGraphFrame_mem q hq T hT,
    by simpa [mem_closedBall,dist_zero_right] using hz⟩,
    by simpa [mem_sphere,dist_zero_right] using hv⟩⟩,ht⟩
  have h := HQ j hj (f p) ⟨p,hp,rfl⟩ x hx y hy τ hτ W hW hxy
  simpa [f,p,g,actualGraphFrameChart_eq] using h

end
end Falconer
