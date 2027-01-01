import Falconer.MetricSpeedComparison
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
open Set MeasureTheory Metric
open scoped NNReal ENNReal InnerProductSpace ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A positive symmetric tangent metric admits an actual invertible
linear normalization, via its real positive orthonormal eigenbasis. -/
theorem exists_positive_metric_linear_normalizer
    (G : E→L[ℝ] E)
    (hp : ∀ v:E,v≠0→0<⟪G v,v⟫_ℝ)
    (hS : ∀ v w:E,⟪G v,w⟫_ℝ=⟪G w,v⟫_ℝ) :
    ∃ L : E≃L[ℝ] E,∀ v w:E,⟪G (L v),L w⟫_ℝ=⟪v,w⟫_ℝ := by
  let n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E=n := rfl
  have hsym : G.toLinearMap.IsSymmetric := fun v w=>
    (hS v w).trans (real_inner_comm _ _)
  let b := hsym.eigenvectorBasis hn
  let lam := hsym.eigenvalues hn
  have hlam (i:Fin n) : 0<lam i := by
    have h := hp (b i) (b.toBasis.ne_zero i)
    have he : G (b i)=lam i • b i := hsym.apply_eigenvectorBasis hn i
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,b.norm_eq_one] at h
    simpa using h
  let a := fun i:Fin n=>(Real.sqrt (lam i))⁻¹
  have ha (i:Fin n) : 0<a i := inv_pos.mpr (Real.sqrt_pos.mpr (hlam i))
  have hpay (i:Fin n) : lam i*a i*a i=1 := by
    have hs := Real.sq_sqrt (hlam i).le
    dsimp [a]
    field_simp [(Real.sqrt_pos.mpr (hlam i)).ne'] <;> nlinarith
  let V := EuclideanSpace ℝ (Fin n)
  let D : V→ₗ[ℝ] V :=
    {toFun := fun x i=>a i*x i
     map_add' := by intro x y; ext i; change a i*(x i+y i)=a i*x i+a i*y i; ring
     map_smul' := by intro c x; ext i; change a i*(c*x i)=c*(a i*x i); ring}
  let L₀ : E→ₗ[ℝ] E := b.repr.symm.toLinearEquiv.toLinearMap.comp
    (D.comp b.repr.toLinearEquiv.toLinearMap)
  have hcoord (v:E) (i:Fin n) : b.repr (L₀ v) i=a i*b.repr v i := by
    change b.repr (b.repr.symm (D (b.repr v))) i=_
    rw [b.repr.apply_symm_apply]
    rfl
  have hinj : Function.Injective L₀ := by
    intro v w h
    apply b.repr.injective
    ext i
    have he := congrArg (fun x:E=>b.repr x i) h
    change b.repr (L₀ v) i=b.repr (L₀ w) i at he
    rw [hcoord,hcoord] at he
    exact mul_left_cancel₀ (ha i).ne' he
  let L := (LinearEquiv.ofInjectiveEndo L₀ hinj).toContinuousLinearEquiv
  refine ⟨L,?_⟩
  intro v w
  change ⟪G (L₀ v),L₀ w⟫_ℝ=⟪v,w⟫_ℝ
  rw [← b.repr.inner_map_map (G (L₀ v)) (L₀ w),←b.repr.inner_map_map v w,
    EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, b.repr (L₀ w) i * b.repr (G (L₀ v)) i) =
    ∑ i,b.repr w i*b.repr v i
  apply Finset.sum_congr rfl
  intro i _
  have hEig : b.repr (G (L₀ v)) i=lam i*b.repr (L₀ v) i :=
    hsym.eigenvectorBasis_apply_self_apply hn (L₀ v) i
  rw [hcoord,hEig,hcoord]
  calc
    _ = (lam i*a i*a i)*(b.repr w i*b.repr v i) := by ring
    _ = _ := by rw [hpay,one_mul]

/-- Pull the metric tensor back along the actual affine chart position
u↦o+L u, retaining its true positive bilinear law. -/
def actualMetricAffinePullback (G : E→E→L[ℝ] E) (o:E) (L:E≃L[ℝ] E) (u:E) : E→L[ℝ] E :=
  L.toContinuousLinearMap.adjoint.comp ((G (o+L u)).comp L.toContinuousLinearMap)

theorem actualMetricAffinePullback_inner (G : E→E→L[ℝ] E) (o:E) (L:E≃L[ℝ] E) (u v w:E) :
    ⟪actualMetricAffinePullback G o L u v,w⟫_ℝ=⟪G (o+L u) (L v),L w⟫_ℝ := by
  unfold actualMetricAffinePullback
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]
  rfl

/-- Smooth positive symmetric actual metrics admit a translated and
linearly normalized local tensor with identity at zero. This is the
precise starting geometry for the flat recentered A coefficients. -/
theorem exists_actual_affine_normalized_metric
    (G:E→E→L[ℝ] E) (U:Set E) (hU:IsOpen U) (o:E) (ho:o∈U)
    (hG:ContDiffOn ℝ ∞ G U)
    (hp:∀ u∈U,∀ v:E,v≠0→0<⟪G u v,v⟫_ℝ)
    (hS:∀ u∈U,∀ v w:E,⟪G u v,w⟫_ℝ=⟪G u w,v⟫_ℝ) :
    ∃ L:E≃L[ℝ] E, let U' := (fun u:E=>o+L u) ⁻¹' U
      let G' := actualMetricAffinePullback G o L
      IsOpen U' ∧ (0:E)∈U' ∧ ContDiffOn ℝ ∞ G' U' ∧
      G' 0=ContinuousLinearMap.id ℝ E ∧
      (∀ u∈U',∀ v:E,v≠0→0<⟪G' u v,v⟫_ℝ) ∧
      (∀ u∈U',∀ v w:E,⟪G' u v,w⟫_ℝ=⟪G' u w,v⟫_ℝ) := by
  obtain ⟨L,hL⟩ := exists_positive_metric_linear_normalizer (G o) (hp o ho) (hS o ho)
  let f := fun u:E=>o+L u
  let U' := f⁻¹' U
  let G' := actualMetricAffinePullback G o L
  have hf : ContDiff ℝ ∞ f := contDiff_const.add L.toContinuousLinearMap.contDiff
  refine ⟨L,hU.preimage hf.continuous,by simpa [U',f] using ho,?_,?_,?_,?_⟩
  · unfold actualMetricAffinePullback
    exact contDiffOn_const.clm_comp ((hG.comp hf.contDiffOn (fun u hu=>hu)).clm_comp contDiffOn_const)
  · ext v
    apply ext_inner_right ℝ
    intro w
    rw [actualMetricAffinePullback_inner]
    simpa using hL v w
  · intro u hu v hv
    rw [actualMetricAffinePullback_inner]
    exact hp _ hu _ (fun hz=>hv (L.injective (by simpa using hz)))
  · intro u hu v w
    rw [actualMetricAffinePullback_inner,actualMetricAffinePullback_inner]
    exact hS _ hu _ _
end
end Falconer
