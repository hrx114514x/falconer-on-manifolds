import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualLowPhysicalEndpointMask
import Falconer.ActualNamedFarSupport

open Set MeasureTheory Metric
open scoped ENNReal BigOperators ContDiff ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- At its original positive base every listed descriptor is active. -/
theorem actualNamedActiveDescriptors_at_base (A : ℕ→ℝ) {q N a t : ℕ} (hq : 0<q) :
    actualNamedActiveDescriptors A q N a t a=listedMaskDescriptors A q N a t := by
  apply Finset.filter_eq_self.mpr
  intro desc hd
  obtain ⟨b,u,hb,hu,ho,hproj⟩ := (mem_listedMaskDescriptors_iff A q N a t desc).mp hd
  have H := descriptor_origin_span hq ho.1
  have hL := ho.1.2.2.2.1
  omega

def ActualLiteralNamedContext.rootSpatial (ctx : ActualLiteralNamedContext E d N) : E→ℂ :=
  fun x=>if x∈suffixPhysicalCube ctx.basis ctx.origin ctx.cube then 1 else 0

theorem ActualLiteralNamedContext.rootSpatial_measurable (ctx : ActualLiteralNamedContext E d N) :
    Measurable ctx.rootSpatial :=
  measurable_const.ite (suffixPhysicalCube_measurable _ _ _) measurable_const

theorem ActualLiteralNamedContext.rootSpatial_bound (ctx : ActualLiteralNamedContext E d N) :
    ∀ x,‖ctx.rootSpatial x‖≤1 := by
  intro x
  unfold ActualLiteralNamedContext.rootSpatial
  split <;> simp

/-- The actual ambient positive A endpoint's full mask is exactly
the initial literal symbol, including the zero outside the original
root and original leaf anchors, globally in the ambient angle. -/
theorem actualLiteralNamedHigh_baseMask_eq
    (ctx : ActualLiteralNamedContext E d N) (hq : 0<ctx.q) (a t i : ℕ) :
    (fun z : E×E => (actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
      ctx.q a t i ctx.tests ctx.pole z : ℂ)) =
      ctx.angularSymbol a t a i ctx.rootSpatial := by
  funext z
  by_cases hx : z.1∈suffixPhysicalCube ctx.basis ctx.origin ctx.cube
  · let x : SuffixParent ctx.basis ctx.origin ctx.cube [] := ⟨z.1,hx⟩
    have H := actualLowPhysicalEndpointMask_parent ctx.basis ctx.origin ctx.cube [] ctx.profile ctx.q a t i ctx.tests ctx.pole x z.2 (N:=N)
    change actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole z =
      ∏ desc∈listedMaskDescriptors ctx.profile ctx.q N a t,ctx.tests.mask i (desc,(suffixParentLeaf ctx.basis ctx.origin ctx.cube [] N x).val.take desc.1) ctx.pole z.2 at H
    rw [H]
    unfold ActualLiteralNamedContext.angularSymbol anchoredAngularSymbol ActualLiteralNamedContext.rootSpatial
    rw [actualNamedActiveDescriptors_at_base ctx.profile hq,if_pos hx,one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro D hD
    have hA : (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z.1).val =
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube [] N x).val.take D.1 := by
      unfold bCanonicalAmbientAnchor
      rw [bCanonicalAnchor_val]
      exact congrArg (fun l : FrostmanCube.GridLeaf d N=>l.val.take D.1)
        (suffixParentLeaf_eq_ambient ctx.basis ctx.origin ctx.cube [] N x)
    change ctx.tests.mask i (D,(suffixParentLeaf ctx.basis ctx.origin ctx.cube [] N x).val.take D.1) ctx.pole z.2 =
      ctx.tests.mask i (D,(bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z.1).val) ctx.pole z.2
    rw [hA]
  · have he : actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile ctx.q a t i ctx.tests ctx.pole z=0 := by
      unfold actualLowPhysicalEndpointMask
      exact Finset.sum_eq_zero fun l _=>if_neg (fun h=>hx (ctx.cube.descend_subset l.val h))
    rw [he]
    unfold ActualLiteralNamedContext.angularSymbol anchoredAngularSymbol ActualLiteralNamedContext.rootSpatial
    rw [if_neg hx,zero_mul,Complex.ofReal_zero]

/-- Spatial affine pullback commutes exactly with angular lifts.
This is the reason the high metadata may be kept in the physical
original coordinate rather than changing the state measure. -/
theorem shellActualSphereLift_spatial_pullback
    (F : E→E) (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (b : E×E→ℂ) (W : ℝ) (x w : E) :
    shellActualSphereLift η L e T word (fun z=>b (F z.1,z.2)) W (x,w)=
      shellActualSphereLift η L e T word b W (F x,w) := rfl

end
end Falconer
