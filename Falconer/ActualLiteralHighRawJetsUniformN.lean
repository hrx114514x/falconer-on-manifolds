import Falconer.ActualLiteralNamedFullHighBase
import Falconer.ActualAnchoredAngularJets
import Falconer.ActualDescriptorSymbolBudget
open Set MeasureTheory Metric
open scoped ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [Nontrivial E] {d N : ℕ}

/-- Every true high A endpoint is the exact original root mask and
has amplitude one in all required ambient jets, at the same W used
by persistent B. Spatial affine pullback has no angular derivative cost. -/
theorem actualLiteralHigh_raw_mask_jets_uniform (dim J : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] :
    ∃ Cmask≥(1:ℝ), ∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N) (hq : 0<ctx.q)
      (a t i : ℕ) (Dscale W : ℝ) (hDscale : 1≤Dscale)
      (hr : ∀ D∈actualNamedActiveDescriptors ctx.profile ctx.q N a t a,
        ∀ k : List (Fin d→Bool), ctx.tests.radius (D,k)≤1/2 ∧ (ctx.tests.radius (D,k))⁻¹≤Dscale)
      (hW : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a t a).card:ℝ)*Cmask*Dscale≤W)
      (F : E→E) (x w:E), ‖w‖=1→∀ j≤J,
      ‖iteratedFDeriv ℝ j (fun q=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube
        ctx.profile ctx.q a t i ctx.tests ctx.pole (F x,q):ℂ)) w‖≤W^j := by
  classical
  obtain ⟨Cmask,hCmask,H⟩ := anchoredAngularSymbol_uniform_jets
    (E:=E) (I:=MaskDescriptor) (K:=List (Fin d→Bool)) dim J
  refine ⟨Cmask,hCmask,?_⟩
  intro N ctx hq a t i Dscale W hDscale hr hW F x w hw j hj
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a t a
  let mask := fun z:E×E=>(actualLowPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube
    ctx.profile ctx.q a t i ctx.tests ctx.pole z:ℂ)
  have heq : mask=ctx.angularSymbol a t a i ctx.rootSpatial :=
    actualLiteralNamedHigh_baseMask_eq ctx hq a t i
  change ‖iteratedFDeriv ℝ j (fun q=>mask (F x,q)) w‖≤W^j
  rw [heq]
  have HH := H ctx.tests i s ctx.pole
    (fun D u=>(bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D u).val)
    ctx.rootSpatial ctx.rootSpatial_bound Dscale hDscale hr (F x)
    (⟨w,mem_sphere_zero_iff_norm.mpr hw⟩:DirectionSphere E) j hj
  exact HH.trans (pow_le_pow_left₀ (by positivity) hW j)
end
end Falconer
