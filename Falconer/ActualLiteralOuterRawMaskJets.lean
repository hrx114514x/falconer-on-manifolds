import Falconer.ActualLiteralOuterLiftRepresentation
import Falconer.ActualAnchoredAngularJets
open Set MeasureTheory Metric
open scoped ContDiff
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {d:ℕ}
/-- The actual outer raw A endpoint and its arbitrary bounded
rectangle multiplier obey the same original anchor jet scale,
uniform before N and both class profiles. -/
theorem actualLiteralOuter_raw_mask_jets_uniform (dim J:ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] :
    ∃ Cmask≥(1:ℝ), ∀ {N:ℕ} (ctx:ActualLiteralNamedContext E d N) (c i:ℕ)
      (Dscale W:ℝ) (hDscale:1≤Dscale)
      (hr:∀ D∈outerMaskDescriptors ctx.profile ctx.q N c,∀ k:List (Fin d→Bool),
        ctx.tests.radius (D,k)≤1/2 ∧ (ctx.tests.radius (D,k))⁻¹≤Dscale)
      (hW:max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*Cmask*Dscale≤W)
      (F:E→E) (m:E→ℂ) (hm:∀ x,‖m x‖≤1) (x w:E) (hw:‖w‖=1) (j:ℕ) (hj:j≤J),
      ‖iteratedFDeriv ℝ j (fun q=>m (F x)*(actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube
        ctx.profile ctx.q c i ctx.tests ctx.pole (F x,q):ℂ)) w‖≤W^j := by
  obtain ⟨Cmask,hCmask,H⟩ := anchoredAngularSymbol_uniform_jets
    (E:=E) (I:=MaskDescriptor) (K:=List (Fin d→Bool)) dim J
  refine ⟨Cmask,hCmask,?_⟩
  intro N ctx c i Dscale W hDscale hr hW F m hm x w hw j hj
  let s := outerMaskDescriptors ctx.profile ctx.q N c
  let f := fun z:E×E=>m z.1*(actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
    ctx.q c i ctx.tests ctx.pole z:ℂ)
  have hSym : f=anchoredAngularSymbol (ctx.tests.toBAnchor N) i s ctx.pole
    (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) (fun x=>m x*ctx.rootSpatial x) :=
    actualLiteralOuterMask_eq ctx c i m
  have hB : ∀ x,‖m x*ctx.rootSpatial x‖≤1 := by
    intro x
    rw [norm_mul]
    exact (mul_le_mul (hm x) (ctx.rootSpatial_bound x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  change ‖iteratedFDeriv ℝ j (fun q=>f (F x,q)) w‖≤W^j
  rw [hSym]
  have HH := H ctx.tests i s ctx.pole
    (fun D u=>(bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D u).val)
    (fun x=>m x*ctx.rootSpatial x) hB Dscale hDscale hr (F x)
    (⟨w,mem_sphere_zero_iff_norm.mpr hw⟩:DirectionSphere E) j hj
  exact HH.trans (pow_le_pow_left₀ (by positivity) hW j)
end
end Falconer
