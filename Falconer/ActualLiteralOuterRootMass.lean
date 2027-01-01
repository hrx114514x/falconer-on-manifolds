import Falconer.ActualLiteralOuterTargetTransport
import Falconer.ActualBModelScalePacket
import Falconer.ActualLiteralCanonicalSupport
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {d N:ℕ}
/-- Every true occupied class point lies in the original root cube
and carries exactly its original occupied leaf coordinate. -/
theorem literalCanonicalClassSupport_root
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (leaves:Finset (FrostmanCube.GridLeaf d N)) :
    ∀ x∈literalCanonicalClassSupport b o C leaves,
      nearShellCoordinates b o x∈C.gridLeafUnion leaves ∧ x∈SuffixParent b o C [] := by
  intro x hx
  have hx' : nearShellCoordinates b o x∈C.gridLeafUnion leaves := hx
  refine ⟨hx',?_⟩
  obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hx'
  exact C.descend_subset l.val hxl
/-- Exact original outer class root mass after the affine A
coordinate pushforward. The root model mass is one, not an
independently renormalized probability. -/
theorem actualLiteralOuter_root_model_mass
    (ctx:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (F:E≃ᵐ E) (K:Set E) (hK:MeasurableSet K)
    (hAE:∀ᵐ x ∂ctx.measure,x∈K) (hsub:K⊆SuffixParent ctx.basis ctx.origin ctx.cube [])
    (hM:ctx.mass 0=1) (err:ℝ)
    (hL:ENNReal.ofReal (((2:ℝ)^N)^(-err))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube []))
    (hU:ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube [])≤ENNReal.ofReal (((2:ℝ)^N)^err)) :
    let ρ := ctx.measure.map F.symm
    let X := F.symm '' K
    let μ := shellModelMeasure ρ X (ctx.mass 0)
    0<ρ.real X ∧ ρ.real X≤((2:ℝ)^N)^err ∧ μ.real univ=ρ.real X := by
  dsimp only
  have hX : MeasurableSet (F.symm '' K) := F.symm.measurableSet_image.mpr hK
  have hRoot : ∀ᵐ x ∂ctx.measure,x∈SuffixParent ctx.basis ctx.origin ctx.cube [] :=
    hAE.mono (fun x hx=>hsub hx)
  have hKtot := Measure.restrict_eq_self_of_ae_mem hAE
  have hRtot := Measure.restrict_eq_self_of_ae_mem hRoot
  have hKeq : ctx.measure K=ctx.measure univ := by
    rw [←Measure.restrict_apply_univ,hKtot]
  have hReq : ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube [])=ctx.measure univ := by
    rw [←Measure.restrict_apply_univ,hRtot]
  have hMeasure : (ctx.measure.map F.symm) (F.symm '' K)=ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube []) := by
    rw [Measure.map_apply F.symm.measurable hX,F.symm.injective.preimage_image,hKeq,hReq]
  refine ⟨?_,?_,?_⟩
  · rw [Measure.real_def,hMeasure,ENNReal.toReal_pos_iff]
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).trans_le hL,measure_lt_top _ _⟩
  · rw [Measure.real_def,hMeasure]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hU).trans_eq (ENNReal.toReal_ofReal (by positivity))
  · rw [actualLiteralOuter_model_map_root ctx F K hAE hM,Measure.real_def,Measure.real_def,
      Measure.map_apply F.symm.measurable MeasurableSet.univ,preimage_univ,hMeasure,hReq]
/-- The original two distinct outer class roots have the exact
mass product loss used by both A and B, with model mass one. -/
theorem actualLiteralOuter_root_mass_product
    {R err a b : ℝ} (hR:0<R) (ha:0≤a) (hb:0≤b) (ha':a≤R^err) (hb':b≤R^err) :
    a*b≤R^(2*err) := by
  calc
    _≤R^err*R^err := mul_le_mul ha' hb' hb (by positivity)
    _=_ := by rw [←Real.rpow_add hR]; congr 1; ring
end
end Falconer
