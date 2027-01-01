import Falconer.ActualLiteralNamedFullCarrier
import Falconer.ActualBCanonicalModulation
import Falconer.ActualLiteralCanonicalSupport
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d N : ℕ}

/-- The physical scaling coordinate for B's same normalized A collar
pulls every original point back with no change of its actual anchor. -/
def literalPhysicalNormalize (e : ℝ) (he : e≠0) : E≃ᵐ E :=
  shellGraphAffine 0 e⁻¹ (inv_ne_zero he)

theorem literalPhysicalNormalize_exact (e : ℝ) (he : e≠0) (x:E) :
    e • literalPhysicalNormalize e he x=x := by
  change e • ((0:E)+e⁻¹ • x)=x
  rw [zero_add,smul_smul,mul_inv_cancel₀ he,one_smul]

/-- The exact persistent lifted original state is a concrete B
carrier, with the same physical anchor and Wnorm and an absorbed
purely spatial original multiplier. -/
theorem ActualLiteralLiftedEndpoint.symbol_carrier_eq
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i : ℕ)
    (u : ActualLiteralLiftedEndpoint E V) (e : ℝ) (he : e≠0) {amp:ℝ} (hamp:0<amp) :
    bCanonicalCarrier ctx.tests N i (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a)
      ctx.pole ctx.basis ctx.origin ctx.cube e (literalPhysicalNormalize e he)
      (fun x=>(amp:ℂ)*star (u.modulation x)*u.spatial x)
      u.cap u.axial u.pole u.tangent u.word u.scale (fun _=>(0:E)) 0 amp =
    u.symbol ctx a₀ t₀ a i := by
  rw [bCanonicalCarrier_of_modulation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hamp]
  unfold ActualLiteralLiftedEndpoint.symbol ActualLiteralNamedContext.angularSymbol
  simp_rw [literalPhysicalNormalize_exact]

/-- Every actual original class-supported positive parent has at
least one true original occupied depth-p child prefix. -/
theorem literalCanonical_parent_nonempty (μ : Measure E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a p : ℕ) (hap:a≤p) (hp:p≤N)
    (parent : List (Fin d→Bool)) (hlen:parent.length=a)
    (hsupp : ∀ᵐ x ∂μ,x∈literalCanonicalClassSupport b o C leaves)
    (hμ : μ (SuffixParent b o C parent) ≠0) :
    (bCanonicalParentPrefixes leaves a p parent).Nonempty := by
  let X := SuffixParent b o C parent
  let K := literalCanonicalClassSupport b o C leaves
  have hEq : μ.restrict (X∩K)=μ.restrict X := by
    apply Measure.restrict_congr_set
    filter_upwards [hsupp] with x hx
    change (x∈X∩K)=(x∈X)
    simp [K,hx]
  have h' : μ (X∩K) ≠0 := by
    rw [←Measure.restrict_apply_univ,hEq,Measure.restrict_apply_univ]
    exact hμ
  have hne : (X∩K).Nonempty := by
    by_contra! H
    rw [H,measure_empty] at h'
    contradiction
  obtain ⟨x,hx,hK⟩ := hne
  obtain ⟨j,hj⟩ := bCanonicalParent_covers_original b o C leaves a p hap hp parent hlen hK hx
  exact ⟨j.val,j.property⟩

/-- The literal generalized direct-state children are actual original
depth-p paths and all remaining ordered Leibniz word splits. Their
finite family has a maximum in the fixed original H law. -/
theorem actualLiteralLiftedDirect_select (ctx : ActualLiteralNamedContext E d N)
    (a₀ t₀ a p v i : ℕ) (hpv : p≤v)
    (P Q : List (Fin d→Bool)) (u w : ActualLiteralLiftedEndpoint E V)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (hp:p≤N)
    (hP : (bCanonicalParentPrefixes leaves a p P).Nonempty)
    (hQ : (bCanonicalParentPrefixes leaves a p Q).Nonempty) :
    ∃ (P' : bCanonicalParentPrefixes leaves a p P) (Q' : bCanonicalParentPrefixes leaves a p Q)
      (iu : Fin (endpointWordSplits u.word).length) (iw : Fin (endpointWordSplits w.word).length),
      ActualLiteralFullState.valid (.lifted a₀ t₀ p v i P'.val Q'.val (u.childWord iu) (w.childWord iw)
        : ActualLiteralFullState E V d) ∧
      ∀ (P'' : bCanonicalParentPrefixes leaves a p P) (Q'' : bCanonicalParentPrefixes leaves a p Q)
        (ju : Fin (endpointWordSplits u.word).length) (jw : Fin (endpointWordSplits w.word).length),
        ctx.fullEnergy (.lifted a₀ t₀ p v i P''.val Q''.val (u.childWord ju) (w.childWord jw))≤
          ctx.fullEnergy (.lifted a₀ t₀ p v i P'.val Q'.val (u.childWord iu) (w.childWord iw)) := by
  classical
  let I := (bCanonicalParentPrefixes leaves a p P)×(bCanonicalParentPrefixes leaves a p Q)×
      Fin (endpointWordSplits u.word).length×Fin (endpointWordSplits w.word).length
  have hu : 0<(endpointWordSplits u.word).length := by rw [endpointWordSplits_length]; positivity
  have hw : 0<(endpointWordSplits w.word).length := by rw [endpointWordSplits_length]; positivity
  have hne : (Finset.univ : Finset I).Nonempty := by
    obtain ⟨P',hP'⟩ := hP
    obtain ⟨Q',hQ'⟩ := hQ
    exact ⟨(⟨P',hP'⟩,⟨Q',hQ'⟩,⟨0,hu⟩,⟨0,hw⟩),Finset.mem_univ _⟩
  let energy (z:I) := ctx.fullEnergy (.lifted a₀ t₀ p v i z.1.val z.2.1.val
    (u.childWord z.2.2.1) (w.childWord z.2.2.2))
  obtain ⟨z,_,hmax⟩ := (Finset.univ : Finset I).exists_max_image energy hne
  refine ⟨z.1,z.2.1,z.2.2.1,z.2.2.2,⟨?_,?_,hpv⟩,?_⟩
  · exact bCanonicalParent_length leaves a p hp P z.1
  · exact bCanonicalParent_length leaves a p hp Q z.2.1
  · intro P' Q' iu iw
    exact hmax (P',Q',iu,iw) (Finset.mem_univ _)
end
end Falconer
