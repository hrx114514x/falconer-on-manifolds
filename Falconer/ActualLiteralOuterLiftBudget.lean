import Falconer.ActualLiteralOuterLiftTransport
import Falconer.ActualBCanonicalModulation
import Falconer.ActualBCanonicalPersistentCarrier
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

/-- Exact outer lifted symbol budgets for B, including the extra
original [0,c] mask. The constants are fixed before the dyadic
depth and the original class, and the same W is inherited by the
actual initial child after the singleton reached split. -/
theorem actualLiteralOuterLift_budget_uniformN (dim J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (η : E→ℝ) (hη:ContDiff ℝ ∞ η) (hηc:HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (pole:E) (T:V→ₗᵢ[ℝ] E)
    (hpole:‖pole‖=1) (ho:∀ z,@inner ℝ E _ pole (T z)=0)
    (hsupp:tsupport η⊆{q | 0<(L.symm q).1}) :
    ∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),
    ∀ {N:ℕ} (ctx:ActualLiteralNamedContext E d N) (c i:ℕ) (hq:0<ctx.q) (hc:c≤N) (hc4:4*c≤N)
      (word:List (Fin (Module.finrank ℝ V))) (hword:word.length ≤ mOrder)
      (W Wjet Dscale amp:ℝ) (hW:1≤W) (hWjet:1≤Wjet) (hDscale:1≤Dscale) (hamp:Camp≤amp)
      (hRad:∀ D∈outerMaskDescriptors ctx.profile ctx.q N c,∀ k:List (Fin d→Bool),
        ctx.tests.radius (D,k)≤1/2 ∧ (ctx.tests.radius (D,k))⁻¹≤Dscale)
      (hBudget:max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*Cmask*Dscale≤W)
      (hJet:max 1 ((outerMaskDescriptors ctx.profile ctx.q N c).card:ℝ)*Cmask*Dscale≤Wjet)
      (m f:E→ℂ) (hm:Measurable m) (hf:Measurable f) (hmB:∀ x,‖m x‖≤1) (hfB:∀ x,‖f x‖≤amp⁻¹),
      let u : ActualLiteralLiftedEndpoint E V := ⟨η,L,pole,T,word,W,m,f⟩
      Measurable (actualLiteralOuterLiftSymbol ctx c i u) ∧
      (∀ x,ContDiff ℝ ∞ (fun q=>actualLiteralOuterLiftSymbol ctx c i u (x,q))) ∧
      (∀ x (q:DirectionSphere E),‖actualLiteralOuterLiftSymbol ctx c i u (x,q)‖≤1) ∧
      (∀ x (q:E),‖q‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun w=>actualLiteralOuterLiftSymbol ctx c i u (x,w)) q‖≤Wjet^j) := by
  obtain ⟨Cmask,hCmask,Camp,hCamp,H⟩ := bCanonicalCarrier_budget_persistent (E:=E) (V:=V) (H:=E) (d:=d)
    dim J mOrder η hη hηc L pole T hpole ho hsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,?_⟩
  intro N ctx c i hq hc hc4 word hword W Wjet Dscale amp hW hWjet hDscale hamp hRad hBudget hJet m f hm hf hmB hfB
  dsimp only
  let s := outerMaskDescriptors ctx.profile ctx.q N c
  let u : ActualLiteralLiftedEndpoint E V := ⟨η,L,pole,T,word,W,m,f⟩
  let m' := fun x=>(amp:ℂ)*star (f x)*m x
  have hm' : Measurable m' := (measurable_const.mul (Complex.continuous_conj.measurable.comp hf)).mul hm
  have hamp' : 0<amp := zero_lt_one.trans_le (hCamp.trans hamp)
  have hmB' : ∀ x,‖m' x‖≤1 := bCanonicalCarrier_modulation_mul_bound m f hamp' hmB hfB
  have hdesc (D:MaskDescriptor) (hD:D∈s) : D.1≤N := (outerMaskDescriptors_length ctx.profile hq hc hc4 D hD).1
  have HH := H ctx.tests N i s ctx.pole ctx.basis ctx.origin ctx.cube 1 (MeasurableEquiv.refl E)
    m' hm' hmB' hdesc word hword W Wjet Dscale hDscale hBudget hW hJet hWjet
    (fun D hD k=>hRad D hD k.val) (fun _=>0) measurable_const 0 amp hamp
  have heq : bCanonicalCarrier ctx.tests N i s ctx.pole ctx.basis ctx.origin ctx.cube 1
      (MeasurableEquiv.refl E) m' η L pole T word W (fun _=>(0:E)) 0 amp=actualLiteralOuterLiftSymbol ctx c i u := by
    rw [bCanonicalCarrier_of_modulation ctx.tests N i s ctx.pole ctx.basis ctx.origin ctx.cube 1
      (MeasurableEquiv.refl E) m f η L pole T word W hamp']
    funext z
    unfold actualLiteralOuterLiftSymbol
    dsimp only [u,s]
    simp
  dsimp only at HH
  rw [heq] at HH
  exact HH

/-- Every nonzero outer lifted B symbol is certified by the actual
full original parallel test [0,c] on the true depth-c child. -/
theorem actualLiteralOuterLift_original_test
    {N:ℕ} (ctx:ActualLiteralNamedContext E d N) (c i:ℕ) (hc:c≤N)
    (P:List (Fin d→Bool)) (hP:P.length=c) (u:ActualLiteralLiftedEndpoint E V)
    (hpole:‖u.pole‖=1) (ho:∀ z,@inner ℝ E _ u.pole (u.tangent z)=0)
    (hL:∀ r z,u.axial (r,z)=r • u.pole+u.tangent z)
    (hsupp:tsupport u.cap⊆{q | 0<(u.axial.symm q).1})
    (x:E) (hx:x∈SuffixParent ctx.basis ctx.origin ctx.cube P)
    (q:DirectionSphere E) (hne:actualLiteralOuterLiftSymbol ctx c i u (x,q)≠0) :
    q∈ctx.tests.good (i+1) ((c,c,false),P) := by
  let s := outerMaskDescriptors ctx.profile ctx.q N c
  let anc := bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N
  let b := anchoredAngularSymbol (ctx.tests.toBAnchor N) i s ctx.pole anc u.spatial
  have hs : (c,c,false)∈s := Finset.mem_insert_self _ _
  have hLift : shellActualSphereLift u.cap u.axial u.pole u.tangent u.word b u.scale (x,q)≠0 := by
    intro hz
    apply hne
    change u.modulation x*star (shellActualSphereLift u.cap u.axial u.pole u.tangent u.word b u.scale (x,q))=0
    simp [hz]
  have HH := anchoredAngularSymbol_lift_test (ctx.tests.toBAnchor N) i s ctx.pole q anc u.spatial x
    u.cap u.axial u.pole u.tangent hpole ho hL hsupp u.word u.scale hLift (c,c,false) hs
  have hEq : (anc (c,c,false) x).val=P := by
    change (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N (c,c,false) x).val=_
    rw [bCanonicalAmbientAnchor_at_child ctx.basis ctx.origin ctx.cube N c hc P hP (c,c,false) le_rfl hx,
      List.take_of_length_le (by rw [hP])]
  have HH' := HH.1
  change q∈ctx.tests.good (i+1) ((c,c,false),(anc (c,c,false) x).val) at HH'
  simpa [hEq] using HH'
end
end Falconer
