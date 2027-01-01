import Falconer.ActualLiteralOuterLiftRepresentation
import Falconer.ActualLiteralNamedFullHighTransport
import Falconer.ActualBCanonicalLiftBudget
open Set MeasureTheory Metric
open scoped ContDiff ENNReal BigOperators InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d N : ℕ}

/-- Fixed-before-N bound for the single actual outer reached mask
and every ordered subword of the original finite A expansion. -/
theorem actualLiteralOuterReachedCoeff_uniformN (dim mOrder : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] :
    ∃ Cmask≥(1:ℝ),∃ Cword≥(0:ℝ),
      ∀ {N:ℕ} (ctx : ActualLiteralNamedContext E d N) (c i : ℕ)
      (P : List (Fin d→Bool)) (u : ActualLiteralLiftedEndpoint E V)
      (he:‖u.pole‖=1) (ho:∀ z,@inner ℝ E _ u.pole (u.tangent z)=0)
      (Dscale : ℝ) (hDscale:1≤Dscale) (hW:1≤u.scale)
      (hRad:∀ k:List (Fin d→Bool),ctx.tests.radius ((c,c,false),k)≤1/2 ∧
           (ctx.tests.radius ((c,c,false),k))⁻¹≤Dscale)
      (hBudget:Cmask*Dscale≤u.scale) (hWord:u.word.length ≤ mOrder)
      (j:Fin (endpointWordSplits u.word).length) (q:E),
      ‖actualLiteralOuterReachedCoeff ctx c i P u j q‖ₑ≤ENNReal.ofReal Cword := by
  obtain ⟨Cmask,hCmask,Cword,hCword,HR⟩ := bCanonicalReachedCoeff_word_budget (E:=E) (V:=V) (d:=d) dim mOrder
  refine ⟨Cmask,hCmask,Cword,hCword,?_⟩
  intro N ctx c i P u he ho Dscale hDscale hW hRad hBudget hWord j q
  rw [←ofReal_norm_eq_enorm]
  apply ENNReal.ofReal_le_ofReal
  exact HR ctx.tests N i {(c,c,false)} ctx.pole ctx.basis ctx.origin ctx.cube
    (suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P)) u.pole u.tangent he ho
    hDscale hW (fun D hD k=>by have heq := Finset.mem_singleton.mp hD; subst D; exact hRad k)
    (by simpa using hBudget) u.word hWord j (shellAxialInverse u.axial q)

/-- The lifted outer angular mask is measurable on the same ambient
physical chart, including all independently chosen spatial modulations. -/
theorem actualLiteralOuterLiftSymbol_measurable
    (ctx : ActualLiteralNamedContext E d N) (c i : ℕ) (hq:0<ctx.q) (hc:c≤N) (hc4:4*c≤N)
    (u : ActualLiteralLiftedEndpoint E V)
    (hη : ContDiff ℝ ∞ u.cap) (hηc : HasCompactSupport u.cap)
    (hsupp : tsupport u.cap⊆{q | 0<(u.axial.symm q).1})
    (hm : Measurable u.spatial) (hf : Measurable u.modulation) :
    Measurable (actualLiteralOuterLiftSymbol ctx c i u) := by
  let s := outerMaskDescriptors ctx.profile ctx.q N c
  let anc := bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N
  let b := anchoredAngularSymbol (ctx.tests.toBAnchor N) i s ctx.pole anc u.spatial
  have hA (D:MaskDescriptor) (hD:D∈s) (k:BCanonicalAnchor d N) :
      MeasurableSet {x|anc D x=k} := bCanonicalAmbientAnchor_fibre_measurable ctx.basis ctx.origin ctx.cube N D
        (outerMaskDescriptors_length ctx.profile hq hc hc4 D hD).1 k
  have hb : Measurable b := anchoredAngularSymbol_measurable (ctx.tests.toBAnchor N) i s ctx.pole anc u.spatial hm hA
  have hbS : ∀ x,ContDiff ℝ ∞ (fun q=>b (x,q)) :=
    anchoredAngularSymbol_smooth (ctx.tests.toBAnchor N) i s ctx.pole anc u.spatial
  have H := shellActualSphereLift_measurable_smooth u.cap hη hηc u.axial u.pole u.tangent hsupp u.word b hb hbS u.scale
  exact (hf.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp H.1)

/-- The outer physical A word and Fourier character become exactly
a persistent original endpoint with the root spatial multiplier. -/
def actualLiteralOuterLiftEndpoint (ctx : ActualLiteralNamedContext E d N) (F : E≃ᵐ E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ) (m : E→ℂ) (ex : E→H) (ξ : H) :
    ActualLiteralLiftedEndpoint E V :=
  ⟨η,L,e,T,word,W,fun x=>m x*ctx.rootSpatial x,fun x=>(amp:ℂ)⁻¹*star (endpointChar ξ (ex (F.symm x)))⟩

theorem actualLiteralOuterLiftEndpoint_symbol_eq
    (ctx : ActualLiteralNamedContext E d N) (c i : ℕ) (F : E≃ᵐ E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ) (m : E→ℂ) (ex : E→H) (ξ : H) :
    let u := actualLiteralOuterLiftEndpoint ctx F η L e T word W amp m ex ξ
    (fun z : E×E=>actualLiteralOuterLiftSymbol ctx c i u (F z.1,z.2)) =
    fun z=>amp⁻¹ • shellGraphCarrier ex ξ
      (shellActualSphereLift η L e T word
        (fun z => m (F z.1)*(actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
          ctx.q c i ctx.tests ctx.pole (F z.1,z.2):ℂ)) W) z := by
  dsimp only
  funext z
  have heq : (fun z : E×E=>m (F z.1)*(actualOuterPhysicalEndpointMask N ctx.basis ctx.origin ctx.cube ctx.profile
    ctx.q c i ctx.tests ctx.pole (F z.1,z.2):ℂ)) =
      fun z=>anchoredAngularSymbol (ctx.tests.toBAnchor N) i (outerMaskDescriptors ctx.profile ctx.q N c)
        ctx.pole (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) (fun x=>m x*ctx.rootSpatial x) (F z.1,z.2) := by
    funext z
    exact congrFun (actualLiteralOuterMask_eq ctx c i m) (F z.1,z.2)
  rw [heq]
  have hpull : shellActualSphereLift η L e T word (fun z=>anchoredAngularSymbol
    (ctx.tests.toBAnchor N) i (outerMaskDescriptors ctx.profile ctx.q N c) ctx.pole
    (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) (fun x=>m x*ctx.rootSpatial x) (F z.1,z.2)) W z =
      shellActualSphereLift η L e T word (anchoredAngularSymbol
        (ctx.tests.toBAnchor N) i (outerMaskDescriptors ctx.profile ctx.q N c) ctx.pole
        (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) (fun x=>m x*ctx.rootSpatial x)) W (F z.1,z.2) := by
    cases z
    rfl
  unfold actualLiteralOuterLiftEndpoint actualLiteralOuterLiftSymbol shellGraphCarrier
  dsimp only
  rw [hpull]
  simp only [F.symm_apply_apply,Complex.real_smul,Complex.ofReal_inv,star_mul]
  ring
/-- The original outer spatial multiplier and Fourier character
satisfy the actual persistent endpoint unit/normalization bounds. -/
theorem actualLiteralOuterLiftEndpoint_properties
    (ctx : ActualLiteralNamedContext E d N) (F : E≃ᵐ E)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ) (hamp : 0<amp)
    (m : E→ℂ) (hm:Measurable m) (hmB:∀ x,‖m x‖≤1)
    (ex : E→H) (hex:Measurable ex) (ξ:H) :
    let u := actualLiteralOuterLiftEndpoint ctx F η L e T word W amp m ex ξ
    Measurable u.spatial ∧ Measurable u.modulation ∧
    (∀ x,‖u.spatial x‖≤1) ∧ (∀ x,‖u.modulation x‖≤amp⁻¹) := by
  dsimp only [actualLiteralOuterLiftEndpoint]
  refine ⟨hm.mul ctx.rootSpatial_measurable,?_,?_,?_⟩
  · exact actualLiteralHighLiftEndpoint_modulation_measurable ctx F η L e T word W amp ex hex ξ
  · intro x
    rw [norm_mul]
    exact mul_le_one₀ (hmB x) (norm_nonneg _) (ctx.rootSpatial_bound x)
  · exact fun x=>actualLiteralHighLiftEndpoint_modulation_bound ctx F η L e T word W amp hamp ex ξ x

end
end Falconer
