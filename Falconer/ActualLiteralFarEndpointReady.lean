import Falconer.ActualLiteralFarJetScale
import Falconer.ActualLiteralFarRawSupport
import Falconer.ActualLiteralNamedFullSupport
import Falconer.ActualLiteralRawEndpointBudget

open Set Metric MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

/-- Current actual endpoint symbol hypotheses for the common far
stationary expansion. Signed-support is explicitly at each true
strictly deeper original child pair. -/
structure ActualLiteralFarEndpointReady {N : ℕ} (ctx : ActualLiteralNamedContext E d N)
    (a v i J : ℕ) (W : ℝ) (sym : E×E→ℂ) : Prop where
  measurable_sym : Measurable sym
  smooth_sym : ∀ x,ContDiff ℝ ∞ (fun q=>sym (x,q))
  sphere_bound : ∀ x (q:DirectionSphere E),‖sym (x,q)‖≤1
  jets : ∀ x (w:E),‖w‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun q=>sym (x,q)) w‖≤W^j
  signed_support : ∀ b≤N,a<b→∀ P Q : List (Fin d→Bool),
    ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
    ((ctx.directionOn P Q xy:E)∈tsupport (fun w:E=>sym (xy.1,w)*conj (sym (xy.2,w)))∨
      (-ctx.directionOn P Q xy:E)∈tsupport (fun w:E=>sym (xy.1,w)*conj (sym (xy.2,w))))→
      xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)

/-- One fixed global lifted budget supplies both genuine far
endpoint symbols and the current common scale before any parent N.
The inherited word normalizer is unchanged. -/
theorem actualLiteral_lifted_far_ready_uniformN (dim J mOrder Ncap : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (η : Fin Ncap→E→ℝ) (hη : ∀ k,ContDiff ℝ ∞ (η k)) (hηc : ∀ k,HasCompactSupport (η k))
    (Lchart : Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole : Fin Ncap→E) (T : Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole : ∀ k,‖pole k‖=1) (ho : ∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hL : ∀ k (t:ℝ) (z:V),Lchart k (t,z)=t • pole k+T k z)
    (hηsupp : ∀ k,tsupport (η k)⊆{q | 0<((Lchart k).symm q).1}) :
    ∃ Cmask≥(1:ℝ),∃ Camp≥(1:ℝ),∀ (globalMask globalAmp c σ₀ : ℝ),
      Cmask≤globalMask→Camp≤globalAmp→0<c→c≤1/2→0<σ₀→
      ∃ N₀ : ℕ,∀ {N : ℕ},N≥N₀→0<N→∀ (ctx : ActualLiteralNamedContext E d N)
      (a₀ t₀ a v i : ℕ) (hq:0<ctx.q) (ha₀:a₀≤a) (hvt:v≤t₀) (hv:v≤N)
      (hs:σ₀*(N:ℝ)≤ctx.s) (hsplit:a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hRadius : ∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) c j)
      (u w : ActualLiteralLiftedEndpoint E V)
      (hAdm : ActualLiteralPairAdmissible ctx a₀ t₀ a globalMask globalAmp c mOrder η Lchart pole T u w),
      ∃ W ≥ (1:ℝ),
        2*W≤(2:ℝ)^ctx.s*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N) (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a) ∧
        2*W≤(2:ℝ)^N ∧
        ActualLiteralFarEndpointReady ctx a v i J W (u.symbol ctx a₀ t₀ a i) ∧
        ActualLiteralFarEndpointReady ctx a v i J W (w.symbol ctx a₀ t₀ a i) := by
  obtain ⟨Cmask,hCmask,Camp,hCamp,Cword,hCword,H⟩ := actualLiteral_endpoint_envelope_uniformN (E:=E) (V:=V) (d:=d) dim J mOrder Ncap η hη hηc Lchart pole T hpole ho hηsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,?_⟩
  intro globalMask globalAmp c σ₀ hglobalMask hglobalAmp hc hc₁ hσ₀
  obtain ⟨N₀,HK⟩ := actualLiteralFar_current_scale_uniformN (E:=E) (d:=d) globalMask c σ₀ (hCmask.trans hglobalMask) hc hc₁ hσ₀
  refine ⟨N₀,?_⟩
  intro N hN₀ hN ctx a₀ t₀ a v i hq ha₀ hvt hv hs hsplit hRadius u w hAdm
  let W := max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card:ℝ)*globalMask*
    (c⁻¹*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N) (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a))
  obtain ⟨hW,hScale,hWN⟩ := HK hN₀ hN ctx a₀ t₀ a v hv hs hsplit
  obtain ⟨⟨k,hku,hkw⟩,hu,hw⟩ := hAdm
  have hU := (H ctx a₀ t₀ a i c globalMask globalAmp hc hc₁ hglobalMask hglobalAmp hRadius k u hku hu).1 W hW le_rfl
  have hV := (H ctx a₀ t₀ a i c globalMask globalAmp hc hc₁ hglobalMask hglobalAmp hRadius k w hkw hw).1 W hW le_rfl
  refine ⟨W,hW,hScale,hWN,⟨hU.1,hU.2.1,hU.2.2.1,hU.2.2.2,?_⟩,⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2,?_⟩⟩
  · intro b hb hab P Q xy
    exact actualLiteralLiftedFar_support_relation_signed ctx P Q a₀ t₀ a b v i hq ha₀ hab hvt u u
      (hku.1.symm ▸ hηc k) (hku.1.symm ▸ hηc k) (hku.2.2.1.symm ▸ hpole k) (hku.2.2.1.symm ▸ hpole k)
      (by rw [hku.2.2.1,hku.2.2.2]; exact ho k) (by rw [hku.2.2.1,hku.2.2.2]; exact ho k)
      (by rw [hku.2.1,hku.2.2.1,hku.2.2.2]; exact hL k) (by rw [hku.2.1,hku.2.2.1,hku.2.2.2]; exact hL k)
      (by rw [hku.1,hku.2.1]; exact hηsupp k) (by rw [hku.1,hku.2.1]; exact hηsupp k) xy
  · intro b hb hab P Q xy
    exact actualLiteralLiftedFar_support_relation_signed ctx P Q a₀ t₀ a b v i hq ha₀ hab hvt w w
      (hkw.1.symm ▸ hηc k) (hkw.1.symm ▸ hηc k) (hkw.2.2.1.symm ▸ hpole k) (hkw.2.2.1.symm ▸ hpole k)
      (by rw [hkw.2.2.1,hkw.2.2.2]; exact ho k) (by rw [hkw.2.2.1,hkw.2.2.2]; exact ho k)
      (by rw [hkw.2.1,hkw.2.2.1,hkw.2.2.2]; exact hL k) (by rw [hkw.2.1,hkw.2.2.1,hkw.2.2.2]; exact hL k)
      (by rw [hkw.1,hkw.2.1]; exact hηsupp k) (by rw [hkw.1,hkw.2.1]; exact hηsupp k) xy
/-- The genuinely raw angular pair also meets the same current
physical far symbol interface, with no fictitious common cap. -/
theorem actualLiteral_raw_far_ready_uniformN (dim J : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] :
    ∃ Cmask≥(1:ℝ),∀ (globalMask c σ₀ : ℝ),Cmask≤globalMask→0<c→c≤1/2→0<σ₀→
      ∃ N₀ : ℕ,∀ {N : ℕ},N≥N₀→0<N→∀ (ctx : ActualLiteralNamedContext E d N)
      (a₀ t₀ a v i : ℕ) (hq:0<ctx.q) (ha₀:a₀≤a) (hvt:v≤t₀) (hv:v≤N)
      (hs:σ₀*(N:ℝ)≤ctx.s) (hsplit:a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hRadius : ∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) c j)
      (m₁ m₂ : E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂) (hb₁:∀ x,‖m₁ x‖≤1) (hb₂:∀ x,‖m₂ x‖≤1),
      ∃ W≥(1:ℝ),
        2*W≤(2:ℝ)^ctx.s*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N) (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a) ∧
        2*W≤(2:ℝ)^N ∧
        ActualLiteralFarEndpointReady ctx a v i J W (ctx.angularSymbol a₀ t₀ a i m₁) ∧
        ActualLiteralFarEndpointReady ctx a v i J W (ctx.angularSymbol a₀ t₀ a i m₂) := by
  obtain ⟨Cmask,hCmask,H⟩ := actualLiteralRaw_endpoint_budget_uniformN (E:=E) (d:=d) dim J
  refine ⟨Cmask,hCmask,?_⟩
  intro globalMask c σ₀ hglobalMask hc hc₁ hσ₀
  obtain ⟨N₀,HK⟩ := actualLiteralFar_current_scale_uniformN (E:=E) (d:=d) globalMask c σ₀ (hCmask.trans hglobalMask) hc hc₁ hσ₀
  refine ⟨N₀,?_⟩
  intro N hN₀ hN ctx a₀ t₀ a v i hq ha₀ hvt hv hs hsplit hRadius m₁ m₂ hm₁ hm₂ hb₁ hb₂
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let L := actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a
  let Dscale := c⁻¹*directionTestScale R σ L
  let W := max 1 (s.card:ℝ)*globalMask*Dscale
  obtain ⟨hW,hScale,hWN⟩ := HK hN₀ hN ctx a₀ t₀ a v hv hs hsplit
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hmax (D:MaskDescriptor) (hD:D∈s) : D.2.1≤L :=
    actualDescentActiveLength_bound ctx.profile D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2
  have hpay : max 1 (s.card:ℝ)*(0:ℝ)≤c*R^σ := by simp; positivity
  obtain ⟨hDscale,hradius,_⟩ := actualDescriptor_symbol_budget ctx.tests s L hR hσ hc hc₁
    (Cmask:=0) le_rfl hRadius hmax hpay
  have hbud : max 1 (s.card:ℝ)*Cmask*Dscale≤W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hglobalMask (by positivity)) (zero_le_one.trans hDscale)
  have hM₁ := H ctx a₀ t₀ a i m₁ hm₁ hb₁ Dscale W hDscale hradius hbud
  have hM₂ := H ctx a₀ t₀ a i m₂ hm₂ hb₂ Dscale W hDscale hradius hbud
  refine ⟨W,hW,hScale,hWN,⟨hM₁.1,hM₁.2.1,hM₁.2.2.1,hM₁.2.2.2,?_⟩,⟨hM₂.1,hM₂.2.1,hM₂.2.2.1,hM₂.2.2.2,?_⟩⟩
  · intro b hb hab P Q xy
    exact actualLiteralRawFar_support_relation_signed ctx P Q a₀ t₀ a b v i hq ha₀ hab hvt m₁ m₁ xy
  · intro b hb hab P Q xy
    exact actualLiteralRawFar_support_relation_signed ctx P Q a₀ t₀ a b v i hq ha₀ hab hvt m₂ m₂ xy

end
end Falconer
