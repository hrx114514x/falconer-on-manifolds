import Falconer.ActualBModelScalePacket
import Falconer.ActualLiteralFrameInvariant
import Falconer.ActualLiteralNamedTerminalSphere
import Falconer.ActualLiteralEndpointEnvelopeUniformN
import Falconer.ActualLiteralRawEndpointBudget
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d N:ℕ}

/-- The literal global induction predicate. Each state retains
positive mass in its original physical parents and the exact
history/level invariant. Positive D states must have genuine full
parent separation at their own dyadic depth. Raw angular states
allow independent angles; lifted states keep the actual fixed
chart and original persistent word normalizer. -/
def ActualLiteralGlobalGood (ctx:ActualLiteralNamedContext E d N)
    (base:ℕ) (sep dmin dmax globalMask globalAmp c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (x:ActualLiteralFullState E V d) : Prop :=
  x.frame.historyGood N ctx.s ∧ base≤x.frame.start ∧
  0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.1) ∧
  0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube x.paths.2) ∧
  match x with
  | .raw (.positive a _ _ P Q) =>
      (∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P,
        ∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,sep*(2:ℝ)^(-(a:ℝ))≤dist y x) ∧
      (∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
        dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2) ∧ (2:ℝ)^a*ctx.distance (xy.1,xy.2)≤dmax)
  | .raw (.angular _ _ _ _ _ _ _ m₁ m₂) =>
      Measurable m₁ ∧ Measurable m₂ ∧ (∀ x,‖m₁ x‖≤1) ∧ (∀ x,‖m₂ x‖≤1)
  | .lifted a₀ t₀ a _ _ _ _ u w =>
      ActualLiteralPairAdmissible ctx a₀ t₀ a globalMask globalAmp c mOrder η L pole T u w

/-- Every admissible state in the literal global recurrence has the
true sphere unit-amplitude bound, including raw independent angles
and persistent lifted words. The chart constants are selected
before N and the original class context. -/
theorem actualLiteral_global_good_sphere_uniform (dim J mOrder Ncap:ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (η:Fin Ncap→E→ℝ) (hη:∀ k,ContDiff ℝ ∞ (η k)) (hηc:∀ k,HasCompactSupport (η k))
    (L:Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole:∀ k,‖pole k‖=1) (ho:∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hηsupp:∀ k,tsupport (η k)⊆{q | 0<((L k).symm q).1}) :
    ∃ globalMask≥(1:ℝ),∃ globalAmp≥(1:ℝ),
      ∀ {N:ℕ} (ctx:ActualLiteralNamedContext E d N) (c:ℝ) (hc:0<c) (hc₁:c≤1/2)
      (hRadius:∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) c j)
      (base:ℕ) (sep dmin dmax:ℝ) (x:ActualLiteralFullState E V d),
      ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T x→
      x.sphereBound ctx := by
  obtain ⟨CM,hCM,CA,hCA,CW,hCW,H⟩ := actualLiteral_endpoint_envelope_uniformN (E:=E) (V:=V) (d:=d)
    dim J mOrder Ncap η hη hηc L pole T hpole ho hηsupp
  obtain ⟨CR,hCR,HR⟩ := actualLiteralRaw_endpoint_budget_uniformN (E:=E) (d:=d) dim J
  let globalMask := max CM CR
  refine ⟨globalMask,hCM.trans (le_max_left _ _),CA,hCA,?_⟩
  intro N ctx c hc hc₁ hRadius base sep dmin dmax x hx
  have hR : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hσ : 0≤(ctx.s:ℝ)/N := by positivity
  cases x with
  | raw y=>
    cases y with
    | positive=>trivial
    | angular a₀ t₀ a v i P Q m₁ m₂=>
      obtain ⟨hm₁,hm₂,hb₁,hb₂⟩ := hx.2.2.2.2
      let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
      let Dscale := c⁻¹*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N)
        (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a)
      have hmax (D:MaskDescriptor) (hD:D∈s) : D.2.1≤actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a :=
        actualDescentActiveLength_bound ctx.profile D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2
      have hpay : max 1 (s.card:ℝ)*(0:ℝ)≤c*((2:ℝ)^N)^((ctx.s:ℝ)/N) := by simp; positivity
      obtain ⟨hDs,hradius,_⟩ := actualDescriptor_symbol_budget ctx.tests s _ hR hσ hc hc₁
        (Cmask:=0) le_rfl hRadius hmax hpay
      let W := max 1 (s.card:ℝ)*CR*Dscale
      exact ⟨(HR ctx a₀ t₀ a i m₁ hm₁ hb₁ Dscale W hDs hradius le_rfl).2.2.1,
        (HR ctx a₀ t₀ a i m₂ hm₂ hb₂ Dscale W hDs hradius le_rfl).2.2.1⟩
  | lifted a₀ t₀ a v i P Q u w=>
    obtain ⟨⟨k,hku,hkw⟩,hu,hw⟩ := hx.2.2.2.2
    let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
    let Dscale := c⁻¹*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N)
      (actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a)
    let W := max 1 (max 1 (s.card:ℝ)*globalMask*Dscale)
    have hW : 1≤W := le_max_left _ _
    have hbud : max 1 (s.card:ℝ)*globalMask*Dscale≤W := le_max_right _ _
    exact ⟨((H ctx a₀ t₀ a i c globalMask CA hc hc₁ (le_max_left _ _) le_rfl hRadius k u hku hu).1 W hW hbud).2.2.1,
      ((H ctx a₀ t₀ a i c globalMask CA hc hc₁ (le_max_left _ _) le_rfl hRadius k w hkw hw).1 W hW hbud).2.2.1⟩

/-- The actual terminal energy is paid by the same normalized original
model in every state of the invariant; all terminal loss is explicit
and no terminal D/H upper bound is assumed. -/
theorem actualLiteral_global_terminal
    (ctx:ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    [IsFiniteMeasure ((volume:Measure E).toSphere)]
    (m:ℕ→ℝ) (hM:ctx.mass=actualDyadicModelMass N m)
    (err:ℝ) (herr:0≤err) (hN:0<N)
    (hup:∀ a≤N,∀ P:List (Fin d→Bool),P.length=a→
      ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err)))
    (hD:Measurable ctx.distance)
    (x:ActualLiteralFullState E V d) (hx:x.valid) (hbound:x.sphereBound ctx)
    (hfinish:x.frame.finish≤N) (hterm:x.frame.finish≤x.frame.start+100*ctx.q)
    (η:ℝ) (hη:0≤η) (hC:4*((volume:Measure E).toSphere.real univ)^2≤((2:ℝ)^N)^η) :
    ctx.fullEnergy x≤((2:ℝ)^N)^(η+(max 1 (d:ℝ))*(100*ctx.q)/N+4*err) := by
  let R := (2:ℝ)^N
  have hR:0<R := by positivity
  have haN := hx.2.2.trans hfinish
  have hmass (P:List (Fin d→Bool)) (hp:P.length=x.frame.start) :
      ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P)≤R^err*ctx.mass x.frame.start := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hup x.frame.start haN P hp)
    rw [ENNReal.toReal_ofReal (by positivity : 0≤R^(-m x.frame.start+err))] at hh
    rw [hM,actualDyadicModelMass,←Real.rpow_add hR]
    convert hh using 1 <;> congr 1 <;> ring
  have hMpos : 0<ctx.mass x.frame.start := by rw [hM,actualDyadicModelMass]; positivity
  exact actualLiteralFull_terminal_power ctx hD x hx hbound hN hterm hMpos (R^err) (R^err)
    (by positivity) (by positivity) (hmass _ hx.1) (hmass _ hx.2.1) err η hη le_rfl le_rfl hC
end
end Falconer
