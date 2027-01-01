import Falconer.ActualLiteralGlobalAdmissible
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d N:ℕ}

/-- Every admissible state in the literal global recurrence has the
true sphere unit-amplitude bound, including raw independent angles
and persistent lifted words. The chart constants are selected
before N and the original class context. -/
theorem actualLiteral_global_good_sphere_large_uniform (dim J mOrder Ncap:ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (η:Fin Ncap→E→ℝ) (hη:∀ k,ContDiff ℝ ∞ (η k)) (hηc:∀ k,HasCompactSupport (η k))
    (L:Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hpole:∀ k,‖pole k‖=1) (ho:∀ k z,@inner ℝ E _ (pole k) (T k z)=0)
    (hηsupp:∀ k,tsupport (η k)⊆{q | 0<((L k).symm q).1}) :
    ∃ CMask≥(1:ℝ),∃ CAmp≥(1:ℝ),
      ∀ {N:ℕ} (ctx:ActualLiteralNamedContext E d N) (c:ℝ) (hc:0<c) (hc₁:c≤1/2)
      (hRadius:∀ j,ctx.tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((ctx.s:ℝ)/N) c j)
      (globalMask globalAmp:ℝ) (hM:CMask≤globalMask) (hA:CAmp≤globalAmp)
      (base:ℕ) (sep dmin dmax:ℝ) (x:ActualLiteralFullState E V d),
      ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T x→
      x.sphereBound ctx := by
  obtain ⟨CM,hCM,CA,hCA,CW,hCW,H⟩ := actualLiteral_endpoint_envelope_uniformN (E:=E) (V:=V) (d:=d)
    dim J mOrder Ncap η hη hηc L pole T hpole ho hηsupp
  obtain ⟨CR,hCR,HR⟩ := actualLiteralRaw_endpoint_budget_uniformN (E:=E) (d:=d) dim J
  let CMask := max CM CR
  refine ⟨CMask,hCM.trans (le_max_left _ _),CA,hCA,?_⟩
  intro N ctx c hc hc₁ hRadius globalMask globalAmp hGM hGA base sep dmin dmax x hx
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
    exact ⟨((H ctx a₀ t₀ a i c globalMask globalAmp hc hc₁ ((le_max_left CM CR).trans hGM) hGA hRadius k u hku hu).1 W hW hbud).2.2.1,
      ((H ctx a₀ t₀ a i c globalMask globalAmp hc hc₁ ((le_max_left CM CR).trans hGM) hGA hRadius k w hkw hw).1 W hW hbud).2.2.1⟩

end
end Falconer
