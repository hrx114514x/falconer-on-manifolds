import Falconer.ActualLiteralGlobalGoodTransitions
import Falconer.ActualLiteralNamedFullWitnessConstruct
open Set MeasureTheory Metric
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N:ℕ}

/-- The actual branch predicates are decidable after the original
selected representative and true longest descriptor have been
chosen. This dispatcher does not ask the analytic witnesses to make
any additional choice of cuts or assign an independent potential. -/
theorem actualLiteral_global_dispatch
    (ctx:ActualLiteralNamedContext E d N) (base:ℕ)
    (sep dmin dmax GM GA c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hq:0<ctx.q) (hsq:ctx.s≤ctx.q) (R err common expensive:ℝ) :
    let good := ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T
    let Paid := fun (x:ActualLiteralAdmissible E V d good) =>
      Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x)
    (∀ (x:ActualLiteralAdmissible E V d good) (a t i:ℕ) (P Q:List (Fin d→Bool)),
      x.val=.raw (.positive a t i P Q)→a+100*ctx.q<t→t≤N→
      ∀ p,IsSelectedRepresentative ctx.profile ctx.q N a t p→a+t<2*p→Paid x)→
    (∀ (x:ActualLiteralAdmissible E V d good) (a t i:ℕ) (P Q:List (Fin d→Bool)),
      x.val=.raw (.positive a t i P Q)→a+100*ctx.q<t→t≤N→
      ∀ p,IsSelectedRepresentative ctx.profile ctx.q N a t p→2*p≤a+t→Paid x)→
    (∀ (x:ActualLiteralAdmissible E V d good) (a₀ t₀ a v i:ℕ),
      x.val.frame=.angular a₀ t₀ a v i→a+100*ctx.q<v→v≤N→a₀≤a→v≤t₀→t₀-v≤ctx.s→
      actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v≤a→
      ∀ D∈listedMaskDescriptors ctx.profile ctx.q N a₀ t₀,
        a<D.1→D.1≤v→D.2.1=actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a→Paid x)→
    (∀ (x:ActualLiteralAdmissible E V d good) (a₀ t₀ a v i:ℕ),
      x.val.frame=.angular a₀ t₀ a v i→a+100*ctx.q<v→v≤N→a₀≤a→v≤t₀→t₀-v≤ctx.s→
      a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v→Paid x)→
    ∀ x:ActualLiteralAdmissible E V d good,
      x.val.frame.start+100*ctx.q<x.val.frame.finish→Paid x := by
  dsimp only
  intro HS HP HD HF x hx
  have hh := x.property.2.1
  cases he:x.val.frame with
  | positive a t i=>
    have hwidth:a+100*ctx.q<t:=by simpa [he,ActualDescentFrame.start,ActualDescentFrame.finish] using hx
    have ht:t≤N:=by simpa [he,ActualDescentFrame.historyGood,ActualDescentFrame.finish] using hh.2.1
    obtain ⟨p,hp⟩ := exists_selected_representative ctx.profile hq ht hwidth
    cases hv:x.val with
    | raw u=>
      cases u with
      | positive a' t' i' P Q=>
        have h := he
        rw [hv] at h
        change ActualDescentFrame.positive a' t' i'=ActualDescentFrame.positive a t i at h
        obtain ⟨rfl,rfl,rfl⟩ := ActualDescentFrame.positive.inj h
        by_cases H:a'+t'<2*p
        · exact HS x a' t' i' P Q hv hwidth ht p hp H
        · exact HP x a' t' i' P Q hv hwidth ht p hp (by omega)
      | angular a' t' b v j P Q m₁ m₂=>
        rw [hv] at he
        contradiction
    | lifted a' t' b v j P Q u w=>
      rw [hv] at he
      contradiction
  | angular a₀ t₀ a v i=>
    have hwidth:a+100*ctx.q<v:=by simpa [he,ActualDescentFrame.start,ActualDescentFrame.finish] using hx
    rw [he,ActualDescentFrame.historyGood] at hh
    obtain ⟨ha,hv,hr,h₀,h₁,h₂,h₃⟩:=hh
    by_cases hsplit:actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v≤a
    · obtain ⟨D,hD,hDa,hDv,hDL⟩ := actualLiteral_direct_descriptor_exists ctx.profile hq hsq hwidth h₁ h₂ hsplit
      exact HD x a₀ t₀ a v i he hwidth hv h₀ h₁ h₂ hsplit D hD hDa hDv hDL
    · exact HF x a₀ t₀ a v i he hwidth hv h₀ h₁ h₂ (by omega)

/-- Actual direct-rule energy payment needs no extra branching loss;
the child's original validity and inherited positive geometry/symbol
packet suffice for the global local witness. -/
theorem actualLiteral_direct_single_global
    (ctx:ActualLiteralNamedContext E d N) (base:ℕ)
    (sep dmin dmax GM GA c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (R err common expensive loss:ℝ) (hloss:0≤loss) (hbudget:loss≤common+expensive)
    (x y:ActualLiteralAdmissible E V d
      (ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T))
    (hstep:ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame .direct)
    (hpay:ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val .direct loss)*ctx.fullEnergy y.val+err) :
    Nonempty (ActualLiteralLocalWitness ctx
      (ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T) R err common expensive x) :=
  ⟨actualLiteralLocalWitness.single ctx _ R err common expensive x y .direct loss hloss hstep hpay
    (by simp) (fun _=>hbudget)⟩
end
end Falconer
