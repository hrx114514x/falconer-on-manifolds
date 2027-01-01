import Falconer.ActualLiteralGlobalDispatch
open Set MeasureTheory Metric
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N:ℕ}

/-- Assemble concrete positive, raw, and lifted local witness
families. The selected profile representative, direct descriptor
and near/far threshold are not supplied by analytic hypotheses;
they are derived by the exact original dispatch. -/
theorem actualLiteral_global_local_from_six_rules
    (ctx:ActualLiteralNamedContext E d N) (base:ℕ)
    (sep dmin dmax GM GA c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hq:0<ctx.q) (hsq:ctx.s≤ctx.q) (R err common expensive:ℝ) :
    let good := ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T
    let A := ActualLiteralAdmissible E V d good
    let Paid := fun (x:A) => Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x)
    let Pos := fun a t i P Q (hx:(ActualLiteralFullState.raw (.positive a t i P Q):ActualLiteralFullState E V d).valid)
      (hg:good (.raw (.positive a t i P Q))) => (⟨.raw (.positive a t i P Q),hx,hg⟩:A)
    let Raw := fun a₀ t₀ a v i P Q m₁ m₂
      (hx:(ActualLiteralFullState.raw (.angular a₀ t₀ a v i P Q m₁ m₂):ActualLiteralFullState E V d).valid)
      (hg:good (.raw (.angular a₀ t₀ a v i P Q m₁ m₂))) =>
      (⟨.raw (.angular a₀ t₀ a v i P Q m₁ m₂),hx,hg⟩:A)
    let Lift := fun a₀ t₀ a v i P Q u w
      (hx:(ActualLiteralFullState.lifted a₀ t₀ a v i P Q u w:ActualLiteralFullState E V d).valid)
      (hg:good (.lifted a₀ t₀ a v i P Q u w)) => (⟨.lifted a₀ t₀ a v i P Q u w,hx,hg⟩:A)
    (∀ a t i P Q hx hg,a+100*ctx.q<t→t≤N→
      ∀ p,IsSelectedRepresentative ctx.profile ctx.q N a t p→a+t<2*p→Paid (Pos a t i P Q hx hg))→
    (∀ a t i P Q hx hg,a+100*ctx.q<t→t≤N→
      ∀ p,IsSelectedRepresentative ctx.profile ctx.q N a t p→2*p≤a+t→Paid (Pos a t i P Q hx hg))→
    (∀ a₀ t₀ a v i P Q m₁ m₂ hx hg,a+100*ctx.q<v→v≤N→a₀≤a→v≤t₀→t₀-v≤ctx.s→
      actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v≤a→
      ∀ D∈listedMaskDescriptors ctx.profile ctx.q N a₀ t₀,
        a<D.1→D.1≤v→D.2.1=actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a→Paid (Raw a₀ t₀ a v i P Q m₁ m₂ hx hg))→
    (∀ a₀ t₀ a v i P Q u w hx hg,a+100*ctx.q<v→v≤N→a₀≤a→v≤t₀→t₀-v≤ctx.s→
      actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v≤a→
      ∀ D∈listedMaskDescriptors ctx.profile ctx.q N a₀ t₀,
        a<D.1→D.1≤v→D.2.1=actualDescentActiveLength ctx.profile ctx.q N a₀ t₀ a→Paid (Lift a₀ t₀ a v i P Q u w hx hg))→
    (∀ a₀ t₀ a v i P Q m₁ m₂ hx hg,a+100*ctx.q<v→v≤N→a₀≤a→v≤t₀→t₀-v≤ctx.s→
      a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v→Paid (Raw a₀ t₀ a v i P Q m₁ m₂ hx hg))→
    (∀ a₀ t₀ a v i P Q u w hx hg,a+100*ctx.q<v→v≤N→a₀≤a→v≤t₀→t₀-v≤ctx.s→
      a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v→Paid (Lift a₀ t₀ a v i P Q u w hx hg))→
    ∀ x:A,x.val.frame.start+100*ctx.q<x.val.frame.finish→Paid x := by
  dsimp only
  intro HS HP HR HL HFraw HFlift
  apply actualLiteral_global_dispatch ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T hq hsq R err common expensive
  · rintro ⟨x,hv,hg⟩ a t i P Q he hwidth ht p hp hbranch
    change x=.raw (.positive a t i P Q) at he
    subst x
    exact HS a t i P Q hv hg hwidth ht p hp hbranch
  · rintro ⟨x,hv,hg⟩ a t i P Q he hwidth ht p hp hbranch
    change x=.raw (.positive a t i P Q) at he
    subst x
    exact HP a t i P Q hv hg hwidth ht p hp hbranch
  · rintro ⟨x,hx,hg⟩ a₀ t₀ a v i he hwidth hv ha₀ hvt hslack hsplit D hD hDa hDv hDL
    change x.frame=.angular a₀ t₀ a v i at he
    cases x with
    | raw x=>
      cases x with
      | positive a' t' i' P Q=>contradiction
      | angular a₀' t₀' a' v' i' P Q m₁ m₂=>
        change ActualDescentFrame.angular a₀' t₀' a' v' i'=.angular a₀ t₀ a v i at he
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ActualDescentFrame.angular.inj he
        exact HR a₀' t₀' a' v' i' P Q m₁ m₂ hx hg hwidth hv ha₀ hvt hslack hsplit D hD hDa hDv hDL
    | lifted a₀' t₀' a' v' i' P Q u w=>
      change ActualDescentFrame.angular a₀' t₀' a' v' i'=.angular a₀ t₀ a v i at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ActualDescentFrame.angular.inj he
      exact HL a₀' t₀' a' v' i' P Q u w hx hg hwidth hv ha₀ hvt hslack hsplit D hD hDa hDv hDL
  · rintro ⟨x,hx,hg⟩ a₀ t₀ a v i he hwidth hv ha₀ hvt hslack hsplit
    change x.frame=.angular a₀ t₀ a v i at he
    cases x with
    | raw x=>
      cases x with
      | positive a' t' i' P Q=>contradiction
      | angular a₀' t₀' a' v' i' P Q m₁ m₂=>
        change ActualDescentFrame.angular a₀' t₀' a' v' i'=.angular a₀ t₀ a v i at he
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ActualDescentFrame.angular.inj he
        exact HFraw a₀' t₀' a' v' i' P Q m₁ m₂ hx hg hwidth hv ha₀ hvt hslack hsplit
    | lifted a₀' t₀' a' v' i' P Q u w=>
      change ActualDescentFrame.angular a₀' t₀' a' v' i'=.angular a₀ t₀ a v i at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ActualDescentFrame.angular.inj he
      exact HFlift a₀' t₀' a' v' i' P Q u w hx hg hwidth hv ha₀ hvt hslack hsplit
end
end Falconer
