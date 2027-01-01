import Falconer.ActualNamedDescentFrames

open Set
open scoped BigOperators
namespace Falconer
noncomputable section

/-- Global finite descent on literal original frame transitions.
Only the actual compensated local transition sums, their branch
counts/loss budgets and terminal analytic bound are supplied.
All path existence, termination, representative and episode
accounting are discharged by the actual frame rules. -/
theorem actual_named_descent_global
    {X : Type*} (child : X→Finset X) (F loss branch : X→ℝ)
    (frame : X→ActualDescentFrame) (kind : X→X→FalconerStep)
    (A : ℕ→ℝ) (q s N : ℕ) (hq : 0<q) (hs : 0<s) (hscale : 20*s≤100*q)
    {R err common expensive terminal : ℝ}
    (hR : 1≤R) (herr : 0≤err) (hc : 0≤common) (he : 0≤expensive)
    (hF : ∀ x, 0≤F x) (hloss : ∀ x, 0≤loss x) (hbranch : ∀ x, 0≤branch x)
    (hcard : ∀ x, ((child x).card:ℝ)≤R^(branch x))
    (hstep : ∀ x, (child x).Nonempty →
      F x≤R^(loss x)*(∑ y∈child x,F y)+err)
    (hcomplete : ∀ x, (frame x).start+100*q<(frame x).finish→(child x).Nonempty)
    (hterminal : ∀ x, (frame x).finish≤(frame x).start+100*q→F x≤terminal)
    (hframe : ∀ x y, y∈child x → ActualNamedStep A q s N (frame x) (frame y) (kind x y))
    (hlo : ∀ x y, y∈child x → kind x y=.low → loss x+branch x≤common)
    (hhi : ∀ x y, y∈child x → kind x y≠.low → loss x+branch x≤common+expensive)
    (x : X) (ht0 : (frame x).finish≤N) :
    let M := 4*(N/q)+5
    let K := M+N/s
    F x≤R^((K:ℝ)*common+(M:ℝ)*expensive)*(terminal+(K:ℝ)*err) := by
  apply actual_paid_descent_global child F loss branch (fun x => (frame x).rank N)
    A q s N hq hs (fun x => (frame x).start) (fun x => (frame x).finish) kind
    (fun x => (frame x).isAngular) hR herr hc he hF hloss hbranch hcard hstep
    (fun x hx => hterminal x (le_of_not_gt (fun h => hx (hcomplete x h)))) _ _ _ _ _ _ _ _ _ _
    hlo hhi x ht0
  · exact fun x y hy => ((hframe x y hy).depths hq hs).2.2.2.2
  · exact fun x y hy => ((hframe x y hy).depths hq hs).1
  · exact fun x y hy => ((hframe x y hy).depths hq hs).2.1
  · intro x y hy hk
    exact ActualNamedStep.suffix_drop hq (hk ▸ hframe x y hy)
  · intro x y hy hk
    exact ActualNamedStep.low_drop (hk ▸ hframe x y hy)
  · exact fun x y hy hk => (hframe x y hy).HD_rep hq hk
  · intro x y hy hk
    exact ActualNamedStep.high_switch (hk ▸ hframe x y hy)
  · intro x y hy hk
    exact ActualNamedStep.far_switch (hk ▸ hframe x y hy)
  · exact fun x y hy hh hf => (hframe x y hy).other_switch hh hf
  · intro x y hy hk
    by_cases H : ∃ p∈actualDescentRepresentatives A q N, (frame x).start<p ∧ p≤(frame y).start
    · exact Or.inl H
    · right
      intro z hz
      exact (ActualNamedStep.near_next_charge hq hscale (hk ▸ hframe x y hy) (hframe y z hz)).resolve_left H
end
end Falconer
