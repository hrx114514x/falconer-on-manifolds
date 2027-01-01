import Falconer.ActualPaidDescentChoice

open Set
open scoped BigOperators
namespace Falconer
noncomputable section

/-- Global paid recursion bound for actual finite children and actual
profile representatives. Every path is constructed by maximizing the
paid child energy; its existence and finite termination are proved.
The six transition estimates enter only through the compensated local
sum bounds, and the true non-low schedule charges remain explicit.
This theorem does not assert that the analytic estimates hold. -/
theorem actual_paid_descent_global
    {X : Type*} (child : X→Finset X) (F loss branch : X→ℝ) (rank : X→ℕ)
    (A : ℕ→ℝ) (q s N : ℕ) (hq : 0<q) (hs : 0<s)
    (a t : X→ℕ) (kind : X→X→FalconerStep) (angular : X→Bool)
    {R err common expensive terminal : ℝ}
    (hR : 1≤R) (herr : 0≤err) (hc : 0≤common) (he : 0≤expensive)
    (hF : ∀ x, 0≤F x) (hloss : ∀ x, 0≤loss x) (hbranch : ∀ x, 0≤branch x)
    (hcard : ∀ x, ((child x).card:ℝ)≤R^(branch x))
    (hstep : ∀ x, (child x).Nonempty →
      F x≤R^(loss x)*(∑ y∈child x,F y)+err)
    (hterminal : ∀ x, ¬(child x).Nonempty → F x≤terminal)
    (hRank : ∀ x y, y∈child x → rank y<rank x)
    (hamono : ∀ x y, y∈child x → a x≤a y)
    (htmono : ∀ x y, y∈child x → t y≤t x)
    (hsuffix : ∀ x y, y∈child x → kind x y=.suffix → t y+q≤t x)
    (hlow : ∀ x y, y∈child x → kind x y=.low → t y+s≤t x)
    (hHD : ∀ x y, y∈child x → kind x y=.high ∨ kind x y=.direct →
      a x<a y ∧ a y∈actualDescentRepresentatives A q N)
    (hhigh : ∀ x y, y∈child x → kind x y=.high → angular x=false ∧ angular y=true)
    (hfar : ∀ x y, y∈child x → kind x y=.far → angular x=true ∧ angular y=false)
    (hother : ∀ x y, y∈child x → kind x y≠.high → kind x y≠.far → angular y=angular x)
    (hnear : ∀ x y, y∈child x → kind x y=.near →
      (∃ p∈actualDescentRepresentatives A q N, a x<p ∧ p≤a y) ∨
        (∀ z∈child y, kind y z=.direct))
    (hlo : ∀ x y, y∈child x → kind x y=.low → loss x+branch x≤common)
    (hhi : ∀ x y, y∈child x → kind x y≠.low → loss x+branch x≤common+expensive)
    (x : X) (ht0 : t x≤N) :
    let M := 4*(N/q)+5
    let K := M+N/s
    F x≤R^((K:ℝ)*common+(M:ℝ)*expensive)*(terminal+(K:ℝ)*err) := by
  obtain ⟨n,hn,ht,hmem⟩ := actualPaidDescent_terminal_exists child F rank hRank x
  let path := actualPaidDescentPath child F x
  let a' := fun j => a (path j)
  let t' := fun j => t (path j)
  let kind' := fun j => kind (path j) (path (j+1))
  let angular' := fun j => angular (path j)
  have hnear' : ∀ j<n, kind' j=.near →
      (∃ p∈actualDescentRepresentatives A q N, a' j<p ∧ p≤a' (j+1)) ∨
        (j+1<n ∧ kind' (j+1)=.direct) ∨ j+1=n := by
    intro j hj hk
    rcases hnear _ _ (hmem j hj) hk with H|H
    · exact Or.inl H
    · by_cases h : j+1<n
      · exact Or.inr (Or.inl ⟨h,H _ (hmem (j+1) h)⟩)
      · exact Or.inr (Or.inr (by omega))
  have HC := actualDescent_schedule_count A q s N n hq hs a' t' kind' angular' ht0
    (fun j hj => hamono _ _ (hmem j hj)) (fun j hj => htmono _ _ (hmem j hj))
    (fun j hj => hsuffix _ _ (hmem j hj)) (fun j hj => hlow _ _ (hmem j hj))
    (fun j hj => hHD _ _ (hmem j hj))
    (fun j hj => hhigh _ _ (hmem j hj)) (fun j hj => hfar _ _ (hmem j hj))
    (fun j hj => hother _ _ (hmem j hj)) hnear'
  let M := 4*(N/q)+5
  let K := M+N/s
  have hnK : n≤K := HC.2.2
  let F' := fun j => F (path j)
  let loss' := fun j => loss (path j)+branch (path j)
  have Hstep : ∀ j, F' j≤R^(loss' j)*F' (j+1)+err :=
    fun j => actualPaidDescent_step_max child F loss branch hR herr hF hloss hbranch hcard hstep (path j)
  have Hbound := descent_terminal_bound F' loss' (fun j => kind' j=.low)
    n M hR herr hc he (fun j => add_nonneg (hloss _) (hbranch _))
    (fun j hj => hlo _ _ (hmem j hj)) (fun j hj => hhi _ _ (hmem j hj))
    HC.1 Hstep (hF (path n)) (hterminal (path n) ht)
  have hterminal' : 0≤terminal := (hF _).trans (hterminal _ ht)
  dsimp only
  change F' 0≤_
  refine Hbound.trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hR ?_)
    (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hnK) herr) _)
    (by positivity) (by positivity))
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hnK) hc) _

end
end Falconer
