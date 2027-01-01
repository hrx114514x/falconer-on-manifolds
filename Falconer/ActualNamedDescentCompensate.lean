import Falconer.ActualNamedDescentGlobal

open scoped BigOperators
namespace Falconer
noncomputable section

/-- A literal frame's actual compensated energy. -/
def actualFramePaidEnergy (A : ℕ→ℝ) (l : ℝ) (q : ℕ) (R : ℝ)
    (x : ActualDescentFrame) (f : ℝ) : ℝ :=
  R^(actualFramePotential A l q x-2*A x.start)*f

/-- Exact profile payment for every analytic outgoing child, summed
over the actual finite child set, and one uniformly bounded normalized
remainder. No conditional profile payment is supplied by caller. -/
theorem actual_named_descent_compensated_step
    {X : Type*} (child : X→Finset X) (energy loss : X→ℝ)
    (frame : X→ActualDescentFrame) (kind : X→X→FalconerStep)
    (A : ℕ→ℝ) (l : ℝ) (hLip : ∀ m n : ℕ, m≤n → |A n-A m|≤l*((n:ℝ)-m))
    (q s N : ℕ) (hq : 0<q) (hs : 0<s) (hsq : s≤q) (hl : 0≤l)
    {R err : ℝ} (hR : 1≤R) (herr : 0≤err)
    (henergy : ∀ x, 0≤energy x)
    (hvalid : ∀ x, (frame x).start≤(frame x).finish)
    (hframe : ∀ x y, y∈child x → ActualNamedStep A q s N (frame x) (frame y) (kind x y))
    (hstep : ∀ x, (child x).Nonempty →
      energy x≤(∑ y∈child x, R^(-2*(A (frame y).start-A (frame x).start)+
        actualNamedStepCost A (frame x) (frame y) (kind x y)+loss x)*energy y)+err)
    (x : X) (hx : (child x).Nonempty) :
    actualFramePaidEnergy A l q R (frame x) (energy x) ≤
      R^(loss x)*(∑ y∈child x,actualFramePaidEnergy A l q R (frame y) (energy y))+
      R^(l*(10*q))*err := by
  have hp : 0<R := by linarith
  let parent := R^(actualFramePotential A l q (frame x)-2*A (frame x).start)
  have hparent : 0≤parent := by dsimp [parent]; positivity
  let v (y:X) := R^(-2*(A (frame y).start-A (frame x).start)+
        actualNamedStepCost A (frame x) (frame y) (kind x y)+loss x)*energy y
  let pay (y:X) := R^(loss x)*actualFramePaidEnergy A l q R (frame y) (energy y)
  have hpay : ∀ y∈child x, parent*v y≤pay y := by
    intro y hy
    have H := (hframe x y hy).cost_paid hLip hq hs hsq
    dsimp [parent,v,pay,actualFramePaidEnergy]
    rw [← mul_assoc,← Real.rpow_add hp,← mul_assoc,← Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (henergy y)
  have herror : parent*err≤R^(l*(10*q))*err := by
    have H := intervalPotential_start_bound A l (10*q) (frame x).start (frame x).finish (hvalid x)
    dsimp [parent,actualFramePotential]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR (by push_cast at H ⊢; linarith)) herr
  calc
    _ ≤ parent*((∑ y∈child x,v y)+err) := mul_le_mul_of_nonneg_left (hstep x hx) hparent
    _ = (∑ y∈child x,parent*v y)+parent*err := by rw [mul_add,Finset.mul_sum]
    _ ≤ (∑ y∈child x,pay y)+R^(l*(10*q))*err :=
      add_le_add (Finset.sum_le_sum hpay) herror
    _ = _ := by dsimp [pay]; rw [Finset.mul_sum]

/-- Final numerical form for any actual state family with the literal
frame rules. The raw local estimates and the terminal raw energy
are the only analytic transition inputs; potential payment, maximum
path, branching and errors are handled exactly. -/
theorem actual_named_descent_raw_global
    {X : Type*} (child : X→Finset X) (energy loss branch : X→ℝ)
    (frame : X→ActualDescentFrame) (kind : X→X→FalconerStep)
    (A : ℕ→ℝ) (l : ℝ) (hLip : ∀ m n : ℕ, m≤n → |A n-A m|≤l*((n:ℝ)-m))
    (q s N : ℕ) (hq : 0<q) (hs : 0<s) (hsq : s≤q) (hl : 0≤l)
    {R err common expensive termLoss : ℝ}
    (hR : 1≤R) (herr : 0≤err) (hc : 0≤common) (he : 0≤expensive)
    (henergy : ∀ x, 0≤energy x)
    (hloss : ∀ x, 0≤loss x) (hbranch : ∀ x, 0≤branch x)
    (hcard : ∀ x, ((child x).card:ℝ)≤R^(branch x))
    (hvalid : ∀ x, (frame x).start≤(frame x).finish)
    (hframe : ∀ x y, y∈child x → ActualNamedStep A q s N (frame x) (frame y) (kind x y))
    (hstep : ∀ x, (child x).Nonempty →
      energy x≤(∑ y∈child x, R^(-2*(A (frame y).start-A (frame x).start)+
        actualNamedStepCost A (frame x) (frame y) (kind x y)+loss x)*energy y)+err)
    (hcomplete : ∀ x, (frame x).start+100*q<(frame x).finish→(child x).Nonempty)
    (hterminal : ∀ x, (frame x).finish≤(frame x).start+100*q→energy x≤R^termLoss)
    (hlo : ∀ x y, y∈child x → kind x y=.low → loss x+branch x≤common)
    (hhi : ∀ x y, y∈child x → kind x y≠.low → loss x+branch x≤common+expensive)
    (x : X) (ht0 : (frame x).finish≤N) :
    let M := 4*(N/q)+5
    let K := M+N/s
    actualFramePaidEnergy A l q R (frame x) (energy x) ≤
      R^((K:ℝ)*common+(M:ℝ)*expensive)*
        (R^(l*(10*q)+termLoss)+(K:ℝ)*(R^(l*(10*q))*err)) := by
  let F := fun x => actualFramePaidEnergy A l q R (frame x) (energy x)
  have hF (x:X) : 0≤F x := by dsimp [F,actualFramePaidEnergy]; exact mul_nonneg (by positivity) (henergy x)
  have hscale : 20*s≤100*q := by omega
  have hterm (x:X) (hx : (frame x).finish≤(frame x).start+100*q) :
      F x≤R^(l*(10*q)+termLoss) := by
    have H := intervalPotential_start_bound A l (10*q) (frame x).start (frame x).finish (hvalid x)
    dsimp [F,actualFramePaidEnergy,actualFramePotential]
    calc
      _ ≤ R^(actualFramePotential A l q (frame x)-2*A (frame x).start)*R^termLoss :=
        mul_le_mul_of_nonneg_left (hterminal x hx) (by positivity)
      _ = R^(actualFramePotential A l q (frame x)-2*A (frame x).start+termLoss) :=
        (Real.rpow_add (by linarith : 0<R) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR (by
        dsimp [actualFramePotential]; push_cast at H ⊢; linarith)
  exact actual_named_descent_global child F loss branch frame kind A q s N hq hs hscale
    hR (by positivity) hc he hF hloss hbranch hcard
    (actual_named_descent_compensated_step child energy loss frame kind A l hLip q s N hq hs hsq hl
      hR herr henergy hvalid hframe hstep) hcomplete hterm hframe hlo hhi x ht0
end
end Falconer
