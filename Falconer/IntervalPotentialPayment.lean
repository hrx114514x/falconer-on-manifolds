import Falconer.Descent

/-! The finite interval potential and the three nonzero payments of §6.
The selecting inner interval is represented by its endpoints and the minimum
property there; no analytic transition estimate is asserted here. -/
namespace Falconer

def IsIntervalPotential (A : ℕ → ℝ) (l : ℝ) (h a t : ℕ) (V : ℝ) : Prop :=
  (∃ i j : ℕ, a ≤ i ∧ i ≤ j ∧ j ≤ t ∧
      V = A i + A j + l * max 0 ((h : ℝ) - j + i)) ∧
  ∀ i j : ℕ, a ≤ i → i ≤ j → j ≤ t →
      V ≤ A i + A j + l * max 0 ((h : ℝ) - j + i)

theorem exists_intervalPotential (A : ℕ → ℝ) (l : ℝ) (h a t : ℕ)
    (hat : a ≤ t) :
    ∃ V, IsIntervalPotential A l h a t V := by
  let P := ((Finset.Icc a t).product (Finset.Icc a t)).filter
    (fun p : ℕ × ℕ => p.1 ≤ p.2)
  let F (p : ℕ × ℕ) := A p.1 + A p.2 + l * max 0 ((h : ℝ) - p.2 + p.1)
  have hP : P.Nonempty := ⟨(a, a), by simp [P, hat]⟩
  obtain ⟨⟨i,j⟩, hijP, hmin⟩ := P.exists_min_image F hP
  have hf := Finset.mem_filter.mp hijP
  have hp := Finset.mem_product.mp hf.1
  refine ⟨F (i,j), ⟨i,j,(Finset.mem_Icc.mp hp.1).1,hf.2,(Finset.mem_Icc.mp hp.2).2,rfl⟩, ?_⟩
  intro u v hau huv hvt
  exact hmin (u,v) (by simp [P, hau, huv, hvt, huv.trans hvt, hau.trans huv])

noncomputable def intervalPotential (A : ℕ → ℝ) (l : ℝ) (h a t : ℕ) : ℝ :=
  if hat : a ≤ t then Classical.choose (exists_intervalPotential A l h a t hat) else 0

theorem intervalPotential_spec (A : ℕ → ℝ) (l : ℝ) (h a t : ℕ) (hat : a ≤ t) :
    IsIntervalPotential A l h a t (intervalPotential A l h a t) := by
  simpa [intervalPotential, hat] using
    (Classical.choose_spec (exists_intervalPotential A l h a t hat))

theorem IsIntervalPotential.le_separated {A : ℕ → ℝ} {l V : ℝ} {h a t i j : ℕ}
    (hV : IsIntervalPotential A l h a t V) (hai : a ≤ i) (hij : i+h ≤ j)
    (hjt : j ≤ t) : V ≤ A i + A j := by
  have hr : (i : ℝ) + h ≤ j := by exact_mod_cast hij
  simpa [max_eq_left (show (h : ℝ) - j + i ≤ 0 by linarith)] using
    hV.2 i j hai (by omega) hjt

theorem intervalPotential_restrict (A : ℕ → ℝ) (l : ℝ) (h : ℕ)
    {a b s t : ℕ} (hab : a ≤ b) (hbs : b ≤ s) (hst : s ≤ t) :
    intervalPotential A l h a t ≤ intervalPotential A l h b s := by
  obtain ⟨i,j,hbi,hij,hjs,heq⟩ := (intervalPotential_spec A l h b s hbs).1
  rw [heq]
  exact (intervalPotential_spec A l h a t (by omega)).2 i j (hab.trans hbi) hij (hjs.trans hst)

theorem intervalPotential_start_bound (A : ℕ → ℝ) (l : ℝ) (h a t : ℕ)
    (hat : a ≤ t) : intervalPotential A l h a t ≤ 2 * A a + l * h := by
  have h0 := (intervalPotential_spec A l h a t hat).2 a a le_rfl le_rfl hat
  have hh : (h : ℝ) - a + a = h := by ring
  rw [hh, max_eq_right (Nat.cast_nonneg h)] at h0
  linarith

theorem intervalPotential_separated_minimizer (A : ℕ → ℝ) (l : ℝ)
    (hLip : ∀ m n : ℕ, m ≤ n → |A n - A m| ≤ l * ((n : ℝ) - m))
    {h a t : ℕ} (hwidth : a + h ≤ t) :
    ∃ i j : ℕ, a ≤ i ∧ j ≤ t ∧ i + h ≤ j ∧
      intervalPotential A l h a t = A i + A j := by
  obtain ⟨i,j,hai,hjt,hgap,hmin⟩ := exists_separated_potential_minimizer A l hLip hwidth
  have hV := intervalPotential_spec A l h a t (by omega)
  obtain ⟨u,v,hau,huv,hvt,heq⟩ := hV.1
  refine ⟨i,j,hai,hjt,hgap,le_antisymm (hV.le_separated hai hgap hjt) ?_⟩
  rw [heq]
  exact hmin u v hau huv hvt

def IsDepthMinimum (A : ℕ → ℝ) (a t m : ℕ) : Prop :=
  a ≤ m ∧ m ≤ t ∧ ∀ n : ℕ, a ≤ n → n ≤ t → A m ≤ A n

theorem exists_depthMinimum (A : ℕ → ℝ) {a t : ℕ} (hat : a ≤ t) :
    ∃ m, IsDepthMinimum A a t m := by
  obtain ⟨m,hm,hmin⟩ := (Finset.Icc a t).exists_min_image A ⟨a, by simp [hat]⟩
  refine ⟨m,(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2, ?_⟩
  intro n han hnt
  exact hmin n (Finset.mem_Icc.mpr ⟨han,hnt⟩)

/-- Actual minimum of the profile on a nonempty finite interval. -/
noncomputable def depthMinimumValue (A : ℕ → ℝ) (a t : ℕ) : ℝ :=
  if hat : a ≤ t then A (Classical.choose (exists_depthMinimum A hat)) else 0

theorem depthMinimumValue_spec (A : ℕ → ℝ) {a t : ℕ} (hat : a ≤ t) :
    ∃ m, IsDepthMinimum A a t m ∧ depthMinimumValue A a t = A m := by
  refine ⟨Classical.choose (exists_depthMinimum A hat),
    Classical.choose_spec (exists_depthMinimum A hat), ?_⟩
  simp [depthMinimumValue, hat]

/-- This is k(a,p) in §2 and §5; the same expression with anchor p
and suffix interval [p,t] gives the suffix cost. -/
noncomputable def profileIntervalCost (A : ℕ → ℝ) (anchor a t : ℕ) : ℝ :=
  A anchor - depthMinimumValue A a t

theorem profileIntervalCost_nonneg (A : ℕ → ℝ) {anchor a t : ℕ}
    (ha : a ≤ anchor) (ht : anchor ≤ t) :
    0 ≤ profileIntervalCost A anchor a t := by
  obtain ⟨m, hm, heq⟩ := depthMinimumValue_spec A (ha.trans ht)
  unfold profileIntervalCost
  rw [heq]
  linarith [hm.2.2 anchor ha ht]

theorem intervalPotential_lower_bound (A : ℕ → ℝ) (l b : ℝ) {h a t : ℕ}
    (hat : a ≤ t) (hl : 0 ≤ l) (hA : ∀ i, a ≤ i → i ≤ t → b ≤ A i) :
    2*b ≤ intervalPotential A l h a t := by
  obtain ⟨i,j,hai,hij,hjt,heq⟩ := (intervalPotential_spec A l h a t hat).1
  rw [heq]
  have hpen : 0 ≤ l * max 0 ((h : ℝ) - j + i) :=
    mul_nonneg hl (le_max_left _ _)
  linarith [hA i hai (hij.trans hjt), hA j (hai.trans hij) hjt]

/-- For the discretized monotone d-Lipschitz mass profile, subtracting
the reference slope S in [0,d] gives the d/N-Lipschitz excess. -/
theorem discrete_profile_excess_lipschitz
    (mass : ℕ → ℝ) {d S N : ℝ} (hN : 0 < N) (hS : 0 ≤ S) (hSd : S ≤ d)
    (hm : ∀ i j : ℕ, i ≤ j → 0 ≤ mass j - mass i ∧
      mass j - mass i ≤ (d/N) * ((j : ℝ) - i)) :
    ∀ i j : ℕ, i ≤ j →
      |(mass j - S*((j : ℝ)/N)) - (mass i - S*((i : ℝ)/N))| ≤
        (d/N) * ((j : ℝ) - i) := by
  intro i j hij
  have hdiff : 0 ≤ (j : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hij)
  have hscale : 0 ≤ (S/N) * ((j : ℝ) - i) := mul_nonneg (div_nonneg hS hN.le) hdiff
  have hscale' : (S/N) * ((j : ℝ) - i) ≤ (d/N) * ((j : ℝ) - i) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hSd hN.le) hdiff
  have heq : (mass j - S*((j : ℝ)/N)) - (mass i - S*((i : ℝ)/N)) =
      (mass j - mass i) - (S/N)*((j : ℝ) - i) := by ring
  rw [heq, abs_le]
  obtain ⟨hm0, hm1⟩ := hm i j hij
  constructor <;> linarith

/-- Suffix replacement: the larger member belongs to the selecting
inner interval, by the gap and the two-q endpoint margin. -/
theorem intervalPotential_suffix_payment
    (A : ℕ → ℝ) (l : ℝ)
    (hLip : ∀ m n : ℕ, m ≤ n → |A n - A m| ≤ l * ((n : ℝ) - m))
    {q a p t lo hi m : ℕ} (hwidth : a + 100*q < t)
    (hsuffix : a+t < 2*p) (hlo : lo ≤ a+2*q)
    (hphi : p ≤ hi) (hinner : ∀ n, lo ≤ n → n ≤ hi → A p ≤ A n)
    (hm : IsDepthMinimum A p t m) :
    A p - A m ≤ intervalPotential A l (10*q) a p -
      intervalPotential A l (10*q) a t := by
  obtain ⟨i,j,hai,hjp,hgap,heq⟩ :=
    intervalPotential_separated_minimizer A l hLip (h:=10*q) (a:=a) (t:=p) (by omega)
  rcases hm with ⟨hpm,hmt,_⟩
  have hj := hinner j (by omega) (by omega)
  have hV := intervalPotential_spec A l (10*q) a t (by omega)
  have hp := hV.le_separated (i:=i) (j:=m) hai (by omega : i+10*q ≤ m) hmt
  linarith

/-- High-frequency replacement in the interval belonging to the selected
parent, allowing the stated high-frequency shortening of at most q. -/
theorem intervalPotential_high_payment
    (A : ℕ → ℝ) (l : ℝ)
    (hLip : ∀ m n : ℕ, m ≤ n → |A n - A m| ≤ l * ((n : ℝ) - m))
    {q a p t v lo hi m : ℕ} (hwidth : a + 100*q < t)
    (hhalf : 2*p ≤ a+t) (hshort : t ≤ v+q) (hvt : v ≤ t)
    (hlop : lo ≤ p) (hhi : t ≤ hi+2*q)
    (hinner : ∀ n, lo ≤ n → n ≤ hi → A p ≤ A n)
    (hm : IsDepthMinimum A a p m) :
    A p - A m ≤ intervalPotential A l (10*q) p v -
      intervalPotential A l (10*q) a t := by
  obtain ⟨i,j,hpi,hjv,hgap,heq⟩ :=
    intervalPotential_separated_minimizer A l hLip (h:=10*q) (a:=p) (t:=v) (by omega)
  rcases hm with ⟨ham,hmp,_⟩
  have hiA := hinner i (by omega) (by omega)
  have hV := intervalPotential_spec A l (10*q) a t (by omega)
  have hp := hV.le_separated (i:=m) (j:=j) ham (by omega : m+10*q ≤ j) (by omega : j ≤ t)
  linarith

/-- Direct step: if the cost is positive the prefix minimizer lies
strictly left of the originating interval's selecting inner interval.
Consequently the smaller child minimizer is inside that interval.
Zero cost follows from interval monotonicity, not this argument. -/
theorem intervalPotential_direct_payment
    (A : ℕ → ℝ) (l : ℝ)
    (hLip : ∀ m n : ℕ, m ≤ n → |A n - A m| ≤ l * ((n : ℝ) - m))
    {q a p v b₀ u₀ L lo hi m : ℕ} (hwidth : a+100*q < v)
    (hnear : v ≤ a+2*L) (horigin : b₀+2*L ≤ u₀)
    (hbalance : p+p ≤ a+v+2*q) (hlop : lo ≤ p) (hphi : p ≤ hi)
    (hlo : lo ≤ b₀+2*q) (hhi : u₀ ≤ hi+2*q)
    (hinner : ∀ n, lo ≤ n → n ≤ hi → A p ≤ A n)
    (hm : IsDepthMinimum A a p m) :
    A p - A m ≤ intervalPotential A l (10*q) p v -
      intervalPotential A l (10*q) a v := by
  rcases hm with ⟨ham,hmp,_⟩
  have hap : a ≤ p := by omega
  have hpv : p ≤ v := by omega
  by_cases hc : A m < A p
  · have hml : m < lo := by
      by_cases hh : m < lo
      · exact hh
      · exact False.elim ((not_lt_of_ge (hinner m (by omega) (by omega))) hc)
    have hvu : v < u₀+2*q := by omega
    obtain ⟨i,j,hpi,hjv,hgap,heq⟩ :=
      intervalPotential_separated_minimizer A l hLip (h:=10*q) (a:=p) (t:=v) (by omega)
    have hiA := hinner i (by omega) (by omega)
    have hV := intervalPotential_spec A l (10*q) a v (by omega)
    have hp := hV.le_separated (i:=m) (j:=j) ham (by omega : m+10*q ≤ j) hjv
    linarith
  · have hmono := intervalPotential_restrict A l (10*q) hap hpv (le_refl v)
    linarith
end Falconer
