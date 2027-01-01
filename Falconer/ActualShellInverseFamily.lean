import Falconer.ActualMorseCoefficient
import Falconer.FrozenMorseMoment

/-! The frozen inverse is a smooth finite-word family on the open
parameter collar, with uniform word-order and common finite support.
No normed ring of differential operators is needed. -/
open Set
open scoped ContDiff PowerSeries BigOperators Pointwise
namespace Falconer

section ParametricWords
variable {P I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def SmoothFrozenFamily (A : Set P) (F : P → FrozenWord I) : Prop :=
  ∃ t : List ((P → ℂ) × FreeMonoid I),
    (∀ q ∈ t, ContDiffOn ℝ ∞ q.1 A) ∧
    ∀ p, F p = (t.map fun q => (MonoidAlgebra.single q.2 (q.1 p) : FrozenWord I)).sum

theorem smoothFrozen_single (A : Set P) (w : FreeMonoid I)
    {f : P → ℂ} (hf : ContDiffOn ℝ ∞ f A) :
    SmoothFrozenFamily A (fun p => Finsupp.single w (f p)) := by
  exact ⟨[(f,w)], by simpa, fun p => by simp⟩

theorem smoothFrozen_zero (A : Set P) :
    SmoothFrozenFamily A (fun _ => (0 : FrozenWord I)) :=
  ⟨[], by simp, by simp⟩

theorem smoothFrozen_add {A : Set P} {F G : P → FrozenWord I}
    (hF : SmoothFrozenFamily A F) (hG : SmoothFrozenFamily A G) :
    SmoothFrozenFamily A (fun p => F p + G p) := by
  obtain ⟨t,ht,he⟩ := hF
  obtain ⟨s,hs,hf⟩ := hG
  refine ⟨t++s, ?_, fun p => by dsimp only; rw [he,hf,List.map_append,List.sum_append]⟩
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact ht q h
  · exact hs q h

theorem smoothFrozen_neg {A : Set P} {F : P → FrozenWord I}
    (hF : SmoothFrozenFamily A F) :
    SmoothFrozenFamily A (fun p => - F p) := by
  obtain ⟨t,ht,he⟩ := hF
  refine ⟨t.map (fun q => ((fun p => -q.1 p),q.2)), ?_, ?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact (ht r hr).neg
  · intro p
    dsimp only
    rw [he,List.map_map]
    clear he
    induction t with
    | nil => simp
    | cons q t ih =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,neg_add]
      rw [ih (fun q hq => ht q (by simp [hq]))]
      simp [MonoidAlgebra.single, Finsupp.single_neg]

theorem smoothFrozen_sum {K : Type*} {A : Set P}
    (s : Finset K) (F : K → P → FrozenWord I)
    (h : ∀ k ∈ s, SmoothFrozenFamily A (F k)) :
    SmoothFrozenFamily A (fun p => ∑ k ∈ s, F k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (smoothFrozen_zero (I := I) A)
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact smoothFrozen_add (h k (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem smoothFrozen_single_mul {A : Set P} (w : FreeMonoid I)
    {f : P → ℂ} (hf : ContDiffOn ℝ ∞ f A)
    {G : P → FrozenWord I} (hG : SmoothFrozenFamily A G) :
    SmoothFrozenFamily A (fun p => (MonoidAlgebra.single w (f p) : FrozenWord I) * G p) := by
  obtain ⟨t,ht,he⟩ := hG
  refine ⟨t.map (fun q => ((fun p => f p * q.1 p),(w * q.2 : FreeMonoid I))), ?_, ?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact hf.mul (ht r hr)
  · intro p
    dsimp only
    rw [he,List.map_map]
    clear he
    induction t with
    | nil => simp
    | cons q t ih =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,mul_add,
        MonoidAlgebra.single_mul_single]
      rw [ih (fun q hq => ht q (by simp [hq]))]

theorem smoothFrozen_mul {A : Set P} {F G : P → FrozenWord I}
    (hF : SmoothFrozenFamily A F) (hG : SmoothFrozenFamily A G) :
    SmoothFrozenFamily A (fun p => F p * G p) := by
  obtain ⟨t,ht,he⟩ := hF
  have aux : SmoothFrozenFamily A (fun p =>
      (t.map fun q => (MonoidAlgebra.single q.2 (q.1 p) : FrozenWord I)).sum * G p) := by
    clear he
    induction t with
    | nil => simpa using (smoothFrozen_zero (I := I) A)
    | cons q t ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact smoothFrozen_add (smoothFrozen_single_mul q.2 (ht q (by simp)) hG)
        (ih fun q hq => ht q (by simp [hq]))
  convert aux using 1
  funext p
  rw [he]

/-- Each inverse coefficient is smooth on the same collar, provided the
actual leading weight is invertible there (a smooth reciprocal suffices). -/
theorem smoothFrozen_inverse {A : Set P}
    (L : P → (FrozenWord I)⟦X⟧) (u : P → ℂˣ)
    (hU : ContDiffOn ℝ ∞ (fun p => (↑(u p)⁻¹ : ℂ)) A)
    (hL : ∀ n, SmoothFrozenFamily A (fun p => PowerSeries.coeff (FrozenWord I) n (L p))) :
    ∀ n, SmoothFrozenFamily A (fun p => PowerSeries.coeff (FrozenWord I) n
      (ShellInverse.inverse (L p) (frozenWordScalarUnit I (u p)))) := by
  have hunit : SmoothFrozenFamily A
    (fun p => (↑(frozenWordScalarUnit I (u p))⁻¹ : FrozenWord I)) :=
      smoothFrozen_single A 1 hU
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa only [ShellInverse.coeff_inverse_zero] using hunit
    · simp only [ShellInverse.coeff_inverse_of_pos _ _ (Nat.pos_of_ne_zero hn)]
      apply smoothFrozen_mul (smoothFrozen_neg hunit)
      apply smoothFrozen_sum
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hs := Finset.mem_antidiagonal.mp hx'.1
      exact smoothFrozen_mul (hL x.1) (ih x.2 (by omega))

/-- Actual coefficient functions are smooth in the joint parameter,
including where the word disappears from the pointwise support. -/
theorem smoothFrozen_coeff {A : Set P} {F : P → FrozenWord I}
    (hF : SmoothFrozenFamily A F) (w : FreeMonoid I) :
    ContDiffOn ℝ ∞ (fun p => F p w) A := by
  classical
  obtain ⟨t,ht,he⟩ := hF
  simp_rw [he]
  clear he
  induction t with
  | nil => simpa using (contDiffOn_const (c := (0 : ℂ)) (s := A))
  | cons q t ih =>
    simp only [List.map_cons,List.sum_cons,Finsupp.add_apply]
    apply ContDiffOn.add _ (ih fun r hr => ht r (by simp [hr]))
    by_cases h : q.2 = w
    · simpa [h] using ht q (by simp)
    · simpa [Finsupp.single_apply,h] using (contDiffOn_const (c := (0 : ℂ)) (s := A))

theorem smoothFrozen_commonSupport {A : Set P} {F : P → FrozenWord I}
    (hF : SmoothFrozenFamily A F) :
    ∃ S : Finset (FreeMonoid I), ∀ p, (F p).support ⊆ S := by
  classical
  obtain ⟨t,ht,he⟩ := hF
  refine ⟨(t.map Prod.snd).toFinset, ?_⟩
  intro p w hw
  rw [he] at hw
  apply List.mem_toFinset.mpr
  by_contra h
  have hz : ((t.map fun q => (MonoidAlgebra.single q.2 (q.1 p) : FrozenWord I)).sum) w = 0 := by
    clear hw he ht
    induction t with
    | nil => simp
    | cons q t ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at h
      change ((Finsupp.single q.2 (q.1 p) : FreeMonoid I →₀ ℂ) +
        (t.map fun q => Finsupp.single q.2 (q.1 p)).sum) w = 0
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h.1), zero_add]
      exact ih h.2
  exact (Finsupp.mem_support_iff.mp hw) hz

end ParametricWords

section Trace
variable {P E V I ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I] [Fintype ι]

theorem smoothFrozen_freeze {A : Set P} {c : P → E}
    {U : Set E} (hc : ContDiffOn ℝ ∞ c A) (hmap : MapsTo c A U)
    (t : DirectionalWordTable.Table E I)
    (ht : ∀ q ∈ t, ContDiffOn ℝ ∞ q.1 U) :
    SmoothFrozenFamily A (fun p => freezeDirectionalTable t (c p)) := by
  refine ⟨t.map (fun q => ((fun p => (q.1 (c p) : ℂ)), FreeMonoid.ofList q.2)),
    ?_, ?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((ht r hr).comp hc hmap)
  · intro p
    simp only [freezeDirectionalTable,List.map_map,Function.comp_apply]
    rfl

theorem smoothFrozen_actualTrace (axis : I → E) {U : Set E}
    (hU : IsOpen U) {a : V → I → E → ℝ}
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    {k : E → ℝ} (hk : ContDiffOn ℝ ∞ k U)
    {A : Set P} {c : P → E} (hc : ContDiffOn ℝ ∞ c A) (hmap : MapsTo c A U)
    (basis : OrthonormalBasis ι ℝ V) (j : ℕ) :
    SmoothFrozenFamily A (fun p => frozenMorseTrace axis a k (c p) basis j) := by
  unfold frozenMorseTrace
  apply smoothFrozen_sum
  intro σ _
  apply smoothFrozen_freeze hc hmap
  intro q hq
  exact (actualMorse_weighted_table_smoothOn axis hU ha hk _ q hq).1

theorem smoothFrozen_actualSeries (axis : I → E) {U : Set E}
    (hU : IsOpen U) {a : V → I → E → ℝ}
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    {k : E → ℝ} (hk : ContDiffOn ℝ ∞ k U)
    {A : Set P} {c : P → E} (hc : ContDiffOn ℝ ∞ c A) (hmap : MapsTo c A U)
    (basis : OrthonormalBasis ι ℝ V) (j : ℕ) :
    SmoothFrozenFamily A (fun p => PowerSeries.coeff (FrozenWord I) j
      (frozenMorseSeries axis a k (c p) basis)) := by
  simp only [frozenMorseSeries,PowerSeries.coeff_mk]
  exact smoothFrozen_single_mul 1 contDiffOn_const
    (smoothFrozen_actualTrace axis hU ha hk hc hmap basis j)

theorem freezeDirectionalTable_local_order (t : DirectionalWordTable.Table E I)
    (x : E) {n : ℕ} (ht : ∀ q ∈ t, q.2.length ≤ n) :
    freezeDirectionalTable t x ∈ frozenWordOrder I n := by
  classical
  induction t with
  | nil => exact (frozenWordOrder I n).zero_mem
  | cons q t ih =>
    change (MonoidAlgebra.single (FreeMonoid.ofList q.2) ((q.1 x : ℝ) : ℂ) : FrozenWord I) +
      freezeDirectionalTable t x ∈ frozenWordOrder I n
    apply (frozenWordOrder I n).add_mem _ (ih fun r hr => ht r (by simp [hr]))
    intro w hw
    apply Finsupp.single_eq_of_ne
    intro he
    rw [← he] at hw
    exact (not_le_of_lt hw) (ht q (by simp))

theorem actualMorseSeries_local_order (axis : I → E) {U : Set E}
    (hU : IsOpen U) {a : V → I → E → ℝ}
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    {k : E → ℝ} (hk : ContDiffOn ℝ ∞ k U)
    (x : E) (basis : OrthonormalBasis ι ℝ V) (j : ℕ) :
    PowerSeries.coeff (FrozenWord I) j (frozenMorseSeries axis a k x basis) ∈
      frozenWordOrder I (2*j) := by
  rw [frozenMorseSeries,PowerSeries.coeff_mk,two_mul]
  suffices h : frozenMorseTrace axis a k x basis j ∈ frozenWordOrder I (j+j) by
    simpa only [zero_add] using frozenWordOrder_mul (frozenWordOrder_scalar (ι := I) _) h
  unfold frozenMorseTrace
  apply AddSubgroup.sum_mem
  intro σ _
  apply freezeDirectionalTable_local_order
  intro q hq
  simpa only [List.length_ofFn] using
    (actualMorse_weighted_table_smoothOn axis hU ha hk _ q hq).2

/-- The actual leading density need be nonzero only on the parameter
collar. The irrelevant unit outside it is chosen as one. -/
noncomputable def actualLeadingUnit (k : P → ℝ) (p : P) : ℂˣ :=
  by classical exact if h : (k p : ℂ) ≠ 0 then Units.mk0 _ h else 1

theorem smooth_actualLeadingUnit_inv {A : Set P} {k : P → ℝ}
    (hk : ContDiffOn ℝ ∞ k A) (hne : ∀ p ∈ A, (k p : ℂ) ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => (↑(actualLeadingUnit k p)⁻¹ : ℂ)) A := by
  have h : ContDiffOn ℝ ∞ (fun p => (k p : ℂ)⁻¹) A :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hk).inv hne
  refine h.congr ?_
  intro p hp
  simp [actualLeadingUnit,hne p hp]

theorem smoothFrozen_actualInverseSeries (axis : I → E) {U : Set E}
    (hU : IsOpen U) {a : V → I → E → ℝ}
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    {k : E → ℝ} (hk : ContDiffOn ℝ ∞ k U)
    {A : Set P} {c : P → E} (hc : ContDiffOn ℝ ∞ c A) (hmap : MapsTo c A U)
    (hne : ∀ p ∈ A, (k (c p) : ℂ) ≠ 0)
    (basis : OrthonormalBasis ι ℝ V) (j : ℕ) :
    SmoothFrozenFamily A (fun p =>
      PowerSeries.coeff (FrozenWord I) j
        (ShellInverse.inverse (frozenMorseSeries axis a k (c p) basis)
          (frozenWordScalarUnit I (actualLeadingUnit (k ∘ c) p)))) :=
  smoothFrozen_inverse _ _ (smooth_actualLeadingUnit_inv (hk.comp hc hmap) hne)
    (smoothFrozen_actualSeries axis hU ha hk hc hmap basis) j

theorem actualInverseSeries_local_order (axis : I → E) {U : Set E}
    (hU : IsOpen U) {a : V → I → E → ℝ}
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    {k : E → ℝ} (hk : ContDiffOn ℝ ∞ k U)
    (x : E) (basis : OrthonormalBasis ι ℝ V) (u : ℂˣ) (j : ℕ) :
    PowerSeries.coeff (FrozenWord I) j
      (ShellInverse.inverse (frozenMorseSeries axis a k x basis)
        (frozenWordScalarUnit I u)) ∈ frozenWordOrder I (2*j) :=
  frozenWord_inverse_order _ _ (actualMorseSeries_local_order axis hU ha hk x basis) j

end Trace

section Fourier
variable {P V : Type} {I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [ProperSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- For any smooth finite word family, compact localization yields
a common spatial support and a uniform Fourier bound for its finitely
many nonzero word coefficients. This applies to each actual inverse
frequency order, by the preceding theorem. -/
theorem smoothFrozen_localizedCoefficient_family
    {U : Set (P × V)} (hU : IsOpen U)
    {F : P × V → FrozenWord I} (hF : SmoothFrozenFamily U F)
    {χ : P → ℝ} {β : V → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hβ : ContDiff ℝ ∞ β)
    (hχc : HasCompactSupport χ) (hβc : HasCompactSupport β)
    (hsub : tsupport χ ×ˢ tsupport β ⊆ U)
    {A : Set P} (hA : IsCompact A) (n : ℕ) (m : Fin n → P) :
    ∃ S : Finset (FreeMonoid I), (∀ z, (F z).support ⊆ S) ∧
    ∃ g : FreeMonoid I → P → V → ℂ,
      (∀ w, ContDiff ℝ ∞ (Function.uncurry (g w))) ∧
      (∀ w, ∀ z ∈ U, g w z.1 z.2 = (χ z.1 * β z.2) • F z w) ∧
      (∀ w p x, x ∉ tsupport β → g w p x = 0) ∧
      (∀ w ∉ S, ∀ p x, g w p x = 0) ∧
      ∃ B ≥ (0 : ℝ), ∀ w p, p ∈ A → ∀ ξ : V,
        ‖iteratedFDeriv ℝ n (fun q => separatedCoefficient (g w q) ξ) p m‖ ≤ B := by
  classical
  obtain ⟨S,hS⟩ := smoothFrozen_commonSupport hF
  have h (w : FreeMonoid I) :=
    actualMorse_localizedCoefficient_separation hU (smoothFrozen_coeff hF w)
      hχ hβ hχc hβc hsub hA n m
  choose G hG heq hs b hb hB using h
  let g (w : FreeMonoid I) : P → V → ℂ := if w ∈ S then G w else 0
  refine ⟨S,hS,g,?_,?_,?_,?_, ∑ w ∈ S, b w, Finset.sum_nonneg (fun w _ => hb w), ?_⟩
  · intro w
    by_cases hw : w ∈ S
    · simpa [g,hw] using hG w
    · simpa [g,hw,Function.uncurry] using
        (contDiff_const (c := (0 : ℂ)) : ContDiff ℝ ∞ (fun _ : P × V => 0 : P × V → ℂ))
  · intro w z hz
    by_cases hw : w ∈ S
    · simpa [g,hw] using heq w z hz
    · have hz0 : F z w = 0 := Finsupp.not_mem_support_iff.mp (fun h => hw (hS z h))
      simp [g,hw,hz0]
  · intro w p x hx
    by_cases hw : w ∈ S
    · simpa [g,hw] using hs w p x hx
    · simp [g,hw]
  · intro w hw p x
    simp [g,hw]
  · intro w p hp ξ
    by_cases hw : w ∈ S
    · simpa only [g,if_pos hw] using
        (hB w p hp ξ).trans (Finset.single_le_sum (fun u _ => hb u) hw)
    · have he : (fun q => separatedCoefficient (g w q) ξ) = fun _ => 0 := by
        funext q
        simp [g,hw,separatedCoefficient,Real.fourierIntegral,VectorFourier.fourierIntegral]
      rw [he]
      cases n with
      | zero => simpa [iteratedFDeriv_zero_apply] using Finset.sum_nonneg (fun u (_ : u ∈ S) => hb u)
      | succ n =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
        simpa using Finset.sum_nonneg (fun u (_ : u ∈ S) => hb u)

end Fourier
end Falconer
