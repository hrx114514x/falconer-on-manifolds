import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Falconer.ActualUnweightedLeading
import Falconer.FrozenMorsePullback

/-! Extend the completed inverse coefficient table, not its factors. A
single smooth compact plateau is multiplied into every coefficient and
then extended by zero. This leaves all operator germs on the plateau
unchanged; no commutation of cutoff with differentiation is needed. -/
open Set Filter
open scoped ContDiff Topology BigOperators PowerSeries
namespace Falconer

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smoothFrozen_compact_extension
    {U D : Set E} (hU : IsOpen U) (hD : D ⊆ U)
    {F : E → FrozenWord I} (hF : SmoothFrozenFamily U F)
    {n : ℕ} (hn : ∀ x ∈ U, F x ∈ frozenWordOrder I n)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ U) (hplateau : ∀ x ∈ D, χ x = 1) :
    ∃ S : Finset (FreeMonoid I), (∀ w ∈ S, w.length ≤ n) ∧
      ∃ g : FreeMonoid I → E → ℂ,
        (∀ w, ContDiff ℝ ∞ (g w)) ∧
        (∀ w, tsupport (g w) ⊆ tsupport χ) ∧
        (∀ w ∉ S, g w = 0) ∧
        (∀ x ∈ U, ∀ w, g w x = χ x • F x w) ∧
        (∀ x ∈ D, ∀ w, g w x = F x w) := by
  classical
  obtain ⟨T,hT⟩ := smoothFrozen_commonSupport hF
  let S := T.filter (fun w => w.length ≤ n)
  have hS : ∀ x ∈ U, ∀ w ∉ S, F x w = 0 := by
    intro x hx w hw
    by_cases ht : w ∈ T
    · apply hn x hx w
      exact Nat.lt_of_not_ge fun h => hw (Finset.mem_filter.mpr ⟨ht,h⟩)
    · exact Finsupp.not_mem_support_iff.mp (fun hs => ht (hT x hs))
  let g (w : FreeMonoid I) : E → ℂ :=
    if w ∈ S then U.indicator (fun x => χ x • F x w) else 0
  have heq : ∀ x ∈ U, ∀ w, g w x = χ x • F x w := by
    intro x hx w
    by_cases hw : w ∈ S
    · simp [g,hw,Set.indicator_of_mem hx]
    · simp [g,hw,hS x hx w hw]
  have hg0 : ∀ w x, x ∉ tsupport χ → g w x = 0 := by
    intro w x hx
    by_cases hu : x ∈ U
    · rw [heq x hu]
      have hzero : χ x = 0 := by
        by_contra h
        exact hx (subset_closure h)
      simp [hzero]
    · by_cases hw : w ∈ S <;> simp [g,hw,Set.indicator_of_not_mem hu]
  refine ⟨S,fun w hw => (Finset.mem_filter.mp hw).2,g,?_,?_,?_,heq,?_⟩
  · intro w
    by_cases hw : w ∈ S
    · rw [show g w = U.indicator (fun x => χ x • F x w) by simp [g,hw]]
      have hf : ContDiffOn ℝ ∞ (fun x => χ x • F x w) U :=
        hχ.contDiffOn.smul (smoothFrozen_coeff hF w)
      have hzero : ∀ x ∈ U \ tsupport χ, χ x • F x w = 0 := by
        intro x hx
        have hχ0 : χ x = 0 := by
          by_contra h
          exact hx.2 (subset_closure h)
        simp [hχ0]
      obtain ⟨G,hGs,_,hGe,hG0⟩ :=
        smooth_zero_extension_inside_compact hU hc hsub _ hf hzero
      have hG : U.indicator (fun x => χ x • F x w) = G := by
        funext x
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx, hGe x hx]
        · rw [Set.indicator_of_not_mem hx, hG0 x hx]
      rw [hG]
      exact hGs
    · simpa [g,hw] using (contDiff_const (c := (0 : ℂ)) : ContDiff ℝ ∞ (fun _ : E => (0 : ℂ)))
  · intro w
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra hxnot
    exact hx (hg0 w x hxnot)
  · intro w hw
    simp [g,hw]
  · intro x hx w
    rw [heq x (hD hx),hplateau x hx,one_smul]

/-- Apply a table with coefficients that may vary jointly with the input
coordinate, without freezing them at every subsequent derivative. -/
noncomputable def ambientWordApply (axis : I → E) (S : Finset (FreeMonoid I))
    (g : FreeMonoid I → E → ℂ) (f : E → ℂ) (x : E) : ℂ :=
  ∑ w ∈ S, g w x * directionalWord (fun i _ => axis i) w.toList f x

theorem ambientWordApply_smooth (axis : I → E) (S : Finset (FreeMonoid I))
    {g : FreeMonoid I → E → ℂ} (hg : ∀ w ∈ S, ContDiff ℝ ∞ (g w))
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (ambientWordApply axis S g f) := by
  unfold ambientWordApply
  apply ContDiff.sum
  intro w hw
  exact (hg w hw).mul (contDiff_directionalWord _ (fun _ => contDiff_const) _ _ hf)

theorem ambientWordApply_support (axis : I → E) (S : Finset (FreeMonoid I))
    {g : FreeMonoid I → E → ℂ} {K : Set E} (hK : IsClosed K)
    (hg : ∀ w ∈ S, tsupport (g w) ⊆ K) (f : E → ℂ) :
    tsupport (ambientWordApply axis S g f) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  apply hx
  unfold ambientWordApply
  apply Finset.sum_eq_zero
  intro w hw
  have hz : g w x = 0 := by
    by_contra h
    exact hn (hg w hw (subset_closure h))
  rw [hz,zero_mul]

theorem ambientWordApply_eqOn (axis : I → E) (S : Finset (FreeMonoid I))
    {D : Set E} {g h : FreeMonoid I → E → ℂ} {f k : E → ℂ}
    (hD : IsOpen D) (hgh : ∀ w ∈ S, EqOn (g w) (h w) D)
    (hfk : EqOn f k D) :
    EqOn (ambientWordApply axis S g f) (ambientWordApply axis S h k) D := by
  have hword (w : List I) : EqOn (directionalWord (fun i _ => axis i) w f)
      (directionalWord (fun i _ => axis i) w k) D := by
    induction w with
    | nil => exact hfk
    | cons i w ih =>
      intro x hx
      have he : directionalWord (fun i _ => axis i) w f =ᶠ[𝓝 x]
          directionalWord (fun i _ => axis i) w k :=
        Filter.mem_of_superset (hD.mem_nhds hx) (fun y hy => ih hy)
      simp only [directionalWord,he.fderiv_eq]
  intro x hx
  apply Finset.sum_congr rfl
  intro w hw
  rw [hgh w hw hx,hword w.toList hx]

theorem ambientWordApply_composed_eqOn (axis : I → E) (S : Finset (FreeMonoid I))
    {D : Set E} {g h : FreeMonoid I → E → ℂ}
    (hD : IsOpen D) (hgh : ∀ w ∈ S, EqOn (g w) (h w) D)
    (u : List I) (f : E → ℂ) :
    EqOn (directionalWord (fun i _ => axis i) u (ambientWordApply axis S g f))
      (directionalWord (fun i _ => axis i) u (ambientWordApply axis S h f)) D := by
  induction u with
  | nil => exact ambientWordApply_eqOn axis S hD hgh (fun _ _ => rfl)
  | cons i u ih =>
    intro x hx
    have he : directionalWord (fun i _ => axis i) u (ambientWordApply axis S g f) =ᶠ[𝓝 x]
        directionalWord (fun i _ => axis i) u (ambientWordApply axis S h f) :=
      Filter.mem_of_superset (hD.mem_nhds hx) (fun y hy => ih hy)
    simp only [directionalWord,he.fderiv_eq]


/-- Constant direction words consume precisely their length in the
ambient symbol derivative budget. -/
theorem directionalWord_const_jet_le (axis : I → E) {f : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (w : List I) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (directionalWord (fun k _ => axis k) w f) x‖ ≤
      (w.map (fun k => ‖axis k‖)).prod *
      ‖iteratedFDeriv ℝ (i+w.length) f x‖ := by
  induction w generalizing i with
  | nil => simp [directionalWord]
  | cons k w ih =>
    have hs := contDiff_directionalWord (fun k _ => axis k) (fun _ => contDiff_const) w f hf
    change ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ
      (directionalWord (fun k _ => axis k) w f) y (axis k)) x‖ ≤ _
    refine (norm_iteratedFDeriv_clm_apply_const
      (contDiff_infty_iff_fderiv.mp hs).2.contDiffAt
      (WithTop.coe_le_coe.mpr le_top)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    refine (mul_le_mul_of_nonneg_left (ih (i+1)) (norm_nonneg _)).trans_eq ?_
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    have e : i+1+w.length = i+(w.length+1) := by omega
    rw [e,mul_assoc]


/-- Fixed finite smooth coefficient words of order at most n map an
ambient symbol with jet budget A W^r to one with jet budget C A W^(n+i).
The constant depends on the fixed table, compact set, and directions,
not on the frequency scale W or on the symbol f. -/
theorem ambientWordApply_uniform_jet_bound (axis : I → E)
    (S : Finset (FreeMonoid I)) (g : FreeMonoid I → E → ℂ)
    (hg : ∀ w, ContDiff ℝ ∞ (g w))
    {K : Set E} (hK : IsCompact K) (n i : ℕ)
    (hord : ∀ w ∈ S, w.length ≤ n) :
    ∃ C ≥ (0 : ℝ), ∀ (f : E → ℂ), ContDiff ℝ ∞ f →
      ∀ A W : ℝ, 0 ≤ A → 1 ≤ W →
      ∀ x ∈ K, (∀ k ≤ n+i, ‖iteratedFDeriv ℝ k f x‖ ≤ A * W^k) →
        ‖iteratedFDeriv ℝ i (ambientWordApply axis S g f) x‖ ≤ C*A*W^(n+i) := by
  classical
  have hb (w : FreeMonoid I) (l : ℕ) :
      ∃ B ≥ (0:ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ l (g w) x‖ ≤ B := by
    by_cases hne : K.Nonempty
    · obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn hne
        ((hg w).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
      exact ⟨_,norm_nonneg _,fun x hx => hm hx⟩
    · exact ⟨0,le_rfl,fun x hx => (hne ⟨x,hx⟩).elim⟩
  choose B hB hb using hb
  let a (w : FreeMonoid I) : ℝ := (w.toList.map (fun k => ‖axis k‖)).prod
  have ha (w : FreeMonoid I) : 0 ≤ a w := by
    unfold a
    generalize w.toList = t
    induction t with
    | nil => simp
    | cons z t ih =>
      simp only [List.map_cons,List.prod_cons]
      exact mul_nonneg (norm_nonneg _) ih
  let C := ∑ w ∈ S, ∑ l ∈ Finset.range (i+1), (i.choose l : ℝ) * B w l * a w
  refine ⟨C,Finset.sum_nonneg (fun w _ => Finset.sum_nonneg (fun l _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB w l)) (ha w))),?_⟩
  intro f hf A W hA hW x hx hfB
  have hs (w : FreeMonoid I) := contDiff_directionalWord (fun k _ => axis k)
    (fun _ => contDiff_const) w.toList f hf
  unfold ambientWordApply
  rw [iteratedFDeriv_sum (fun w (_ : w ∈ S) => ((hg w).mul (hs w)).of_le
    (WithTop.coe_le_coe.mpr le_top))]
  simp only [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  unfold C
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  refine (norm_iteratedFDeriv_mul_le (hg w) (hs w) x
    (WithTop.coe_le_coe.mpr le_top)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l hl
  have hl' : l ≤ i := by have := Finset.mem_range.mp hl; omega
  have hdeg : i-l+w.length ≤ n+i := by have := hord w hw; omega
  have hdir : ‖iteratedFDeriv ℝ (i-l) (directionalWord (fun k _ => axis k) w.toList f) x‖ ≤
      a w * (A * W^(n+i)) := by
    refine (directionalWord_const_jet_le axis hf w.toList (i-l) x).trans ?_
    apply mul_le_mul_of_nonneg_left _ (ha w)
    change ‖iteratedFDeriv ℝ (i-l+w.length) f x‖ ≤ _
    exact (hfB _ hdeg).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hdeg) hA)
  calc
    _ ≤ (i.choose l : ℝ) * B w l * (a w * (A * W^(n+i))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hb w l x hx) (Nat.cast_nonneg _)
      · exact hdir
      · exact norm_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _) (hB w l)
    _ = _ := by ring


/-- The frozen coefficients may depend on compact external parameters
but are constant in the differentiated angular variable. Only the
symbol's angular derivatives enter the estimate. -/
theorem ambientWordApply_frozen_uniform_jet_bound
    {P : Type*} [TopologicalSpace P] (axis : I → E)
    (S : Finset (FreeMonoid I)) (g : FreeMonoid I → P → ℂ)
    {K : Set P} (hK : IsCompact K)
    (hg : ∀ w, ContinuousOn (g w) K) (n i : ℕ)
    (hord : ∀ w ∈ S, w.length ≤ n) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ K, ∀ (f : E → ℂ), ContDiff ℝ ∞ f →
      ∀ A W : ℝ, 0 ≤ A → 1 ≤ W →
      ∀ x : E, (∀ k ≤ n+i, ‖iteratedFDeriv ℝ k f x‖ ≤ A * W^k) →
        ‖iteratedFDeriv ℝ i (ambientWordApply axis S (fun w _ => g w p) f) x‖ ≤
          C*A*W^(n+i) := by
  classical
  have hb (w : FreeMonoid I) : ∃ B ≥ (0:ℝ), ∀ p ∈ K, ‖g w p‖ ≤ B := by
    by_cases hne : K.Nonempty
    · obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn hne (hg w).norm
      exact ⟨_,norm_nonneg _,fun q hq => hm hq⟩
    · exact ⟨0,le_rfl,fun p hp => (hne ⟨p,hp⟩).elim⟩
  choose B hB hb using hb
  let a (w : FreeMonoid I) : ℝ := (w.toList.map (fun k => ‖axis k‖)).prod
  have ha (w : FreeMonoid I) : 0 ≤ a w := by
    unfold a
    generalize w.toList = t
    induction t with
    | nil => simp
    | cons z t ih =>
      simp only [List.map_cons,List.prod_cons]
      exact mul_nonneg (norm_nonneg _) ih
  let C := ∑ w ∈ S, B w * a w
  refine ⟨C,Finset.sum_nonneg (fun w _ => mul_nonneg (hB w) (ha w)),?_⟩
  intro p hp f hf A W hA hW x hfB
  have hs (w : FreeMonoid I) := contDiff_directionalWord (fun k _ => axis k)
    (fun _ => contDiff_const) w.toList f hf
  unfold ambientWordApply
  rw [iteratedFDeriv_sum (fun w (_ : w ∈ S) =>
    (contDiff_const.mul (hs w)).of_le (WithTop.coe_le_coe.mpr le_top))]
  simp only [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  unfold C
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  have hdeg : i+w.length ≤ n+i := by have := hord w hw; omega
  change ‖iteratedFDeriv ℝ i (fun z => g w p • directionalWord
    (fun k _ => axis k) w.toList f z) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hs w).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hdir : ‖iteratedFDeriv ℝ i (directionalWord
      (fun k _ => axis k) w.toList f) x‖ ≤ a w * (A * W^(n+i)) := by
    refine (directionalWord_const_jet_le axis hf w.toList i x).trans ?_
    apply mul_le_mul_of_nonneg_left _ (ha w)
    change ‖iteratedFDeriv ℝ (i+w.length) f x‖ ≤ _
    exact (hfB _ hdeg).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hdeg) hA)
  calc
    _ ≤ ‖g w p‖ * ‖iteratedFDeriv ℝ i (directionalWord
        (fun k _ => axis k) w.toList f) x‖ := norm_smul_le _ _
    _ ≤ B w * (a w * (A * W^(n+i))) :=
      mul_le_mul (hb w p hp) hdir (norm_nonneg _) (hB w)
    _ = _ := by ring


/-- Pointwise agreement with the algebraic frozen evaluator used in
the exact inverse-series cancellation. -/
theorem ambientWordApply_eq_frozenSchwartz (axis : I → E)
    (S : Finset (FreeMonoid I)) (F : FrozenWord I) (hS : F.support ⊆ S)
    (f : SchwartzMap E ℂ) (x : E) :
    ambientWordApply axis S (fun w _ => F w) f x =
      (frozenWordEval (frozenSchwartzAxis axis) F f) x := by
  classical
  have hF : F = ∑ w ∈ S, (Finsupp.single w (F w) : FrozenWord I) := by
    ext w
    simp only [Finsupp.finset_sum_apply]
    by_cases hw : w ∈ S
    · rw [Finset.sum_eq_single w]
      · simp
      · intro u _ hu
        exact Finsupp.single_eq_of_ne hu
      · exact fun hn => (hn hw).elim
    · have hzero : F w = 0 := Finsupp.not_mem_support_iff.mp (fun h => hw (hS h))
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      exact Finsupp.single_eq_of_ne (fun h => hw (h ▸ hu))
  conv_rhs => rw [hF]
  rw [map_sum,LinearMap.sum_apply]
  have hs (T : Finset (FreeMonoid I)) (b : FreeMonoid I → SchwartzMap E ℂ) :
      (∑ w ∈ T, b w) x = ∑ w ∈ T, b w x := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert w t hw ih => simp [Finset.sum_insert hw,SchwartzMap.add_apply,ih]
  rw [hs]
  unfold ambientWordApply
  apply Finset.sum_congr rfl
  intro w hw
  rw [frozenWordEval_single,LinearMap.smul_apply,SchwartzMap.smul_apply]
  have hword := frozenSchwartz_lift_word axis w.toList f x
  rw [FreeMonoid.ofList_toList] at hword
  rw [hword]
  have he (u : List I) :
      DirectionalWordTable.word axis u (f : E → ℂ) =
        directionalWord (fun k _ => axis k) u f := by
    induction u with
    | nil => rfl
    | cons z u ih => rw [DirectionalWordTable.word,ih]; rfl
  rw [he]
  simp only [smul_eq_mul]


/-- Specialization to the actual Morse inverse coefficient on a chart
collar, with the cutoff placed only after the noncommutative inversion. -/
theorem actualInverse_compact_extension
    {X V J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I] [Fintype J]
    (axis : I → X) {U : Set X} (hU : IsOpen U)
    {a : V → I → X → ℝ} (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    {k : X → ℝ} (hk : ContDiffOn ℝ ∞ k U)
    {D P : Set E} (hP : IsOpen P) (hD : D ⊆ P)
    {c : E → X} (hc : ContDiffOn ℝ ∞ c P) (hmap : MapsTo c P U)
    (hpos : ∀ p ∈ P, 0 < k (c p)) (basis : OrthonormalBasis J ℝ V)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ P) (hplateau : ∀ x ∈ D, χ x = 1) (j : ℕ) :
    let F := fun p => PowerSeries.coeff (FrozenWord I) j
      (ShellInverse.inverse (frozenMorseSeries axis a k (c p) basis)
        (frozenWordScalarUnit I (actualLeadingUnit (k ∘ c) p)))
    ∃ S : Finset (FreeMonoid I), (∀ w ∈ S, w.length ≤ 2*j) ∧
      ∃ g : FreeMonoid I → E → ℂ, (∀ w, ContDiff ℝ ∞ (g w)) ∧
        (∀ w, tsupport (g w) ⊆ tsupport χ) ∧ (∀ w ∉ S, g w = 0) ∧
        (∀ p ∈ P, ∀ w, g w p = χ p • F p w) ∧
        (∀ p ∈ D, ∀ w, g w p = F p w) := by
  dsimp only
  exact smoothFrozen_compact_extension hP hD
    (smoothFrozen_actualInverseSeries axis hU ha hk hc hmap
      (fun p hp => Complex.ofReal_ne_zero.mpr (hpos p hp).ne') basis j)
    (fun p _ => actualInverseSeries_local_order axis hU ha hk (c p) basis
      (actualLeadingUnit (k ∘ c) p) j) hχ hχc hsub hplateau

end Falconer
