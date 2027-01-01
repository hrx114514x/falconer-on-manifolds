import Falconer.ActualInverseChartWords
import Falconer.ActualInverseWordExtension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace BigOperators PowerSeries
namespace Falconer
open DirectionalWordTable Classical
noncomputable section

variable {P V I J : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]

/-- The joint coefficient table differentiates only in angular directions.
Corresponding fiber coefficients have the same values on the open slice. -/
theorem jointWord_step_restrict (axis : I → V) (p : P)
    {U : Set (P × V)} (hU : IsOpen U) (v : I → P × V → ℝ)
    {t : Table (P × V) I} {s : Table V I}
    (ht : ∀ q ∈ t, ContDiffOn ℝ ∞ q.1 U)
    (hr : t.Forall₂ (fun q q' => q.2 = q'.2 ∧
      ∀ x, (p,x) ∈ U → q.1 (p,x) = q'.1 x) s) :
    (step (fun i => (0,axis i)) v t).Forall₂
      (fun q q' => q.2 = q'.2 ∧ ∀ x, (p,x) ∈ U → q.1 (p,x) = q'.1 x)
      (step axis (fun i x => v i (p,x)) s) := by
  classical
  induction hr with
  | nil => exact List.Forall₂.nil
  | @cons q q' t s hq hrest ih =>
    obtain ⟨c,w⟩ := q
    obtain ⟨c',w'⟩ := q'
    obtain ⟨hw,hc⟩ := hq
    dsimp only at hw hc
    subst w'
    have hct := ht (c,w) (by simp)
    simp only [step]
    apply List.Forall₂.cons
    · refine ⟨rfl,fun x hx => ?_⟩
      have hs : IsOpen ((fun x : V => (p,x)) ⁻¹' U) :=
        hU.preimage (continuous_const.prodMk continuous_id)
      have he : (fun x : V => c (p,x)) =ᶠ[𝓝 x] c' :=
        mem_of_superset (hs.mem_nhds hx) (fun y hy => hc y hy)
      have hd := (hct.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      have hinc := hasFDerivAt_prodMk_right (𝕜 := ℝ) p x
      have hcomp := hd.hasFDerivAt.comp x hinc
      change fderiv ℝ c (p,x) (∑ i, v i (p,x) • ((0:P),axis i)) =
        fderiv ℝ c' x (∑ i, v i (p,x) • axis i)
      change HasFDerivAt (fun y => c (p,y)) ((fderiv ℝ c (p,x)).comp (ContinuousLinearMap.inr ℝ P V)) x at hcomp
      rw [← he.fderiv_eq, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
      congr 1
      apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    · apply List.rel_append
      · generalize (Finset.univ : Finset I).toList = l
        induction l with
        | nil => exact List.Forall₂.nil
        | cons i l ihl =>
          apply List.Forall₂.cons
          · exact ⟨rfl, fun x hx => by simp [hc x hx]⟩
          · exact ihl
      · exact ih (fun q hq => ht q (by simp [hq]))

theorem jointWord_build_restrict (axis : I → V) (p : P)
    {U : Set (P × V)} (hU : IsOpen U)
    (a : J → I → P × V → ℝ)
    (ha : ∀ j i, ContDiffOn ℝ ∞ (a j i) U)
    (k : P × V → ℝ) (hk : ContDiffOn ℝ ∞ k U) (w : List J) :
    (buildWeighted (fun i => (0,axis i)) a k w).Forall₂
      (fun q q' => q.2 = q'.2 ∧ ∀ x, (p,x) ∈ U → q.1 (p,x) = q'.1 x)
      (buildWeighted axis (fun j i x => a j i (p,x)) (fun x => k (p,x)) w) := by
  induction w with
  | nil => exact List.Forall₂.cons ⟨rfl,fun _ _ => rfl⟩ List.Forall₂.nil
  | cons j w ih =>
    apply jointWord_step_restrict axis p hU
    · intro q hq
      exact (actualMorse_weighted_table_smoothOn (fun i => (0,axis i)) hU ha hk w q hq).1
    · exact ih

theorem jointWord_freeze_restrict (p : P) {U : Set (P × V)}
    {t : Table (P × V) I} {s : Table V I}
    (hr : t.Forall₂ (fun q q' => q.2 = q'.2 ∧
      ∀ x, (p,x) ∈ U → q.1 (p,x) = q'.1 x) s)
    {x : V} (hx : (p,x) ∈ U) :
    freezeDirectionalTable t (p,x) = freezeDirectionalTable s x := by
  induction hr with
  | nil => rfl
  | @cons q q' t s hq hr ih =>
    obtain ⟨c,w⟩ := q
    obtain ⟨c',w'⟩ := q'
    obtain ⟨hw,hc⟩ := hq
    dsimp only at hw hc
    subst w'
    change (MonoidAlgebra.single (FreeMonoid.ofList w) ((c (p,x) : ℝ) : ℂ) : FrozenWord I) + freezeDirectionalTable t (p,x) =
      (MonoidAlgebra.single (FreeMonoid.ofList w) ((c' x : ℝ) : ℂ) : FrozenWord I) + freezeDirectionalTable s x
    rw [hc x hx,ih]

end

section Distance
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Joint expression using the product axes, with no parameter derivatives. -/
noncomputable def jointDistanceSeries
    (a : V → Fin (Module.finrank ℝ V) → P × V → ℝ)
    (k : P × V → ℝ) (z : P × V) (h : ℝ) :
    (FrozenWord (Fin (Module.finrank ℝ V)))⟦X⟧ :=
  let basis := stdOrthonormalBasis ℝ V
  PowerSeries.mk fun j =>
    algebraMap ℂ (FrozenWord (Fin (Module.finrank ℝ V)))
      (actualDistanceFrozenScalar (Module.finrank ℝ V) j h) *
    frozenMorseTrace (fun i => ((0:P),basis i)) a k z basis j

theorem jointDistanceSeries_restrict
    {U : Set (P × V)} (hU : IsOpen U)
    (a : V → Fin (Module.finrank ℝ V) → P × V → ℝ)
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    (k : P × V → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    (p : P) (x : V) (hx : (p,x) ∈ U) (h : ℝ) :
    jointDistanceSeries a k (p,x) h =
    actualDistanceFrozenSeries (stdOrthonormalBasis ℝ V)
      (fun v i u => a v i (p,u)) (fun u => k (p,u)) x h := by
  apply PowerSeries.ext
  intro j
  simp only [jointDistanceSeries,actualDistanceFrozenSeries,PowerSeries.coeff_mk]
  congr 1
  unfold frozenMorseTrace
  apply Finset.sum_congr rfl
  intro σ _
  exact jointWord_freeze_restrict p
    (jointWord_build_restrict (stdOrthonormalBasis ℝ V) p hU a ha k hk _) hx

theorem smooth_actualDistanceFrozenScalar (n j : ℕ)
    {A : Set P} {h : P → ℝ} (hh : ContDiffOn ℝ ∞ h A)
    (hpos : ∀ p ∈ A, 0 < h p) :
    ContDiffOn ℝ ∞ (fun p => actualDistanceFrozenScalar n j (h p)) A := by
  unfold actualDistanceFrozenScalar
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hh.rpow_const_of_ne (fun p hp => (hpos p hp).ne'))).mul contDiffOn_const

/-- Parameter differentiability of the actual distance-normalized joint
series, including the nonconstant powers of the physical critical value. -/
theorem smooth_jointDistanceSeries
    {U : Set (P × V)} (hU : IsOpen U)
    (a : V → Fin (Module.finrank ℝ V) → P × V → ℝ)
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    (k : P × V → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    {A : Set P} {c : P → P × V} (hc : ContDiffOn ℝ ∞ c A)
    (hmap : MapsTo c A U) {h : P → ℝ} (hh : ContDiffOn ℝ ∞ h A)
    (hpos : ∀ p ∈ A, 0 < h p) (j : ℕ) :
    SmoothFrozenFamily A (fun p => PowerSeries.coeff _ j (jointDistanceSeries a k (c p) (h p))) := by
  simp only [jointDistanceSeries,PowerSeries.coeff_mk]
  exact smoothFrozen_single_mul 1 (smooth_actualDistanceFrozenScalar _ _ hh hpos)
    (smoothFrozen_actualTrace (fun i => ((0:P),stdOrthonormalBasis ℝ V i)) hU ha hk hc hmap
      (stdOrthonormalBasis ℝ V) j)

noncomputable def actualDistanceLeadingUnit (z : ℂ) : ℂˣ :=
  if hz : z ≠ 0 then Units.mk0 z hz else 1

theorem smooth_actualDistanceLeadingUnit_inv {A : Set P} {f : P → ℂ}
    (hf : ContDiffOn ℝ ∞ f A) (hne : ∀ p ∈ A, f p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => (↑(actualDistanceLeadingUnit (f p))⁻¹ : ℂ)) A := by
  apply (hf.inv hne).congr
  intro p hp
  simp [actualDistanceLeadingUnit,hne p hp]

theorem jointDistanceSeries_constant
    (a : V → Fin (Module.finrank ℝ V) → P × V → ℝ)
    (k : P × V → ℝ) (z : P × V) {h : ℝ} (hh : 0 < h)
    (hk : 0 < k z) :
    PowerSeries.constantCoeff _ (jointDistanceSeries a k z h) =
      (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) (actualDistanceLeadingUnit
        (actualDistanceFrozenScalar (Module.finrank ℝ V) 0 h * (k z : ℂ)))) : FrozenWord _) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [jointDistanceSeries,PowerSeries.coeff_mk,frozenMorseTrace_zero,← map_mul]
  have hn := mul_ne_zero (actualDistanceFrozenScalar_zero_ne (Module.finrank ℝ V) hh)
    (Complex.ofReal_ne_zero.mpr hk.ne')
  simp [actualDistanceLeadingUnit,hn,frozenWordScalarUnit]

theorem jointDistanceInverse_compact_extension
    {U : Set (P × V)} (hU : IsOpen U)
    (a : V → Fin (Module.finrank ℝ V) → P × V → ℝ)
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    (k : P × V → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    {A D : Set P} (hA : IsOpen A) (hDA : D ⊆ A)
    {c : P → P × V} (hc : ContDiffOn ℝ ∞ c A)
    (hmap : MapsTo c A U) {h : P → ℝ} (hh : ContDiffOn ℝ ∞ h A)
    (hpos : ∀ p ∈ A, 0 < h p) (hkpos : ∀ p ∈ A, 0 < k (c p))
    {χ : P → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ A) (hplateau : ∀ x ∈ D, χ x = 1) (j : ℕ) :
    let n := Module.finrank ℝ V
    let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k (c p) : ℂ))
    let F := fun p => PowerSeries.coeff (FrozenWord (Fin n)) j
      (ShellInverse.inverse (jointDistanceSeries a k (c p) (h p))
        (frozenWordScalarUnit _ (u p)))
    ∃ S : Finset (FreeMonoid (Fin n)), (∀ w ∈ S, w.length ≤ 2*j) ∧
      ∃ g : FreeMonoid (Fin n) → P → ℂ, (∀ w, ContDiff ℝ ∞ (g w)) ∧
        (∀ w, tsupport (g w) ⊆ tsupport χ) ∧ (∀ w ∉ S, g w = 0) ∧
        (∀ p ∈ A, ∀ w, g w p = χ p • F p w) ∧
        (∀ p ∈ D, ∀ w, g w p = F p w) := by
  dsimp only
  apply smoothFrozen_compact_extension hA hDA _ _ hχ hχc hsub hplateau
  · apply smoothFrozen_inverse
    · apply smooth_actualDistanceLeadingUnit_inv
      · exact (smooth_actualDistanceFrozenScalar _ _ hh hpos).mul
          (Complex.ofRealCLM.contDiff.comp_contDiffOn (hk.comp hc hmap))
      · intro p hp
        exact mul_ne_zero (actualDistanceFrozenScalar_zero_ne _ (hpos p hp))
          (Complex.ofReal_ne_zero.mpr (hkpos p hp).ne')
    · exact smooth_jointDistanceSeries hU a ha k hk hc hmap hh hpos
  · intro p hp
    apply frozenWord_inverse_order
    intro l
    simp only [jointDistanceSeries,PowerSeries.coeff_mk]
    suffices htrace : frozenMorseTrace (fun i => ((0:P),stdOrthonormalBasis ℝ V i)) a k (c p) (stdOrthonormalBasis ℝ V) l ∈ frozenWordOrder _ (2*l) by
      simpa only [zero_add] using frozenWordOrder_mul (frozenWordOrder_scalar (ι := Fin (Module.finrank ℝ V)) _) htrace
    unfold frozenMorseTrace
    apply AddSubgroup.sum_mem
    intro σ _
    apply freezeDirectionalTable_local_order
    intro q hq
    simpa only [List.length_ofFn,two_mul] using
      (actualMorse_weighted_table_smoothOn
        (fun i => ((0:P),stdOrthonormalBasis ℝ V i)) hU ha hk _ q hq).2


/-- On the genuine inverse-chart source, the joint table and the actual
fiber table are literally the same frozen polynomial. -/
theorem actualJointDistanceSeries_identify [MeasurableSpace V] [BorelSpace V]
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (x : P) {r : ℝ} (hr : 0 < r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W) (p : P) (hp : p ∈ ball x r) (h : ℝ) :
    let U := m.symm '' (ball x r ×ˢ ball (0:V) (3*r))
    let basis := stdOrthonormalBasis ℝ V
    let a := fun v i (z : P × V) =>
      ⟪basis i,fderiv ℝ (fun y => (m.symm (z.1,y)).2) (m z).2 v⟫_ℝ
    let k := fun z : P × V => actualMorseChartDensity d
      (fun z : P × V => b z.1 + (m.symm z).2) (z.1,(m z).2)
    let q := (m.symm (p,0)).2
    (∀ v i, ContDiffOn ℝ ∞ (a v i) U) ∧ ContDiffOn ℝ ∞ k U ∧
    (p,q) ∈ U ∧
    jointDistanceSeries a k (p,q) h =
      actualDistanceFrozenSeries basis
        (fun v i u => ⟪basis i,fderiv ℝ (fun y => (m.symm (p,y)).2) (m (p,u)).2 v⟫_ℝ)
        (fun u => actualMorseChartDensity d
          (fun z : P × V => b z.1 + (m.symm z).2) (p,(m (p,u)).2)) q h := by
  dsimp only
  let T := ball x r ×ˢ ball (0:V) (3*r)
  let U := m.symm '' T
  have hTo : IsOpen T := isOpen_ball.prod isOpen_ball
  have hU : IsOpen U := m.isOpen_image_symm_of_subset_target hTo hD
  have hmap : MapsTo (fun z : P × V => (z.1,(m z).2)) U T := by
    rintro z ⟨y,hy,rfl⟩
    change ((m.symm y).1,(m (m.symm y)).2) ∈ T
    rw [hpres y hy,m.right_inv (hD hy)]
    exact hy
  have hF : ContDiffOn ℝ ∞ (fun z : P × V => (m z).2) U :=
    (hforward.mono hmW).snd
  have hQ : ContDiffOn ℝ ∞ (fun z : P × V => (m.symm z).2) T := hm.snd
  have ha (v : V) (i : Fin (Module.finrank ℝ V)) :
      ContDiffOn ℝ ∞ (fun z : P × V =>
        ⟪stdOrthonormalBasis ℝ V i,
          fderiv ℝ (fun y => (m.symm (z.1,y)).2) (m z).2 v⟫_ℝ) U :=
    contDiffOn_const.inner ℝ (((contDiffOn_actualMorse_fiberDeriv hTo hQ).comp
      (contDiffOn_fst.prodMk hF) hmap).clm_apply contDiffOn_const)
  have hk := (actualMorse_translatedInverse_density_smooth d m b hTo hW hD hm hmW
    hforward hpres hb (fun z hz => hz.1)).comp (contDiffOn_fst.prodMk hF) hmap
  have hz : (p,(m.symm (p,0)).2) ∈ U := by
    have hp0 : (p,(0:V)) ∈ T := ⟨hp,mem_ball_self (by positivity)⟩
    exact ⟨(p,0),hp0,Prod.ext (hpres (p,0) hp0) rfl⟩
  exact ⟨ha,hk,hz,jointDistanceSeries_restrict hU _ ha _ hk _ _ hz h⟩


/-- The actual inverse chart itself supplies every coefficient of a
single compactly supported parameter family. No fiberwise choices of
the inverse words are needed. -/
theorem actualJointDistanceInverse_compact_extension [MeasurableSpace V] [BorelSpace V]
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (x : P) {r : ℝ} (hr : 0 < r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    {h : P → ℝ} (hh : ContDiffOn ℝ ∞ h (ball x r))
    (hpos : ∀ p ∈ ball x r, 0 < h p)
    {D : Set P} (hDA : D ⊆ ball x r)
    {χ : P → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ ball x r) (hplateau : ∀ x ∈ D, χ x = 1) (j : ℕ) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun p v => (m.symm (p,v)).2
    let F := fun p u => (m (p,u)).2
    let k := fun p v => actualMorseChartDensity d
      (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let a := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
    let L := fun p => actualDistanceFrozenSeries basis (a p) (k p ∘ F p) (Q p 0) (h p)
    let u := fun p => actualDistanceLeadingUnit (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
    let B := fun p => PowerSeries.coeff (FrozenWord (Fin n)) j
      (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
    ∃ S : Finset (FreeMonoid (Fin n)), (∀ w ∈ S, w.length ≤ 2*j) ∧
      ∃ g : FreeMonoid (Fin n) → P → ℂ, (∀ w, ContDiff ℝ ∞ (g w)) ∧
        (∀ w, tsupport (g w) ⊆ tsupport χ) ∧ (∀ w ∉ S, g w = 0) ∧
        (∀ p ∈ ball x r, ∀ w, g w p = χ p • B p w) ∧
        (∀ p ∈ D, ∀ w, g w p = B p w) := by
  dsimp only
  let U := m.symm '' (ball x r ×ˢ ball (0:V) (3*r))
  let basis := stdOrthonormalBasis ℝ V
  let a := fun v i (z : P × V) =>
    ⟪basis i,fderiv ℝ (fun y => (m.symm (z.1,y)).2) (m z).2 v⟫_ℝ
  let k := fun z : P × V => actualMorseChartDensity d
    (fun z : P × V => b z.1 + (m.symm z).2) (z.1,(m z).2)
  let c := fun p : P => (p,(m.symm (p,0)).2)
  have hU : IsOpen U := m.isOpen_image_symm_of_subset_target (isOpen_ball.prod isOpen_ball) hD
  have ha := (actualJointDistanceSeries_identify d m b x hr hb hD hm hpres hW hmW hforward
    x (mem_ball_self hr) 1).1
  have hk := (actualJointDistanceSeries_identify d m b x hr hb hD hm hpres hW hmW hforward
    x (mem_ball_self hr) 1).2.1
  have hc : ContDiffOn ℝ ∞ c (ball x r) := contDiffOn_id.prodMk
    ((hm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp => ⟨hp,mem_ball_self (by positivity)⟩)).snd)
  have hmap : MapsTo c (ball x r) U := fun p hp =>
    (actualJointDistanceSeries_identify d m b x hr hb hD hm hpres hW hmW hforward p hp (h p)).2.2.1
  have hcv (p : P) (hp : p ∈ ball x r) :
      c p = m.symm (p,0) := Prod.ext (hpres (p,0) ⟨hp,mem_ball_self (by positivity)⟩).symm rfl
  have hkc (p : P) (hp : p ∈ ball x r) :
      k (c p) = actualMorseChartDensity d (fun z : P × V => b z.1 + (m.symm z).2) (p,0) := by
    have he : m (c p) = (p,0) := by
      rw [hcv p hp,m.right_inv (hD ⟨hp,mem_ball_self (by positivity)⟩)]
    change actualMorseChartDensity d _ (p,(m (c p)).2) = _
    rw [he]
  have hkpos (p : P) (hp : p ∈ ball x r) : 0 < k (c p) := by
    rw [hkc p hp]
    exact (actual_gnomonic_density_leading d m b x hr hb hD hm hpres hW hmW hforward).2.1 p hp
  obtain ⟨S,hS,g,hg,hgsub,hgzero,hgA,hgD⟩ :=
    jointDistanceInverse_compact_extension hU a ha k hk isOpen_ball hDA hc hmap hh hpos hkpos
      hχ hχc hsub hplateau j
  refine ⟨S,hS,g,hg,hgsub,hgzero,?_,?_⟩
  · intro p hp w
    rw [hgA p hp w]
    dsimp only
    have he := (actualJointDistanceSeries_identify d m b x hr hb hD hm hpres hW hmW hforward p hp (h p)).2.2.2
    change jointDistanceSeries a k (c p) (h p) = _ at he
    rw [he,hkc p hp]
    rfl
  · intro p hp w
    rw [hgD p hp w]
    dsimp only
    have he := (actualJointDistanceSeries_identify d m b x hr hb hD hm hpres hW hmW hforward p (hDA hp) (h p)).2.2.2
    change jointDistanceSeries a k (c p) (h p) = _ at he
    rw [he,hkc p (hDA hp)]
    rfl

end Distance
end Falconer
