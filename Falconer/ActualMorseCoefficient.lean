import Falconer.MorseLeadingWeight
import Falconer.FrozenMorsePullback
import Falconer.ActualShellBridge
import Falconer.SmoothMorseExtension

/-! Joint parameter dependence of the exact inverse-chart weighted
Gaussian words. Derivatives are taken in the fixed Gaussian axes, not
along the parameter directions. -/
open Set Filter
open scoped ContDiff Topology BigOperators
namespace Falconer

section Fiber
variable {P V F I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiffOn_actualMorse_fiberDeriv {g : P × V → F} {D : Set (P × V)}
    (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun z : P × V => fderiv ℝ (fun v => g (z.1,v)) z.2) D := by
  let J := ContinuousLinearMap.inr ℝ P V
  let L := (ContinuousLinearMap.compL ℝ V (P × V) F).flip J
  apply (L.contDiff.comp_contDiffOn (hg.fderiv_of_isOpen hD (by simp))).congr
  rintro ⟨p,v⟩ hv
  have h := ((hg.contDiffAt (hD.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p v)
  exact h.fderiv

/-- Every fixed Gaussian word of the inverse-chart transported amplitude
is jointly smooth on the full open collar. -/
theorem contDiffOn_actualMorse_fiberWord (axis : I → V) (w : List I)
    {g : P × V → F} {D : Set (P × V)} (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (fun z : P × V =>
      directionalWord (fun i _ => axis i) w (fun v => g (z.1,v)) z.2) D := by
  induction w with
  | nil => exact hg
  | cons i w ih =>
    exact (contDiffOn_actualMorse_fiberDeriv hD ih).clm_apply contDiffOn_const

end Fiber

variable {P V I : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

noncomputable def actualMorseChartDensity (d : ℕ) (g : P × V → V) (z : P × V) : ℝ :=
  gnomonicMorseDensity d (fun x => g (z.1,x))
    (fderiv ℝ (fun x => g (z.1,x))) z.2

theorem contDiffOn_actualMorseChartDensity (d : ℕ) {g : P × V → V}
    {D : Set (P × V)} (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D)
    (hn : ∀ z ∈ D, (fderiv ℝ (fun x => g (z.1,x)) z.2).det ≠ 0) :
    ContDiffOn ℝ ∞ (actualMorseChartDensity d g) D :=
  contDiffOn_morse_chart_density d hg (contDiffOn_actualMorse_fiberDeriv hD hg) hn

/-- The true Jacobian and gnomonic density enter the same differentiated
coefficient. Parameter and angular symbol may vary jointly. -/
theorem contDiffOn_actualMorse_weightedWord (d : ℕ) (axis : I → V) (w : List I)
    {g : P × V → V} {b : P × V → ℂ}
    {D D' : Set (P × V)} (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D)
    (hb : ContDiffOn ℝ ∞ b D')
    (hmap : MapsTo (fun z => (z.1,g z)) D D')
    (hn : ∀ z ∈ D, (fderiv ℝ (fun x => g (z.1,x)) z.2).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun z : P × V => directionalWord (fun i _ => axis i) w
      (fun v => actualMorseChartDensity d g (z.1,v) • b (z.1,g (z.1,v))) z.2) D := by
  apply contDiffOn_actualMorse_fiberWord axis w hD (g := fun z => actualMorseChartDensity d g z • b (z.1, g z))
  exact (contDiffOn_actualMorseChartDensity d hD hg hn).smul
    (hb.comp (contDiffOn_fst.prodMk hg) hmap)

/-- Freeze the Gaussian word at the stationary origin, retaining smooth
dependence on the parameters of the actual inverse chart. -/
theorem contDiffOn_actualMorse_frozenWeightedWord (d : ℕ) (axis : I → V) (w : List I)
    {g : P × V → V} {b : P × V → ℂ}
    {D D' : Set (P × V)} {A : Set P}
    (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) (hb : ContDiffOn ℝ ∞ b D')
    (hmap : MapsTo (fun z => (z.1,g z)) D D')
    (hn : ∀ z ∈ D, (fderiv ℝ (fun x => g (z.1,x)) z.2).det ≠ 0)
    (hA : MapsTo (fun p : P => (p,(0:V))) A D) :
    ContDiffOn ℝ ∞ (fun p : P => directionalWord (fun i _ => axis i) w
      (fun v => actualMorseChartDensity d g (p,v) • b (p,g (p,v))) 0) A :=
  (contDiffOn_actualMorse_weightedWord d axis w hD hg hb hmap hn).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn hA


/-- On a smooth genuine inverse collar the angular fiber derivative is
nonsingular: restrict the exact inverse equation to that fiber. -/
theorem actualMorse_inverseFiber_det_ne_zero
    (m : PartialHomeomorph (P × V) (P × V))
    {D W : Set (P × V)} (hD : IsOpen D) (hW : IsOpen W)
    (hDt : D ⊆ m.target) (hm : ContDiffOn ℝ ∞ m.symm D)
    (hmW : m.symm '' D ⊆ W) (hforward : ContDiffOn ℝ ∞ m W)
    (hpres : ∀ z ∈ D, (m.symm z).1 = z.1)
    (z : P × V) (hz : z ∈ D) :
    (fderiv ℝ (fun v => (m.symm (z.1,v)).2) z.2).det ≠ 0 := by
  let g := fun v : V => (m.symm (z.1,v)).2
  let f := fun v : V => (m (z.1,v)).2
  have hg : DifferentiableAt ℝ g z.2 :=
    (((hm.contDiffAt (hD.mem_nhds hz)).comp z.2
      (contDiff_const.prodMk contDiff_id).contDiffAt).snd).differentiableAt (by simp)
  have hin : (z.1,g z.2) = m.symm z := Prod.ext (hpres z hz).symm rfl
  have hf : DifferentiableAt ℝ f (g z.2) := by
    have hmem : (z.1,g z.2) ∈ W := hin ▸ hmW ⟨z,hz,rfl⟩
    exact (((hforward.contDiffAt (hW.mem_nhds hmem)).comp (g z.2)
      (contDiff_const.prodMk contDiff_id).contDiffAt).snd).differentiableAt (by simp)
  have he : (f ∘ g) =ᶠ[𝓝 z.2] id := by
    filter_upwards [((continuous_const.prodMk continuous_id :
      Continuous (fun v : V => (z.1,v))).continuousAt.eventually_mem (hD.mem_nhds hz))] with v hv
    have hh : (z.1,g v) = m.symm (z.1,v) := Prod.ext (hpres _ hv).symm rfl
    change (m (z.1,g v)).2 = v
    rw [hh,m.right_inv (hDt hv)]
  have hder := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hf hg, fderiv_id] at hder
  have hd := congrArg (fun L : V →L[ℝ] V => L.det) hder
  change LinearMap.det ((fderiv ℝ f (g z.2)).toLinearMap.comp
    (fderiv ℝ g z.2).toLinearMap) = LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  intro h
  change LinearMap.det (fderiv ℝ g z.2).toLinearMap = 0 at h
  rw [h,mul_zero] at hd
  norm_num at hd

/-- Translation by the actual positive stationary branch changes no
Gaussian fiber derivative and hence retains the nonsingular density. -/
theorem actualMorse_translatedInverse_density_smooth
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V)) (c : P → V)
    {D W : Set (P × V)} {B : Set P} (hD : IsOpen D) (hW : IsOpen W)
    (hDt : D ⊆ m.target) (hm : ContDiffOn ℝ ∞ m.symm D)
    (hmW : m.symm '' D ⊆ W) (hforward : ContDiffOn ℝ ∞ m W)
    (hpres : ∀ z ∈ D, (m.symm z).1 = z.1)
    (hc : ContDiffOn ℝ ∞ c B) (hB : MapsTo Prod.fst D B) :
    ContDiffOn ℝ ∞ (actualMorseChartDensity d (fun z => c z.1 + (m.symm z).2)) D := by
  apply contDiffOn_actualMorseChartDensity d hD ((hc.comp contDiffOn_fst hB).add hm.snd)
  intro z hz
  change (fderiv ℝ (fun x => c z.1 + (m.symm (z.1,x)).2) z.2).det ≠ 0
  rw [fderiv_const_add]
  exact actualMorse_inverseFiber_det_ne_zero m hD hW hDt hm hmW hforward hpres z hz


/-- Instantiate the weighted word at the stationary origin with the
actual translated inverse. The determinant premise is discharged by
the exact inverse equation. -/
theorem contDiffOn_actualMorse_translatedFrozenWeightedWord
    (d : ℕ) (axis : I → V) (w : List I)
    (m : PartialHomeomorph (P × V) (P × V)) (c : P → V)
    {D W D' : Set (P × V)} {B A : Set P} (hD : IsOpen D) (hW : IsOpen W)
    (hDt : D ⊆ m.target) (hm : ContDiffOn ℝ ∞ m.symm D)
    (hmW : m.symm '' D ⊆ W) (hforward : ContDiffOn ℝ ∞ m W)
    (hpres : ∀ z ∈ D, (m.symm z).1 = z.1)
    (hc : ContDiffOn ℝ ∞ c B) (hB : MapsTo Prod.fst D B)
    {b : P × V → ℂ} (hb : ContDiffOn ℝ ∞ b D')
    (hmap : MapsTo (fun z => (z.1,c z.1 + (m.symm z).2)) D D')
    (hA : MapsTo (fun p : P => (p,(0:V))) A D) :
    let g : P × V → V := fun z => c z.1 + (m.symm z).2
    ContDiffOn ℝ ∞ (fun p : P => directionalWord (fun i _ => axis i) w
      (fun v => actualMorseChartDensity d g (p,v) • b (p,g (p,v))) 0) A := by
  dsimp only
  apply contDiffOn_actualMorse_frozenWeightedWord d axis w hD
    ((hc.comp contDiffOn_fst hB).add hm.snd) hb hmap _ hA
  intro z hz
  change (fderiv ℝ (fun x => c z.1 + (m.symm (z.1,x)).2) z.2).det ≠ 0
  rw [fderiv_const_add]
  exact actualMorse_inverseFiber_det_ne_zero m hD hW hDt hm hmW hforward hpres z hz


/-- Actual inverse pushforward axes and chart density, read at the
forward chart point. They are jointly smooth on its open source. -/
theorem contDiffOn_actualMorse_pulledBack_data
    (d : ℕ) (axis : I → V) {g : P × V → V}
    {D D' : Set (P × V)} (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D)
    {f : P × V → V} (hf : ContDiffOn ℝ ∞ f D')
    (hmap : MapsTo (fun z => (z.1,f z)) D' D)
    (hn : ∀ z ∈ D, (fderiv ℝ (fun x => g (z.1,x)) z.2).det ≠ 0) :
    (∀ i, ContDiffOn ℝ ∞ (fun z : P × V =>
      fderiv ℝ (fun v => g (z.1,v)) (f z) (axis i)) D') ∧
    ContDiffOn ℝ ∞ (fun z : P × V => actualMorseChartDensity d g (z.1,f z)) D' := by
  refine ⟨fun i => ?_, (contDiffOn_actualMorseChartDensity d hD hg hn).comp
    (contDiffOn_fst.prodMk hf) hmap⟩
  exact ((contDiffOn_actualMorse_fiberDeriv hD hg).comp
    (contDiffOn_fst.prodMk hf) hmap).clm_apply contDiffOn_const

section Tables
open DirectionalWordTable
variable {X J K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype K]

/-- The same recursive differential coefficient table is jointly smooth
on an open chart source. No global extensions of its coefficients are
necessary for this regularity or order bound. -/
theorem actualMorse_step_table_smoothOn (axis : K → X) {U : Set X}
    (hU : IsOpen U) {v : K → X → ℝ} (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U)
    {n : ℕ} {t : Table X K}
    (ht : ∀ p ∈ t, ContDiffOn ℝ ∞ p.1 U ∧ p.2.length ≤ n) :
    ∀ p ∈ step axis v t, ContDiffOn ℝ ∞ p.1 U ∧ p.2.length ≤ n+1 := by
  induction t with
  | nil => simp [step]
  | cons p t ih =>
    obtain ⟨c,w⟩ := p
    obtain ⟨hc,hw⟩ := ht (c,w) (by simp)
    have hV : ContDiffOn ℝ ∞ (fun x => ∑ i, v i x • axis i) U :=
      ContDiffOn.sum (fun i _ => (hv i).smul contDiffOn_const)
    intro p hp
    simp only [step, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨i,rfl⟩ | hp
    · exact ⟨(hc.fderiv_of_isOpen hU (by simp)).clm_apply hV, hw.trans (Nat.le_succ _)⟩
    · exact ⟨hc.mul (hv i), Nat.succ_le_succ hw⟩
    · exact ih (fun q hq => ht q (by simp [hq])) p hp

theorem actualMorse_weighted_table_smoothOn (axis : K → X) {U : Set X}
    (hU : IsOpen U) {v : J → K → X → ℝ}
    (hv : ∀ j i, ContDiffOn ℝ ∞ (v j i) U)
    {k : X → ℝ} (hk : ContDiffOn ℝ ∞ k U) (w : List J) :
    ∀ p ∈ buildWeighted axis v k w, ContDiffOn ℝ ∞ p.1 U ∧ p.2.length ≤ w.length := by
  induction w with
  | nil => simp [buildWeighted,hk]
  | cons j w ih => exact actualMorse_step_table_smoothOn axis hU (hv j) ih

/-- Freezing at a smoothly varying stationary graph preserves regularity
of each coefficient, and its maximal differential order. In the actual
chart use ambient product axes (0, eᵢ). -/
theorem actualMorse_frozen_table_smoothOn (axis : K → X) {U : Set X}
    (hU : IsOpen U) {v : J → K → X → ℝ}
    (hv : ∀ j i, ContDiffOn ℝ ∞ (v j i) U)
    {k : X → ℝ} (hk : ContDiffOn ℝ ∞ k U) (w : List J)
    {A : Set P} {c : P → X} (hc : ContDiffOn ℝ ∞ c A) (hmap : MapsTo c A U) :
    ∀ p ∈ (buildWeighted axis v k w).map (fun q => (q.1 ∘ c,q.2)),
      ContDiffOn ℝ ∞ p.1 A ∧ p.2.length ≤ w.length := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hqs,hql⟩ := actualMorse_weighted_table_smoothOn axis hU hv hk w q hq
  exact ⟨hqs.comp hc hmap,hql⟩


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem actualMorse_word_smoothOn (axis : K → X) {U : Set X} (hU : IsOpen U)
    (w : List K) {f : X → Y} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (word axis w f) U := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem actualMorse_evaluate_smoothOn (axis : K → X) {U : Set X} (hU : IsOpen U)
    {f : X → Y} (hf : ContDiffOn ℝ ∞ f U)
    {t : Table X K} (ht : ∀ p ∈ t, ContDiffOn ℝ ∞ p.1 U) :
    ContDiffOn ℝ ∞ (evaluate axis f t) U := by
  induction t with
  | nil => exact contDiffOn_const
  | cons p t ih =>
    exact ((ht p (by simp)).smul (actualMorse_word_smoothOn axis hU p.2 hf)).add
      (ih fun q hq => ht q (by simp [hq]))

theorem actualMorse_evaluate_step (axis : K → X) (v : K → X → ℝ)
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContDiffOn ℝ ∞ f U)
    {t : Table X K} (ht : ∀ p ∈ t, ContDiffOn ℝ ∞ p.1 U) (x : X) (hx : x ∈ U) :
    evaluate axis f (step axis v t) x =
      direction (fun y => ∑ i, v i y • axis i) (evaluate axis f t) x := by
  induction t with
  | nil => simp [step, evaluate, direction, show evaluate axis f [] = 0 by rfl]
  | cons p t ih =>
    obtain ⟨c,w⟩ := p
    have ht' : ∀ p ∈ t, ContDiffOn ℝ ∞ p.1 U := fun q hq => ht q (by simp [hq])
    have hc : DifferentiableAt ℝ c x := ((ht (c,w) (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hw : DifferentiableAt ℝ (word axis w f) x :=
      ((actualMorse_word_smoothOn axis hU w hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hr : DifferentiableAt ℝ (evaluate axis f t) x :=
      ((actualMorse_evaluate_smoothOn axis hU hf ht').contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    let V : X := ∑ i, v i x • axis i
    change evaluate axis f (step axis v ((c,w)::t)) x =
      fderiv ℝ (fun y => c y • word axis w f y + evaluate axis f t y) x V
    rw [fderiv_add (hc.smul hw) hr, ContinuousLinearMap.add_apply,
      fderiv_smul hc hw]
    simp only [step, evaluate, List.map_cons, List.sum_cons]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_apply]
    rw [← evaluate, ih ht']
    simp only [direction, word, V, map_sum, map_smul, Finset.smul_sum, mul_smul]
    have he : ((Finset.univ : Finset K).toList.map
        (fun i => c x • (v i x • fderiv ℝ (word axis w f) x (axis i)))).sum =
        ∑ i, c x • (v i x • fderiv ℝ (word axis w f) x (axis i)) :=
      Finset.sum_map_toList _ _
    simp only [Function.comp_def, word, direction, mul_smul]
    rw [he]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [Finset.sum_congr rfl (fun i _ => (smul_comm (v i x) (c x) _))]
    rw [Finset.sum_smul]
    simp_rw [smul_assoc]
    abel


theorem actualMorse_evaluate_weighted (axis : K → X) {U : Set X}
    (hU : IsOpen U) {v : J → K → X → ℝ}
    (hv : ∀ j i, ContDiffOn ℝ ∞ (v j i) U)
    {k : X → ℝ} (hk : ContDiffOn ℝ ∞ k U) (w : List J)
    {f : X → Y} (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (evaluate axis f (buildWeighted axis v k w))
      (applyWord axis v w (fun x => k x • f x)) U := by
  induction w with
  | nil => intro x hx; simp [buildWeighted,evaluate,word,applyWord]
  | cons j w ih =>
    intro x hx
    change evaluate axis f (step axis (v j) (buildWeighted axis v k w)) x = _
    rw [actualMorse_evaluate_step axis (v j) hU hf
      (fun p hp => (actualMorse_weighted_table_smoothOn axis hU hv hk w p hp).1) x hx]
    have he : evaluate axis f (buildWeighted axis v k w) =ᶠ[𝓝 x]
        applyWord axis v w (fun x => k x • f x) :=
      mem_of_superset (hU.mem_nhds hx) (fun y hy => ih hy)
    unfold direction
    rw [he.fderiv_eq]
    rfl

end Tables

/-- Localize a genuinely smooth joint coefficient by compactly supported
angular and spatial cutoffs whose product support stays in its open
collar. Its zero extension has a common spatial support and admits the
uniform Fourier separation estimate at every fixed angular derivative
order. -/
theorem actualMorse_localizedCoefficient_separation {P V : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {U : Set (P × V)} (hU : IsOpen U) {a : P × V → ℂ}
    (ha : ContDiffOn ℝ ∞ a U)
    {χ : P → ℝ} {β : V → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hβ : ContDiff ℝ ∞ β)
    (hχc : HasCompactSupport χ) (hβc : HasCompactSupport β)
    (hsub : tsupport χ ×ˢ tsupport β ⊆ U)
    {A : Set P} (hA : IsCompact A) (n : ℕ) (m : Fin n → P) :
    ∃ g : P → V → ℂ,
      ContDiff ℝ ∞ (Function.uncurry g) ∧
      (∀ z ∈ U, g z.1 z.2 = (χ z.1 * β z.2) • a z) ∧
      (∀ p x, x ∉ tsupport β → g p x = 0) ∧
      ∃ B ≥ (0 : ℝ), ∀ p ∈ A, ∀ ξ : V,
        ‖iteratedFDeriv ℝ n (fun q => separatedCoefficient (g q) ξ) p m‖ ≤ B := by
  let f : P × V → ℂ := fun z => (χ z.1 * β z.2) • a z
  let K := tsupport χ ×ˢ tsupport β
  have hK : IsCompact K := hχc.prod hβc
  have hf : ContDiffOn ℝ ∞ f U :=
    (((hχ.comp contDiff_fst).mul (hβ.comp contDiff_snd)).contDiffOn).smul ha
  have hf0 : ∀ z ∈ U \ K, f z = 0 := by
    intro z hz
    by_cases h1 : z.1 ∈ tsupport χ
    · have h2 : z.2 ∉ tsupport β := fun h => hz.2 ⟨h1,h⟩
      have hb0 : β z.2 = 0 := by
        by_contra hn
        exact h2 (subset_closure hn)
      simp [f,hb0]
    · have hc0 : χ z.1 = 0 := by
        by_contra hn
        exact h1 (subset_closure hn)
      simp [f,hc0]
  obtain ⟨F,hF,_,heq,hF0⟩ :=
    smooth_zero_extension_inside_compact hU hK hsub f hf hf0
  let g : P → V → ℂ := fun p x => F (p,x)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := hF
  have hs : ∀ p x, x ∉ tsupport β → g p x = 0 := by
    intro p x hx
    by_cases hu : (p,x) ∈ U
    · exact (heq _ hu).trans (hf0 _ ⟨hu,fun hm => hx hm.2⟩)
    · exact hF0 _ hu
  have hβcompact : IsCompact (tsupport β) := hβc
  refine ⟨g,hg,heq,hs,?_⟩
  exact angular_word_uniform_separation (P := P) (V := V) (f := g) (K := tsupport β) (A := A) hβcompact hA hg hs n m

end Falconer
