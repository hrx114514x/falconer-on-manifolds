import Falconer.SmoothPatchProductSlices
import Falconer.CompactSchwartzAmplitude
import Falconer.SmoothPatchFrequencyTail
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual compactly supported oscillatory tests on a local smooth
product chart. The phase is extended before exponentiation; the exponent
itself is not assumed to have compact support. -/
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap
namespace Falconer

section Cutoff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [HasContDiffBump E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [HasContDiffBump F] [ProperSpace F]

/-- The exact product of two independent smooth bumps, compactly
supported in the closed product of their outer balls. -/
theorem smoothPatch_product_bump_support
    {x : E} {y : F} (β : ContDiffBump x) (γ : ContDiffBump y) :
    tsupport (fun p : E × F => β p.1 * γ p.2) ⊆
      closedBall x β.rOut ×ˢ closedBall y γ.rOut := by
  apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
  intro p hp
  change β p.1 * γ p.2 ≠ 0 at hp
  refine ⟨mem_closedBall.mpr ?_,mem_closedBall.mpr ?_⟩
  · by_contra! h
    exact hp (by rw [β.zero_of_le_dist h.le,zero_mul])
  · by_contra! h
    exact hp (by rw [γ.zero_of_le_dist h.le,mul_zero])

theorem smoothPatch_product_bump_compact
    {x : E} {y : F} (β : ContDiffBump x) (γ : ContDiffBump y) :
    HasCompactSupport (fun p : E × F => β p.1 * γ p.2) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset
    isClosed_closure (smoothPatch_product_bump_support β γ)

/-- Multiply a phase defined on an open product neighborhood by two
larger bumps. Outside the open set both tails have exact zero germs;
inside it the extension is smooth. It agrees as germs on the entire
smaller product of closed balls, not merely at their centers. -/
theorem smoothPatch_extend_product_phase
    (x : E) (y : F) (a b R : ℝ) (ha : 0 < a) (hab : a < b) (hbR : b < R)
    (f : E × F → ℝ)
    (hf : ContDiffOn ℝ ∞ f (ball x R ×ˢ ball y R)) :
    ∃ g : E × F → ℝ, ContDiff ℝ ∞ g ∧
      tsupport g ⊆ closedBall x b ×ˢ closedBall y b ∧ HasCompactSupport g ∧
      ∀ p ∈ ball x a ×ˢ ball y a, g =ᶠ[𝓝 p] f := by
  let β : ContDiffBump x := ⟨a,b,ha,hab⟩
  let γ : ContDiffBump y := ⟨a,b,ha,hab⟩
  let C : E × F → ℝ := fun p => β p.1 * γ p.2
  let g : E × F → ℝ := fun p => C p * f p
  have hC : ContDiff ℝ ∞ C := (β.contDiff.comp contDiff_fst).mul (γ.contDiff.comp contDiff_snd)
  have hs : tsupport g ⊆ closedBall x b ×ˢ closedBall y b :=
    tsupport_mul_subset_left.trans (smoothPatch_product_bump_support β γ)
  have hc : HasCompactSupport g := ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hs
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun p => ?_,hs,hc,?_⟩
  · by_cases hp : p ∈ ball x R ×ˢ ball y R
    · exact hC.contDiffAt.mul ((hf p hp).contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp))
    · have hn : p ∉ tsupport g := by
        intro h
        have hx := hs h
        exact hp ⟨closedBall_subset_ball hbR hx.1,closedBall_subset_ball hbR hx.2⟩
      have hz : g =ᶠ[𝓝 p] (fun _ => 0) := by
        have hh := isClosed_closure.isOpen_compl.mem_nhds hn
        filter_upwards [hh] with z hz
        by_contra hnz
        exact hz (subset_closure hnz)
      exact contDiffAt_const.congr_of_eventuallyEq hz
  · intro p hp
    have h1 : (fun q : E × F => β q.1) =ᶠ[𝓝 p] 1 :=
      (β.eventuallyEq_one_of_mem_ball hp.1).comp_tendsto continuous_fst.continuousAt
    have h2 : (fun q : E × F => γ q.2) =ᶠ[𝓝 p] 1 :=
      (γ.eventuallyEq_one_of_mem_ball hp.2).comp_tendsto continuous_snd.continuousAt
    filter_upwards [h1,h2] with q hq hq'
    simp [g,C,hq,hq']

/-- The honest oscillatory cutoff equals the original phase on the inner
closed product and its support is confined to smaller outer balls where
the extended phase has the same germs as the actual phase. -/
noncomputable def smoothPatch_oscillatory_test
    (A : E × F → ℂ) (g : E × F → ℝ) (R τ : ℝ) (p : E × F) : ℂ :=
  Complex.exp (Complex.I * ((-2 * Real.pi * R * τ * g p : ℝ) : ℂ)) * A p

theorem smoothPatch_oscillatory_test_smooth
    (A : E × F → ℂ) (g : E × F → ℝ) (R τ : ℝ)
    (hA : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (smoothPatch_oscillatory_test A g R τ) := by
  apply ContDiff.mul _ hA
  apply ContDiff.cexp
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hg))

theorem smoothPatch_oscillatory_test_support
    (A : E × F → ℂ) (g : E × F → ℝ) (R τ : ℝ) :
    tsupport (smoothPatch_oscillatory_test A g R τ) = tsupport A := by
  suffices Function.support (smoothPatch_oscillatory_test A g R τ) = Function.support A by
    unfold tsupport
    rw [this]
  ext p
  simp [Function.mem_support,smoothPatch_oscillatory_test,Complex.exp_ne_zero]

noncomputable def smoothPatch_schwartz_test
    (A : E × F → ℂ) (g : E × F → ℝ) (R τ : ℝ)
    (hA : ContDiff ℝ ∞ A) (hg : ContDiff ℝ ∞ g)
    (hcA : HasCompactSupport A) : 𝓢(E × F, ℂ) :=
  compactSchwartzAmplitude _ (smoothPatch_oscillatory_test_smooth A g R τ hA hg)
    (by unfold HasCompactSupport; rw [smoothPatch_oscillatory_test_support]; exact hcA)

theorem smoothPatch_local_schwartz_tests
    (x : E) (y : F) (r s a b L : ℝ)
    (hr : 0 < r) (hrs : r < s) (hsa : s < a) (hab : a < b) (hbL : b < L)
    (f : E × F → ℝ) (hf : ContDiffOn ℝ ∞ f (ball x L ×ˢ ball y L)) :
    ∃ χ₁ : E → ℝ, ∃ χ₂ : F → ℝ, ∃ g : E × F → ℝ,
      ContDiff ℝ ∞ χ₁ ∧ ContDiff ℝ ∞ χ₂ ∧
      (∀ u ∈ closedBall x r, χ₁ u = 1) ∧ (∀ v ∈ closedBall y r, χ₂ v = 1) ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ p ∈ closedBall x s ×ˢ closedBall y s, g =ᶠ[𝓝 p] f) ∧
      ∃ J : ℝ → ℝ → 𝓢(E × F,ℂ),
        (∀ R τ p, J R τ p = Complex.exp
          (Complex.I * ((-2 * Real.pi * R * τ * g p : ℝ) : ℂ)) *
            ((χ₁ p.1 : ℂ) * (χ₂ p.2 : ℂ))) ∧
        (∀ R τ, tsupport (J R τ : E × F → ℂ) ⊆
          closedBall x s ×ˢ closedBall y s) ∧
        (∀ R τ p, p ∈ closedBall x r ×ˢ closedBall y r →
          J R τ p = Complex.exp (Complex.I * ((-2 * Real.pi * R * τ * f p : ℝ) : ℂ))) := by
  obtain ⟨g,hg,_,hgc,heq⟩ := smoothPatch_extend_product_phase x y a b L
    (hr.trans (hrs.trans hsa)) hab hbL f hf
  let β : ContDiffBump x := ⟨r,s,hr,hrs⟩
  let γ : ContDiffBump y := ⟨r,s,hr,hrs⟩
  let A : E × F → ℂ := fun p => ((β p.1 * γ p.2 : ℝ) : ℂ)
  have hA : ContDiff ℝ ∞ A := Complex.ofRealCLM.contDiff.comp
    ((β.contDiff.comp contDiff_fst).mul (γ.contDiff.comp contDiff_snd))
  have hAs : tsupport A = tsupport (fun p : E × F => β p.1 * γ p.2) := by
    suffices Function.support A = Function.support (fun p : E × F => β p.1 * γ p.2) by
      unfold tsupport
      rw [this]
    ext p
    change ((β p.1 * γ p.2 : ℝ) : ℂ) ≠ 0 ↔ (β p.1 * γ p.2 : ℝ) ≠ 0
    exact not_congr Complex.ofReal_eq_zero
  have hcA : HasCompactSupport A := by
    unfold HasCompactSupport
    rw [hAs]
    exact smoothPatch_product_bump_compact β γ
  have heq' (p : E × F) (hp : p ∈ closedBall x s ×ˢ closedBall y s) :=
    heq p (show p ∈ ball x a ×ˢ ball y a from
      ⟨closedBall_subset_ball hsa hp.1,closedBall_subset_ball hsa hp.2⟩)
  refine ⟨β,γ,g,β.contDiff,γ.contDiff,fun u hu => β.one_of_mem_closedBall hu,
    fun v hv => γ.one_of_mem_closedBall hv,hg,hgc,heq',
    fun R τ => smoothPatch_schwartz_test A g R τ hA hg hcA,?_,?_,?_⟩
  · intro R τ p
    change _ * A p = _
    simp [A]
  · intro R τ
    change tsupport (smoothPatch_oscillatory_test A g R τ) ⊆ _
    rw [smoothPatch_oscillatory_test_support,hAs]
    exact smoothPatch_product_bump_support β γ
  · intro R τ p hp
    have hh := (heq' p ⟨closedBall_subset_closedBall hrs.le hp.1,
      closedBall_subset_closedBall hrs.le hp.2⟩).eq_of_nhds
    change Complex.exp (Complex.I * ((-2 * Real.pi * R * τ * g p : ℝ) : ℂ)) * A p = _
    simp [A,hh,β.one_of_mem_closedBall hp.1,γ.one_of_mem_closedBall hp.2]

end Cutoff

/-- A compactly supported global smooth function has uniform all-order
bounds on its actual global derivatives, not just on the original chart. -/
theorem smoothPatch_compact_global_jets
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V → W) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℕ → ℝ, (∀ n, 1 ≤ B n) ∧
      ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ B n := by
  have h (n : ℕ) : ∃ C ≥ (1:ℝ), ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hc.bddAbove_image
      (hf.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm.continuousOn
    refine ⟨max C 1,le_max_right _ _,?_⟩
    intro x
    by_cases hx : x ∈ tsupport f
    · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have hz : iteratedFDeriv ℝ n f x = 0 := by
        by_contra hn
        exact hx (tsupport_iteratedFDeriv_subset n (subset_closure hn))
      rw [hz,norm_zero]
      exact zero_le_one.trans (le_max_right _ _)
  choose B hB h' using h
  exact ⟨B,hB,h'⟩
/-- Uniform global jets of the bounded-frequency-slab phase are obtained
by actual constant scalar multiplication, keeping the large frequency R
outside all derivative constants. -/
theorem smoothPatch_slab_phase_jets
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ B : ℕ → ℝ, (∀ n, 1 ≤ B n) ∧ ∀ τ : ℝ, |τ| ≤ 2 → ∀ n x,
      ‖iteratedFDeriv ℝ n (fun p => -2 * Real.pi * τ * g p) x‖ ≤ B n := by
  obtain ⟨M,hM,hM'⟩ := smoothPatch_compact_global_jets g hg hc
  let B (n : ℕ) := max 1 (4*Real.pi*M n)
  refine ⟨B,fun n => le_max_left _ _,?_⟩
  intro τ hτ n x
  rw [show (fun p => -2 * Real.pi * τ * g p) = (-2 * Real.pi * τ) • g from rfl,
    iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hn := norm_smul_le (-2 * Real.pi * τ) (iteratedFDeriv ℝ n g x)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    abs_of_pos Real.pi_pos] at hn
  have hh : 2 * Real.pi * |τ| ≤ 4 * Real.pi := by nlinarith [Real.pi_pos]
  exact hn.trans ((mul_le_mul hh (hM' n x) (norm_nonneg _) (by positivity)).trans (le_max_right _ _))

open MeasureTheory
open scoped BigOperators Interval ENNReal

/-- Actual integration over the full finite-coordinate box. The support
hypothesis gives endpoint-zero germs, while the chosen maximal coordinate
is independent of the point and of the fixed transverse slice. This joins
the joint-slice IBP theorem to the genuine product measure. The linear
Fourier coefficient here is unnormalized (so the 2π convention is absorbed
into the frequency vector separately). -/
theorem smoothPatch_full_coordinate_tail {n : ℕ}
    (g : (Fin (n+1) → ℝ) → ℝ) (A : (Fin (n+1) → ℝ) → ℂ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hA : ContDiff ℝ ∞ A) (hcA : HasCompactSupport A)
    (L : ℝ) (hL : 0 < L)
    (hs : tsupport A ⊆ patchSliceBox (fun _ : Fin (n+1) => Ioo (-L) L))
    (m : ℕ) :
    ∃ B ≥ (1:ℝ), ∃ C ≥ (0:ℝ), ∀ (R τ : ℝ), 0 < R → |τ| ≤ 2 →
      ∀ ξ : Fin (n+1) → ℝ, 2*B*R ≤ ‖ξ‖ →
      ‖∫ p, Complex.exp (Complex.I * ((R*(-2*Real.pi*τ*g p) -
        ∑ j, ξ j*p j : ℝ) : ℂ)) * A p‖ ≤ C*(1/‖ξ‖)^m := by
  obtain ⟨M,hM,hM'⟩ := smoothPatch_slab_phase_jets g hg hgc
  obtain ⟨N,hN,hN'⟩ := smoothPatch_compact_global_jets A hA hcA
  let Q : ℕ → ℝ := fun k => M (k+1)
  obtain ⟨D,hD,hdec⟩ := smoothPatch_frequency_joint_slice (ι := Fin (n+1))
    N Q (fun k => zero_le_one.trans (hN k)) (fun k => zero_le_one.trans (hM _)) m
  let S : Set (Fin n → ℝ) := patchSliceBox (fun _ => Ioc (-L) L)
  have hS : (volume : Measure (Fin n → ℝ)) S < ⊤ :=
    patchSlice_Ioc_box_finite (fun _ => -L) (fun _ => L)
  refine ⟨M 1,hM 1, |L-(-L)| * D * (volume : Measure (Fin n → ℝ)).real S,
    by positivity,?_⟩
  intro R τ hR hτ ξ hhigh
  let F : (Fin (n+1) → ℝ) → ℝ := fun p => -2*Real.pi*τ*g p
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul hg
  have hF1 (p : Fin (n+1) → ℝ) : ‖fderiv ℝ F p‖ ≤ M 1 := by
    have h := hM' τ hτ 1 p
    rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero] at h
    exact h
  obtain ⟨i,hi,hi'⟩ := hdec ξ hR (hM 1) hhigh
  let I : Set (Fin (n+1) → ℝ) := patchSliceBox (fun _ => Ioc (-L) L)
  let K : (Fin (n+1) → ℝ) → ℂ := fun p => Complex.exp
    (Complex.I * ((R*F p - ∑ j, ξ j*p j : ℝ) : ℂ)) * A p
  have hK : Continuous K := by
    have hFc := hF.continuous
    have hAc := hA.continuous
    unfold K
    fun_prop
  have hint : IntegrableOn K I := patchSlice_Ioc_box_integrable _ _ _ hK.continuousOn
  have hzero (p : Fin (n+1) → ℝ) (hp : p ∉ I) : K p = 0 := by
    have hh : A p = 0 := by
      by_contra h
      apply hp
      intro j hj
      exact Ioo_subset_Ioc_self (hs (subset_tsupport A h) j hj)
    simp [K,hh]
  change ‖∫ p, K p‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    patchSlice_integral_iterated i (fun _ => Ioc (-L) L) K hint]
  have hsec (z : Fin n → ℝ) :
    ‖∫ t in Ioc (-L) L, K (i.insertNth t z)‖ ≤ |L-(-L)| * D*(1/‖ξ‖)^m := by
    rw [← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
    have hEnd (t : ℝ) (ht : t ≤ -L ∨ L ≤ t) :
        (fun x => A (Function.update (i.insertNth (0:ℝ) z) i x)) =ᶠ[𝓝 t] 0 := by
      have hh := patchSlice_endpoint_eventually_zero i z (-L) L A
        (fun p hp => hs hp i (mem_univ i)) t ht
      simpa only [Fin.update_insertNth] using hh
    have hh := hi' (i.insertNth (0:ℝ) z) F A hF hA
      (fun x _ => hF1 _)
      (fun x _ k _ _ => hM' τ hτ (k+1) _)
      (fun x _ j _ => hN' j _) (hEnd _ (Or.inl le_rfl)) (hEnd _ (Or.inr le_rfl))
    simpa only [Fin.update_insertNth,K] using hh
  have hh := norm_setIntegral_le_of_norm_le_const_ae hS (Filter.Eventually.of_forall hsec)
  dsimp [S] at hh
  simpa only [Function.comp_apply,mul_assoc,mul_left_comm,mul_comm] using hh

end Falconer
