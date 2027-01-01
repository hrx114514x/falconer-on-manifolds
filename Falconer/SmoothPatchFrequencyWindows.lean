import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The frequency row of the charged mixed derivative is independent of
frequency; the spatial row scales by the frequency. Compact slabs admit
a finite smooth window cover with one common spatial neighborhood. -/
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology BigOperators
namespace Falconer

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem smoothPatch_scaled_row_derivative
    (f : V → W → ℝ) (u : V) (v w : W) (τ : ℝ)
    (hf : DifferentiableAt ℝ (fun x => fderiv ℝ (f x) v w) u) :
    fderiv ℝ (fun x => τ * fderiv ℝ (f x) v w) u =
      τ • fderiv ℝ (fun x => fderiv ℝ (f x) v w) u := by
  exact hf.hasFDerivAt.const_smul τ |>.fderiv

/-- No extra rank assumption is needed at each frequency: the radial row
and the spatial rows at frequency one determine the kernel for all
nonzero frequencies. These are the actual differentiated scalar rows. -/
theorem smoothPatch_scaled_rows_rank
    (f : V → W → ℝ) (u : V) (v : W)
    (hf : ∀ w, DifferentiableAt ℝ (fun x => fderiv ℝ (f x) v w) u)
    (hRank : ∀ h : V, fderiv ℝ (fun x => f x v) u h = 0 →
      (∀ w, fderiv ℝ (fun x => fderiv ℝ (f x) v w) u h = 0) → h = 0)
    (τ : ℝ) (hτ : τ ≠ 0) (h : V)
    (hrad : fderiv ℝ (fun x => f x v) u h = 0)
    (hmixed : ∀ w, fderiv ℝ (fun x => τ * fderiv ℝ (f x) v w) u h = 0) : h = 0 := by
  apply hRank h hrad
  intro w
  have he := hmixed w
  rw [smoothPatch_scaled_row_derivative f u v w τ (hf w),
    ContinuousLinearMap.smul_apply, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hτ

/-- Actual scalar output differential in the (spatial, frequency)
variables of the phase. -/
theorem smoothPatch_radial_phase_output_row
    (f : W → ℝ) (v w : W) (τ σ : ℝ)
    (hf : DifferentiableAt ℝ f v) :
    fderiv ℝ (fun p : W × ℝ => p.2 * f p.1) (v,τ) (w,σ) =
      τ * fderiv ℝ f v w + σ * f v := by
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := (v,τ))).mul
    (hf.hasFDerivAt.comp (v,τ) (hasFDerivAt_fst (𝕜 := ℝ) (p := (v,τ))))
  change fderiv ℝ (fun p : W × ℝ => p.2 * (f ∘ Prod.fst) p) (v,τ) (w,σ) = _
  rw [h.fderiv]
  simp [mul_comm, add_comm]

/-- The actual bundled mixed derivative of the scaled phase has zero
kernel at each nonzero frequency, using the unscaled spatial/radial
rank data and smoothness of the output differential field. -/
theorem smoothPatch_scaled_bundled_rank
    (f : V → W → ℝ) (u : V) (v : W) (τ : ℝ) (hτ : τ ≠ 0)
    (hF : ∀ᶠ x in 𝓝 u, DifferentiableAt ℝ (f x) v)
    (hf : ∀ w, DifferentiableAt ℝ (fun x => fderiv ℝ (f x) v w) u)
    (hRank : ∀ h : V, fderiv ℝ (fun x => f x v) u h = 0 →
      (∀ w, fderiv ℝ (fun x => fderiv ℝ (f x) v w) u h = 0) → h = 0)
    (hG : DifferentiableAt ℝ (fun x => fderiv ℝ
      (fun p : W × ℝ => p.2 * f x p.1) (v,τ)) u) :
    Function.Injective (fderiv ℝ (fun x => fderiv ℝ
      (fun p : W × ℝ => p.2 * f x p.1) (v,τ)) u) := by
  let G := fun x : V => fderiv ℝ (fun p : W × ℝ => p.2 * f x p.1) (v,τ)
  let L := fderiv ℝ G u
  have hd (q : W × ℝ) :
      HasFDerivAt (fun x => G x q) ((ContinuousLinearMap.apply ℝ ℝ q).comp L) u :=
    (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp u hG.hasFDerivAt
  have hfreq : fderiv ℝ (fun x => f x v) u =
      (ContinuousLinearMap.apply ℝ ℝ ((0 : W),(1 : ℝ))).comp L := by
    apply HasFDerivAt.fderiv
    apply (hd (0,1)).congr_of_eventuallyEq
    filter_upwards [hF] with x hx
    change f x v = fderiv ℝ (fun p : W × ℝ => p.2 * f x p.1) (v,τ) (0,1)
    rw [smoothPatch_radial_phase_output_row (f x) v 0 τ 1 hx]
    simp
  have hspatial (w : W) :
      fderiv ℝ (fun x => τ * fderiv ℝ (f x) v w) u =
        (ContinuousLinearMap.apply ℝ ℝ (w,(0 : ℝ))).comp L := by
    apply HasFDerivAt.fderiv
    apply (hd (w,0)).congr_of_eventuallyEq
    filter_upwards [hF] with x hx
    change τ * fderiv ℝ (f x) v w =
      fderiv ℝ (fun p : W × ℝ => p.2 * f x p.1) (v,τ) (w,0)
    rw [smoothPatch_radial_phase_output_row (f x) v w τ 0 hx]
    simp
  change Function.Injective L
  intro h₁ h₂ heq
  apply sub_eq_zero.mp
  have hz : L (h₁-h₂) = 0 := by rw [map_sub,heq,sub_self]
  apply smoothPatch_scaled_rows_rank f u v hf hRank τ hτ
  · rw [hfreq,ContinuousLinearMap.comp_apply,hz]
    simp
  · intro w
    rw [hspatial w,ContinuousLinearMap.comp_apply,hz]
    simp

/-- A compact frequency slab admits finitely many smooth bump windows,
with a common open spatial neighborhood and a frozen quantitative
approximation bound on the entire closed support of every window. -/
theorem smoothPatch_compact_frequency_windows
    {P : Type*} [MetricSpace P] {Z : Type*} [NormedAddCommGroup Z]
    (A : P × ℝ → Z) (p₀ : P) (K : Set ℝ) (hK : IsCompact K)
    (ε : K → ℝ) (hε : ∀ t, 0 < ε t)
    (hA : ∀ t : K, ContinuousAt A (p₀,t.1)) :
    ∃ (S : Finset K) (U : Set P) (b : ∀ t : K, ContDiffBump t.1),
      IsOpen U ∧ p₀ ∈ U ∧
      (∀ p ∈ U, ∀ t ∈ S, ∀ τ ∈ tsupport (b t),
        ‖A (p,τ) - A (p₀,t.1)‖ < ε t) ∧
      (∀ τ ∈ K, 1 ≤ ∑ t ∈ S, (b t τ)^2) := by
  classical
  have hδ (t : K) : ∃ δ > 0, ∀ q : P × ℝ,
      dist q (p₀,t.1) < δ → ‖A q - A (p₀,t.1)‖ < ε t := by
    obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hA t) (ε t) (hε t)
    exact ⟨δ,hδ,fun q hq => by simpa [dist_eq_norm] using h hq⟩
  choose δ hδ hclose using hδ
  let b (t : K) : ContDiffBump t.1 :=
    ⟨δ t / 4, δ t / 2, by linarith [hδ t], by linarith [hδ t]⟩
  let C : K → Set ℝ := fun t => ball t.1 (δ t / 4)
  have hcover : K ⊆ ⋃ t : K, C t := by
    intro τ hτ
    apply mem_iUnion.mpr
    exact ⟨⟨τ,hτ⟩, mem_ball_self (by linarith [hδ ⟨τ,hτ⟩])⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover C (fun _ => isOpen_ball) hcover
  let U := ⋂ t ∈ S, ball p₀ (δ t / 2)
  refine ⟨S,U,b, isOpen_biInter_finset (fun _ _ => isOpen_ball), ?_, ?_, ?_⟩
  · simp only [U,mem_iInter]
    exact fun t _ => mem_ball_self (by linarith [hδ t])
  · intro p hp t ht τ hτ
    have hp' : dist p p₀ < δ t / 2 :=
      (mem_iInter.mp (mem_iInter.mp hp t) ht)
    rw [(b t).tsupport_eq] at hτ
    have hτ' : dist τ t.1 ≤ δ t / 2 := hτ
    apply hclose t
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by linarith [hδ t],by linarith [hδ t]⟩
  · intro τ hτ
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hS hτ)
    obtain ⟨htS,htC⟩ := mem_iUnion.mp ht
    have hb : b t τ = 1 := (b t).one_of_mem_closedBall (ball_subset_closedBall htC)
    calc
      1 = (b t τ)^2 := by rw [hb]; norm_num
      _ ≤ ∑ t ∈ S, (b t τ)^2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (b i τ)) htS

/-- The compact-window construction preserves the quantitative frozen
minor estimates and the local lower bound on each closed support. -/
theorem smoothPatch_frozen_frequency_windows
    {P : Type*} [MetricSpace P] (A : P × ℝ → V →L[ℝ] W)
    (p₀ : P) (K : Set ℝ) (hK : IsCompact K)
    (c : K → ℝ) (hc : ∀ t, 0 < c t)
    (hlower : ∀ t : K, ∀ h : V, c t * ‖h‖ ≤ ‖A (p₀,t.1) h‖)
    (hA : ∀ t : K, ContinuousAt A (p₀,t.1)) :
    ∃ (S : Finset K) (U : Set P) (b : ∀ t : K, ContDiffBump t.1),
      IsOpen U ∧ p₀ ∈ U ∧
      (∀ p ∈ U, ∀ t ∈ S, ∀ τ ∈ tsupport (b t),
        ‖A (p,τ) - A (p₀,t.1)‖ < c t / 2 ∧
        ∀ h, c t / 2 * ‖h‖ ≤ ‖A (p,τ) h‖) ∧
      (∀ τ ∈ K, 1 ≤ ∑ t ∈ S, (b t τ)^2) := by
  obtain ⟨S,U,b,hU,hp,hbound,hcover⟩ :=
    smoothPatch_compact_frequency_windows A p₀ K hK (fun t => c t / 2)
      (fun t => by linarith [hc t]) hA
  refine ⟨S,U,b,hU,hp,?_,hcover⟩
  intro p hp t ht τ hτ
  have h := hbound p hp t ht τ hτ
  refine ⟨h,?_⟩
  intro v
  have he : ‖(A (p,τ) - A (p₀,t.1)) v‖ ≤ c t / 2 * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
  have heq : A (p₀,t.1) v = A (p,τ) v - (A (p,τ) - A (p₀,t.1)) v := by simp
  have htri := norm_sub_le (A (p,τ) v) ((A (p,τ) - A (p₀,t.1)) v)
  rw [←heq] at htri
  linarith [hlower t v]

/-- Finite-dimensional injectivity provides the quantitative anchors
for the compact frequency windows, without a separately assumed lower
singular bound. -/
theorem smoothPatch_injective_frequency_windows
    {P : Type*} [MetricSpace P] [FiniteDimensional ℝ V]
    (A : P × ℝ → V →L[ℝ] W)
    (p₀ : P) (K : Set ℝ) (hK : IsCompact K)
    (hrank : ∀ t : K, Function.Injective (A (p₀,t.1)))
    (hA : ∀ t : K, ContinuousAt A (p₀,t.1)) :
    ∃ (S : Finset K) (U : Set P) (b : ∀ t : K, ContDiffBump t.1)
      (c : K → ℝ), IsOpen U ∧ p₀ ∈ U ∧
      (∀ t, 0 < c t ∧ ∀ h, c t * ‖h‖ ≤ ‖A (p₀,t.1) h‖) ∧
      (∀ p ∈ U, ∀ t ∈ S, ∀ τ ∈ tsupport (b t),
        ‖A (p,τ) - A (p₀,t.1)‖ < c t / 2 ∧
        ∀ h, c t / 2 * ‖h‖ ≤ ‖A (p,τ) h‖) ∧
      (∀ τ ∈ K, 1 ≤ ∑ t ∈ S, (b t τ)^2) := by
  have hl (t : K) : ∃ m : ℝ, 0 < m ∧ ∀ h, m * ‖h‖ ≤ ‖A (p₀,t.1) h‖ := by
    obtain ⟨C,hC,hanti⟩ := ((A (p₀,t.1)).toLinearMap.injective_iff_antilipschitz).mp (hrank t)
    refine ⟨(C : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hC),?_⟩
    intro v
    simpa [dist_eq_norm] using hanti.mul_le_dist v 0
  choose c hc hlower using hl
  obtain ⟨S,U,b,hU,hp,hbound,hcover⟩ :=
    smoothPatch_frozen_frequency_windows A p₀ K hK c hc hlower hA
  exact ⟨S,U,b,c,hU,hp,fun t => ⟨hc t,hlower t⟩,hbound,hcover⟩

set_option maxHeartbeats 2000000 in
/-- Apply finite-dimensional quantitative window selection to the actual
mixed differential on the positive shell [1/2,2]. Rank data are needed
only at the spatial anchor; smoothness of the phase supplies the local
differentiability and continuity inputs. -/
theorem smoothPatch_actual_shell_frequency_windows
    [FiniteDimensional ℝ V] (f : V → W → ℝ) (u : V) (v : W)
    (hF : ∀ᶠ x in 𝓝 u, DifferentiableAt ℝ (f x) v)
    (hf : ∀ w, DifferentiableAt ℝ (fun x => fderiv ℝ (f x) v w) u)
    (hRank : ∀ h : V, fderiv ℝ (fun x => f x v) u h = 0 →
      (∀ w, fderiv ℝ (fun x => fderiv ℝ (f x) v w) u h = 0) → h = 0)
    (hG : ∀ τ ∈ Icc ((1:ℝ)/2) 2, DifferentiableAt ℝ (fun x => fderiv ℝ
      (fun p : W × ℝ => p.2 * f x p.1) (v,τ)) u) :
    let A : (V × W) × ℝ → V →L[ℝ] ((W × ℝ) →L[ℝ] ℝ) := fun p =>
      fderiv ℝ (fun x => fderiv ℝ (fun q : W × ℝ => q.2 * f x q.1) (p.1.2,p.2)) p.1.1
    let K := Icc ((1:ℝ)/2) 2
    (∀ t ∈ K, ContinuousAt A ((u,v),t)) →
    ∃ (S : Finset K) (U : Set (V × W)) (b : ∀ t : K, ContDiffBump t.1)
      (c : K → ℝ), IsOpen U ∧ (u,v) ∈ U ∧
      (∀ t, 0 < c t ∧ ∀ h, c t * ‖h‖ ≤ ‖A ((u,v),t.1) h‖) ∧
      (∀ p ∈ U, ∀ t ∈ S, ∀ τ ∈ tsupport (b t),
        ‖A (p,τ) - A ((u,v),t.1)‖ < c t / 2 ∧
        ∀ h, c t / 2 * ‖h‖ ≤ ‖A (p,τ) h‖) ∧
      (∀ τ ∈ K, 1 ≤ ∑ t ∈ S, (b t τ)^2) := by
  intro A K hA
  have hr : ∀ t : K, Function.Injective (A ((u,v),t.1)) := by
    intro t
    exact smoothPatch_scaled_bundled_rank f u v t.1
      (by have h := t.2.1; linarith) hF hf hRank (hG t.1 t.2)
  exact smoothPatch_injective_frequency_windows A (u,v) K isCompact_Icc hr
    (fun t => hA t.1 t.2)

/-- A pointwise square cover combines the individual squared shell
energies without any frequency exponent loss. -/
theorem smoothPatch_window_square_energy
    {ι : Type*} (S : Finset ι) (b : ι → ℝ → ℝ) (g : ℝ → ℂ)
    (K : Set ℝ) (hK : MeasurableSet K) (M : ι → ℝ)
    (hcover : ∀ τ ∈ K, 1 ≤ ∑ j ∈ S, (b j τ)^2)
    (hg : IntegrableOn (fun τ => ‖g τ‖^2) K)
    (hb : ∀ j ∈ S, IntegrableOn (fun τ => ‖b j τ • g τ‖^2) K)
    (hM : ∀ j ∈ S, ∫ τ in K, ‖b j τ • g τ‖^2 ≤ M j) :
    ∫ τ in K, ‖g τ‖^2 ≤ ∑ j ∈ S, M j := by
  classical
  have hI : IntegrableOn (fun τ => ∑ j ∈ S, ‖b j τ • g τ‖^2) K :=
    integrable_finset_sum _ hb
  have hpoint : ∀ τ ∈ K, ‖g τ‖^2 ≤ ∑ j ∈ S, ‖b j τ • g τ‖^2 := by
    intro τ hτ
    calc
      ‖g τ‖^2 = 1 * ‖g τ‖^2 := by ring
      _ ≤ (∑ j ∈ S, (b j τ)^2) * ‖g τ‖^2 :=
        mul_le_mul_of_nonneg_right (hcover τ hτ) (sq_nonneg _)
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∫ τ in K, ∑ j ∈ S, ‖b j τ • g τ‖^2 :=
      integral_mono_ae hg hI ((ae_restrict_mem hK).mono hpoint)
    _ = ∑ j ∈ S, ∫ τ in K, ‖b j τ • g τ‖^2 :=
      integral_finset_sum _ hb
    _ ≤ _ := Finset.sum_le_sum hM

end Falconer
