import Falconer.SmoothPatchOutputTransport
import Falconer.SmoothPatchFrequencyWindows
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Choose frequency windows only after each anchor's phase-dependent
frozen radius is known. A finite subcover then permits one common
spatial box and independent spatial cutoffs. The window-specific hard
integration interval strictly contains the smooth window support. -/
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology BigOperators
namespace Falconer

abbrev PatchShell := Icc ((1:ℝ)/2) 2

noncomputable def patchRankWindowLower {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (t d e : ℝ) : Fin (n+1) → ℝ :=
  Fin.lastCases (t-d/2) (fun i => v i-e)

noncomputable def patchRankWindowUpper {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (t d e : ℝ) : Fin (n+1) → ℝ :=
  Fin.lastCases (t+d/2) (fun i => v i+e)

theorem patchRankWindow_order {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (t : ℝ) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    patchRankWindowLower v t d e ≤ patchRankWindowUpper v t d e := by
  intro i
  cases i using Fin.lastCases <;> simp [patchRankWindowLower,patchRankWindowUpper] <;> linarith

theorem patchRankWindow_box {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (t : ℝ) {d e : ℝ} (hd : 0 < d) (he : e < d) :
    Icc (patchRankWindowLower v t d e) (patchRankWindowUpper v t d e) ⊆
      ball ((patchEuclideanOutput n).symm (v,t)) d := by
  intro p hp
  rw [mem_ball, dist_eq_norm]
  apply (pi_norm_lt_iff hd).mpr
  intro i
  have h₁ := hp.1 i
  have h₂ := hp.2 i
  have hc₁ (i : Fin n) : (patchEuclideanOutput n).symm (v,t) i.castSucc = v i := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin n) × ℝ => w.1 i)
      ((patchEuclideanOutput n).apply_symm_apply (v,t))
    simpa only [patchEuclideanOutput_fst] using h
  have hc₂ : (patchEuclideanOutput n).symm (v,t) (Fin.last n) = t := by
    have h := congrArg Prod.snd ((patchEuclideanOutput n).apply_symm_apply (v,t))
    simpa only [patchEuclideanOutput_snd] using h
  cases i using Fin.lastCases
  · simp only [patchRankWindowLower,patchRankWindowUpper,Fin.lastCases_last] at h₁ h₂
    simp only [Pi.sub_apply, hc₂,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  · simp only [patchRankWindowLower,patchRankWindowUpper,Fin.lastCases_castSucc] at h₁ h₂
    simp only [Pi.sub_apply,hc₁,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith

theorem patchRankWindow_commonSpatialBox {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) (t d e : ℝ) :
    patchEuclideanSpatialBox (patchRankWindowLower v t d e) (patchRankWindowUpper v t d e) =
      {w : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, w i ∈ Ioc (v i-e) (v i+e)} := by
  ext w
  simp [patchEuclideanSpatialBox,patchRankWindowLower,patchRankWindowUpper]

theorem patchRankWindow_frequencyCover_small (d : PatchShell → ℝ) (hd : ∀ t, 0 < d t) (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ (S : Finset PatchShell) (b : ∀ t : PatchShell, ContDiffBump (t : ℝ)) (e : ℝ),
      0 < e ∧ e < r₀ ∧ (∀ t ∈ S, e < d t) ∧
      (∀ t, (b t).rIn = d t/8 ∧ (b t).rOut = d t/4) ∧
      ∀ τ ∈ PatchShell, 1 ≤ ∑ t ∈ S, (b t τ)^2 := by
  classical
  let b (t : PatchShell) : ContDiffBump (t : ℝ) :=
    ⟨d t/8,d t/4,by linarith [hd t],by linarith [hd t]⟩
  let U (t : PatchShell) := ball (t : ℝ) (d t/8)
  have hcov : (PatchShell : Set ℝ) ⊆ ⋃ t : PatchShell, U t :=
    fun τ hτ => mem_iUnion.mpr ⟨⟨τ,hτ⟩,mem_ball_self (by linarith [hd ⟨τ,hτ⟩])⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_ball) hcov
  let V := ⋂ t ∈ S, ball (0:ℝ) (d t)
  have hV : IsOpen V := isOpen_biInter_finset (fun _ _ => isOpen_ball)
  have hV0 : (0:ℝ) ∈ V := by
    simp only [V,mem_iInter]
    exact fun t _ => mem_ball_self (hd t)
  obtain ⟨ε,hε,hεV⟩ := Metric.isOpen_iff.mp hV 0 hV0
  let e := min ε r₀/2
  have hem : 0 < min ε r₀ := lt_min hε hr₀
  have he : 0 < e := half_pos hem
  have heε : e < ε := (half_lt_self hem).trans_le (min_le_left _ _)
  have her : e < r₀ := (half_lt_self hem).trans_le (min_le_right _ _)
  have heV : e ∈ V := hεV (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]; exact heε)
  refine ⟨S,b,e,he,her,?_,fun t => ⟨rfl,rfl⟩,?_⟩
  · intro t ht
    have hh := mem_iInter.mp (mem_iInter.mp heV t) ht
    simpa [Real.dist_eq,abs_of_pos he] using hh
  · intro τ hτ
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hS hτ)
    obtain ⟨htS,htU⟩ := mem_iUnion.mp ht
    have hb : b t τ = 1 := (b t).one_of_mem_closedBall (ball_subset_closedBall htU)
    calc
      1 = (b t τ)^2 := by rw [hb]; norm_num
      _ ≤ ∑ t ∈ S, (b t τ)^2 := Finset.single_le_sum (fun i _ => sq_nonneg (b i τ)) htS

theorem patchRankWindow_frequencyCover (d : PatchShell → ℝ) (hd : ∀ t, 0 < d t) :
    ∃ (S : Finset PatchShell) (b : ∀ t : PatchShell, ContDiffBump (t : ℝ)) (e : ℝ),
      0 < e ∧ (∀ t ∈ S, e < d t) ∧
      (∀ t, (b t).rIn = d t/8 ∧ (b t).rOut = d t/4) ∧
      ∀ τ ∈ PatchShell, 1 ≤ ∑ t ∈ S, (b t τ)^2 := by
  obtain ⟨S,b,e,he,_,hed,hb,hcov⟩ := patchRankWindow_frequencyCover_small d hd 1 zero_lt_one
  exact ⟨S,b,e,he,hed,hb,hcov⟩

end Falconer

namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

noncomputable def patchRankWindowAmplitude {n : ℕ}
    {u₀ : E} {v₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀) (b : ContDiffBump t)
    (q : (EuclideanSpace ℝ (Fin n) × ℝ) × E) : ℂ :=
  ((α q.2 * β q.1.1 * b q.1.2 : ℝ) : ℂ)

theorem patchRankWindowAmplitude_smooth {n : ℕ}
    {u₀ : E} {v₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀) (b : ContDiffBump t) :
    ContDiff ℝ ∞ (patchRankWindowAmplitude α β b) :=
  Complex.ofRealCLM.contDiff.comp
    (((α.contDiff.comp contDiff_snd).mul (β.contDiff.comp (contDiff_fst.comp contDiff_fst))).mul
      (b.contDiff.comp (contDiff_snd.comp contDiff_fst)))

theorem patchRankWindowAmplitude_support {n : ℕ}
    {u₀ : E} {v₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀) (b : ContDiffBump t) (u : E) :
    tsupport (fun w => patchRankWindowAmplitude α β b (w,u)) ⊆
      closedBall v₀ β.rOut ×ˢ closedBall t b.rOut := by
  apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
  intro w hw
  change patchRankWindowAmplitude α β b (w,u) ≠ 0 at hw
  refine ⟨?_,?_⟩
  · by_contra hn
    have hz : β w.1 = 0 := β.zero_of_le_dist (le_of_lt (lt_of_not_ge hn))
    exact hw (by simp [patchRankWindowAmplitude,hz])
  · by_contra hn
    have hz : b w.2 = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge hn))
    exact hw (by simp [patchRankWindowAmplitude,hz])

theorem patchRankWindowAmplitude_strips {n : ℕ}
    {u₀ : E} {v₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀) (b : ContDiffBump t)
    {d e : ℝ} (hβ : β.rOut < e) (hb : b.rOut < d/2) (u : E) :
    ∀ i, tsupport (fun p => patchOutputPullback (patchRankWindowAmplitude α β b) (p,u)) ⊆
      {p | p i ∈ Ioo (patchRankWindowLower v₀ t d e i) (patchRankWindowUpper v₀ t d e i)} := by
  apply patchOutputPullback_support_strips
  intro w hw
  obtain ⟨hv,hτ⟩ := patchRankWindowAmplitude_support α β b u hw
  refine ⟨?_,?_⟩
  · intro i
    have hci : |w.1 i - v₀ i| ≤ β.rOut := by
      have hh := PiLp.norm_apply_le (w.1-v₀) i
      change ‖w.1 i-v₀ i‖ ≤ ‖w.1-v₀‖ at hh
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (by simpa [mem_closedBall,dist_eq_norm] using hv)
    rw [patchRankWindowLower,patchRankWindowUpper,Fin.lastCases_castSucc,Fin.lastCases_castSucc,mem_Ioo]
    rw [abs_le] at hci
    constructor <;> linarith
  · rw [patchRankWindowLower,patchRankWindowUpper,Fin.lastCases_last,Fin.lastCases_last,mem_Ioo]
    rw [mem_closedBall,Real.dist_eq,abs_le] at hτ
    constructor <;> linarith

theorem patchRankWindowAmplitude_zero_outside {n : ℕ}
    {u₀ : E} {v₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (α : ContDiffBump u₀) (β : ContDiffBump v₀) (b : ContDiffBump t)
    (u : E) (w : EuclideanSpace ℝ (Fin n) × ℝ) (hu : u ∉ closedBall u₀ α.rOut) :
    patchRankWindowAmplitude α β b (w,u) = 0 := by
  have hz : α u = 0 := α.zero_of_le_dist (le_of_lt (lt_of_not_ge hu))
  simp [patchRankWindowAmplitude,hz]

/-- Globally smooth phase with injective mixed derivative at each frequency
anchor admits a finite family of actual oscillatory amplitudes, common
spatial cutoffs and a common compact input neighborhood. Every window has
a genuine decay estimate on its own strictly larger frequency interval,
not a hard-truncated slab. -/
theorem patchRankWindow_actualCutoffs_small {n : ℕ} [BorelSpace E]
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n)) (u₀ : E)
    (hφ : ContDiff ℝ ∞ φ) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hrank : ∀ t : PatchShell,
      Function.Injective (smoothPatchMixed (smoothPatchOutputGradient (patchOutputPullback φ))
        ((patchEuclideanOutput n).symm (v₀,t.1),u₀))) :
    ∃ (S : Finset PatchShell) (d : PatchShell → ℝ) (b : ∀ t : PatchShell, ContDiffBump (t : ℝ))
      (e : ℝ) (α : ContDiffBump u₀) (β : ContDiffBump v₀),
      0 < e ∧ e < r₀ ∧ (∀ t, 0 < d t) ∧ (∀ t ∈ S, e < d t) ∧
      α.rIn = e/4 ∧ α.rOut = e/2 ∧ β.rIn = e/4 ∧ β.rOut = e/2 ∧
      (∀ t, (b t).rIn = d t/8 ∧ (b t).rOut = d t/4) ∧
      (∀ τ ∈ PatchShell, 1 ≤ ∑ t ∈ S, (b t τ)^2) ∧
      ∀ t ∈ S, ∀ J : ℕ, ∃ C ≥ (0:ℝ),
        ∀ u ∈ closedBall u₀ e, ∀ v ∈ closedBall u₀ e, ∀ r ≥ (0:ℝ),
          ‖smoothPatchAdjointKernel
            (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
              {w | ∀ i : Fin n, w i ∈ Ioc (v₀ i-e) (v₀ i+e)}).prod
              (volume.restrict (Ioc (t.1-d t/2) (t.1+d t/2))))
            (smoothPatchOscillatoryAmplitude r φ (patchRankWindowAmplitude α β (b t))) (u,v)‖ ≤
            C*(1+r*dist u v)^(-(J:ℝ)) := by
  classical
  let p (t : PatchShell) := (patchEuclideanOutput n).symm (v₀,t.1)
  have H (t : PatchShell) := patchSlice_oscillatoryAdjoint_bound_uniform (patchOutputPullback φ)
    (p t) u₀ 1 zero_lt_one (patchOutputPullback_smooth φ hφ).contDiffOn (hrank t)
  choose d hd hd1 hK using H
  obtain ⟨S,b,e,he,her,hed,hb,hcov⟩ := patchRankWindow_frequencyCover_small d hd r₀ hr₀
  let α : ContDiffBump u₀ := ⟨e/4,e/2,by linarith,by linarith⟩
  let β : ContDiffBump v₀ := ⟨e/4,e/2,by linarith,by linarith⟩
  refine ⟨S,d,b,e,α,β,he,her,hd,hed,rfl,rfl,rfl,rfl,hb,hcov,?_⟩
  intro t ht J
  let A := patchRankWindowAmplitude α β (b t)
  let l := patchRankWindowLower v₀ t.1 (d t) e
  let B := patchRankWindowUpper v₀ t.1 (d t) e
  obtain ⟨C,hC,hbnd⟩ := hK t (patchOutputPullback A)
    (patchOutputPullback_smooth A (patchRankWindowAmplitude_smooth α β (b t))) J l B
    (patchRankWindow_order v₀ t.1 (hd t).le he.le)
    (patchRankWindow_box v₀ t.1 (hd t) (hed t ht))
  refine ⟨C,hC,?_⟩
  intro u hu v hv r hr
  have hu' : u ∈ ball u₀ (d t) := closedBall_subset_ball (hed t ht) hu
  have hv' : v ∈ ball u₀ (d t) := closedBall_subset_ball (hed t ht) hv
  have hsup := patchRankWindowAmplitude_strips α β (b t) (d := d t) (e := e)
    (by dsimp [β]; linarith) (by rw [(hb t).2]; linarith [hd t]) u
  have hh := hbnd u hu' v hv' hsup r
  rw [← patchOutput_kernel_identity,patchOutput_kernel_exponent hr] at hh
  simpa [l,B,patchRankWindow_commonSpatialBox,patchRankWindowLower,patchRankWindowUpper] using hh

theorem patchRankWindow_actualCutoffs {n : ℕ} [BorelSpace E]
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n)) (u₀ : E)
    (hφ : ContDiff ℝ ∞ φ)
    (hrank : ∀ t : PatchShell,
      Function.Injective (smoothPatchMixed (smoothPatchOutputGradient (patchOutputPullback φ))
        ((patchEuclideanOutput n).symm (v₀,t.1),u₀))) :
    ∃ (S : Finset PatchShell) (d : PatchShell → ℝ) (b : ∀ t : PatchShell, ContDiffBump (t : ℝ))
      (e : ℝ) (α : ContDiffBump u₀) (β : ContDiffBump v₀),
      0 < e ∧ (∀ t, 0 < d t) ∧ (∀ t ∈ S, e < d t) ∧
      α.rIn = e/4 ∧ α.rOut = e/2 ∧ β.rIn = e/4 ∧ β.rOut = e/2 ∧
      (∀ t, (b t).rIn = d t/8 ∧ (b t).rOut = d t/4) ∧
      (∀ τ ∈ PatchShell, 1 ≤ ∑ t ∈ S, (b t τ)^2) ∧
      ∀ t ∈ S, ∀ J : ℕ, ∃ C ≥ (0:ℝ),
        ∀ u ∈ closedBall u₀ e, ∀ v ∈ closedBall u₀ e, ∀ r ≥ (0:ℝ),
          ‖smoothPatchAdjointKernel
            (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
              {w | ∀ i : Fin n, w i ∈ Ioc (v₀ i-e) (v₀ i+e)}).prod
              (volume.restrict (Ioc (t.1-d t/2) (t.1+d t/2))))
            (smoothPatchOscillatoryAmplitude r φ (patchRankWindowAmplitude α β (b t))) (u,v)‖ ≤
            C*(1+r*dist u v)^(-(J:ℝ)) := by
  obtain ⟨S,d,b,e,α,β,he,_,hd,hed,hα₁,hα₂,hβ₁,hβ₂,hb,hcov,hK⟩ :=
    patchRankWindow_actualCutoffs_small φ v₀ u₀ hφ 1 zero_lt_one hrank
  exact ⟨S,d,b,e,α,β,he,hd,hed,hα₁,hα₂,hβ₁,hβ₂,hb,hcov,hK⟩

end Falconer

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Smoothness of the actual output differential field is a consequence of
joint smoothness, not an independent assumption. -/
theorem patchRankWindow_covector_smooth {n : ℕ}
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    ContDiff ℝ ∞ (fun v => fderiv ℝ (fun w => φ (w,v)) q) := by
  have he (v : E) : fderiv ℝ (fun w => φ (w,v)) q =
      (fderiv ℝ φ (q,v)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n) × ℝ) E) := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const (𝕜 := ℝ) v q)
    exact (((hφ.differentiable (by simp) (q,v)).hasFDerivAt).comp q h).fderiv
  simp_rw [he]
  exact (((hφ.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_const.prodMk contDiff_id)).clm_comp contDiff_const)

/-- The bundled genuine rank hypothesis at the Euclidean output anchor
implies exactly the coordinate rank used by actualCutoffs. -/
theorem patchRankWindow_coordinate_rank {n : ℕ}
    (φ : (EuclideanSpace ℝ (Fin n) × ℝ) × E → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (u : E) (q : EuclideanSpace ℝ (Fin n) × ℝ)
    (hrank : Function.Injective (fderiv ℝ (fun v => fderiv ℝ (fun w => φ (w,v)) q) u)) :
    Function.Injective (smoothPatchMixed (smoothPatchOutputGradient (patchOutputPullback φ))
      ((patchEuclideanOutput n).symm q,u)) := by
  apply patchOutput_mixed_rank
  · exact Filter.Eventually.of_forall fun v => hφ.differentiable (by simp) _
  · exact (patchRankWindow_covector_smooth φ hφ _).differentiable (by simp) u
  · have hh : ContDiffOn ℝ ∞ (smoothPatchOutputGradient (patchOutputPullback φ))
        (Set.univ : Set ((Fin (n+1) → ℝ) × E)) :=
      smoothPatch_outputGradient_smooth isOpen_univ (patchOutputPullback_smooth φ hφ).contDiffOn
    exact ((contDiffOn_univ.mp hh).differentiable (by simp)) _
  · simpa using hrank

end Falconer
