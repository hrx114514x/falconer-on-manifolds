import Falconer.CompactParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set MeasureTheory
open scoped ContDiff

namespace Falconer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth normalization of a phase difference without dividing by displacement. -/
noncomputable def normalizedSegmentPhase (D : E × E → E →L[ℝ] ℝ)
    (q y : E) (r : ℝ) (v : E) : ℝ :=
  ∫ t in (0:ℝ)..1, D (q,y + (t*r) • v) v

theorem phaseGap_eq_mul_normalizedSegmentPhase
    {φ : E × E → ℝ} {D : E × E → E →L[ℝ] ℝ}
    (q y : E) (r : ℝ) (v : E)
    (hD : ∀ t ∈ Icc (0:ℝ) 1,
      HasFDerivAt (fun x ↦ φ (q,x)) (D (q,y + (t*r) • v)) (y + (t*r) • v))
    (hc : ContinuousOn (fun t : ℝ ↦ D (q,y + (t*r) • v) v) (Icc 0 1)) :
    φ (q,y+r • v) - φ (q,y) = r * normalizedSegmentPhase D q y r v := by
  let f : ℝ → ℝ := fun t ↦ φ (q,y + (t*r) • v)
  have hcurve (t : ℝ) : HasDerivAt (fun u : ℝ ↦ y + (u*r) • v) (r • v) t := by
    simpa using (((hasDerivAt_id t).mul_const r).smul_const v).const_add y
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (r * D (q,y + (t*r) • v) v) t := by
    simpa only [map_smul, smul_eq_mul] using (hD t ht).comp_hasDerivAt t (hcurve t)
  have hs : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd t (by rwa [hs] at ht))
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc zero_le_one)
  simpa [f, normalizedSegmentPhase, intervalIntegral.integral_const_mul] using hi.symm

@[simp] theorem normalizedSegmentPhase_zero (D : E × E → E →L[ℝ] ℝ) (q y v : E) :
    normalizedSegmentPhase D q y 0 v = D (q,y) v := by
  simp [normalizedSegmentPhase, intervalIntegral.integral_const]

theorem normalizedSegmentPhase_neg_angular (D : E × E → E →L[ℝ] ℝ)
    (q y : E) (r : ℝ) (v : E)
    (h : ∀ t ∈ Icc (0:ℝ) 1, D (-q,y+(t*r) • v) = -D (q,y+(t*r) • v)) :
    normalizedSegmentPhase D (-q) y r v = -normalizedSegmentPhase D q y r v := by
  unfold normalizedSegmentPhase
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change D (-q,y+(t*r) • v) v = -(D (q,y+(t*r) • v) v)
  rw [h t ht]
  rfl

theorem normalizedSegmentPhase_constant_spatial
    (D : E × E → E →L[ℝ] ℝ) (q y : E) (r : ℝ) (v : E)
    (L : E →L[ℝ] ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, D (q,y+(t*r) • v) v = L v) :
    normalizedSegmentPhase D q y r v = L v := by
  calc
    _ = ∫ _t in (0:ℝ)..1, L v := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact h t (by rwa [uIcc_of_le zero_le_one] at ht)
    _ = L v := by simp [intervalIntegral.integral_const]


open Metric Filter Function
open scoped Manifold Topology

/-- A local integrand need only be smooth near the compact fiber, not
at arbitrary parameter or time values. -/
theorem contDiffAt_unitIntervalIntegral_of_contDiffOn
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [ProperSpace P]
    (n : ℕ) {f : P → ℝ → ℝ} {A : Set (P × ℝ)}
    (hA : IsOpen A) (hf : ContDiffOn ℝ n (Function.uncurry f) A) (p : P)
    (hp : ({p} ×ˢ Icc (0:ℝ) 1) ⊆ A) :
    ContDiffAt ℝ n (fun q ↦ ∫ t in (0:ℝ)..1, f q t) p := by
  let K : Set (P × ℝ) := {p} ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open hA hp
  have hmid : cthickening (ε/2) K ⊆ thickening ε K :=
    cthickening_subset_thickening' hε (by linarith) K
  obtain ⟨b,hb,_,hbs,hbone⟩ :=
    exists_msmooth_support_eq_eq_one_iff (𝓘(ℝ, P × ℝ))
      isOpen_thickening isClosed_cthickening hmid
  let g (q : P) (t : ℝ) := b (q,t) * f q t
  have hg : ContDiff ℝ n (uncurry g) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ A
    · exact (contDiffAt_infty.mp hb.contDiff.contDiffAt n).mul
        (hf.contDiffAt (hA.mem_nhds hx))
    · have hx' : x ∈ (cthickening ε K)ᶜ := fun h ↦ hx (hsub h)
      have hev := isClosed_cthickening.isOpen_compl.mem_nhds hx'
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hev] with z hz
      have hbz : b z = 0 := by
        by_contra h
        exact hz (thickening_subset_cthickening _ _ (hbs ▸ h))
      change b z * f z.1 z.2 = 0
      simp [hbz]
  have hi := contDiff_compactIntegral (ν := volume) (S := Icc (0:ℝ) 1) isCompact_Icc n hg
  have hi' : ContDiff ℝ n (fun q ↦ ∫ t in (0:ℝ)..1, g q t) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc] using hi
  apply hi'.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds p (half_pos hε)] with q hq
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
  have hdist : dist (q,t) (p,t) < ε/2 := by simpa [Prod.dist_eq,dist_self,hε] using hq
  have hmem : (q,t) ∈ cthickening (ε/2) K :=
    thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨(p,t), ⟨by simp,ht'⟩,hdist⟩)
  simp [g,(hbone _).mp hmem]


/-- Joint regularity of the normalized gap on any open collar that
contains the phase arguments along the full input segment. -/
theorem contDiffAt_normalizedSegmentPhase
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ProperSpace V]
    (n : ℕ) {D : V × V → V →L[ℝ] ℝ} {U : Set (V × V)}
    (hU : IsOpen U) (hD : ContDiffOn ℝ n D U)
    (q y v : V) (r : ℝ)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, (q,y + (t*r) • v) ∈ U) :
    ContDiffAt ℝ n (fun p : (V × V) × (ℝ × V) ↦
      normalizedSegmentPhase D p.1.1 p.1.2 p.2.1 p.2.2) ((q,y),(r,v)) := by
  let S (z : ((V × V) × (ℝ × V)) × ℝ) := (z.1.1.1,z.1.1.2 + (z.2*z.1.2.1) • z.1.2.2)
  have hd : ContDiff ℝ n S := (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
    ((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).add
      ((contDiff_snd.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).smul
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))))
  exact contDiffAt_unitIntervalIntegral_of_contDiffOn
    (f := fun p t ↦ D (S (p,t)) p.2.2) n (hU.preimage hd.continuous)
    ((hD.comp hd.contDiffOn (fun _ h ↦ h)).clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffOn))
    ((q,y),(r,v)) (by rintro ⟨p,t⟩ ⟨rfl,ht⟩; exact hs t ht)


noncomputable def spatialPhaseDifferential (φ : E × E → ℝ) (p : E × E) :
    E →L[ℝ] ℝ :=
  (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ E E)

theorem contDiffOn_spatialPhaseDifferential {φ : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (spatialPhaseDifferential φ) U :=
  ((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip
    (ContinuousLinearMap.inr ℝ E E)).contDiff.comp_contDiffOn
    (hφ.fderiv_of_isOpen hU (by simp))

theorem phaseGap_eq_mul_normalizedSegmentPhase_of_contDiffOn
    {φ : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (q y v : E) (r : ℝ)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, (q,y + (t*r) • v) ∈ U) :
    φ (q,y+r • v) - φ (q,y) =
      r * normalizedSegmentPhase (spatialPhaseDifferential φ) q y r v := by
  apply phaseGap_eq_mul_normalizedSegmentPhase
  · intro t ht
    have hφ' := (hφ.contDiffAt (hU.mem_nhds (hs t ht))).differentiableAt (by simp)
    exact hφ'.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right q (y + (t*r) • v))
  · have hpath : Continuous (fun t : ℝ ↦ (q,y + (t*r) • v)) :=
      continuous_const.prodMk (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
    exact ((contDiffOn_spatialPhaseDifferential hU hφ).continuousOn.comp hpath.continuousOn hs).clm_apply
      continuousOn_const


/-- A uniform comparison of the directional integrand with a flat
reference yields the same comparison of the normalized phase. -/
theorem normalizedSegmentPhase_sub_le
    (D : E × E → E →L[ℝ] ℝ) (q y : E) (r : ℝ) (v : E) (a ε : ℝ)
    (hc : ContinuousOn (fun t : ℝ ↦ D (q,y + (t*r) • v) v) (Icc 0 1))
    (he : ∀ t ∈ Icc (0:ℝ) 1, |D (q,y + (t*r) • v) v - a| ≤ ε) :
    |normalizedSegmentPhase D q y r v - a| ≤ ε := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (f := fun t ↦ D (q,y + (t*r) • v) v - a)
    (C := ε) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact (Real.norm_eq_abs _).trans_le (he t (Ioc_subset_Icc_self ht)))
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const] at hi
  simpa [normalizedSegmentPhase, Real.norm_eq_abs, intervalIntegral.integral_const] using hi


theorem contDiffAt_normalizedSegmentPhase_of_smooth_phase
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ProperSpace V]
    {φ : V × V → ℝ} {U : Set (V × V)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (q y v : V) (r : ℝ)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, (q,y + (t*r) • v) ∈ U) :
    ContDiffAt ℝ ∞ (fun p : (V × V) × (ℝ × V) ↦
      normalizedSegmentPhase (spatialPhaseDifferential φ) p.1.1 p.1.2 p.2.1 p.2.2)
      ((q,y),(r,v)) := by
  exact contDiffAt_infty.mpr fun n ↦ contDiffAt_normalizedSegmentPhase n hU
    (contDiffOn_infty.mp (contDiffOn_spatialPhaseDifferential hU hφ) n) q y v r hs

end Falconer
