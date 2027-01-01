import Falconer.ActualZoomJets
import Falconer.FiberGradientJets
import Falconer.PhaseCoordinateInterface

/-! Uniform actual scalar-angular phase coordinates on compact spatial
balls. The pair uses the angular covector of the very same zoomed phase,
rather than an independently supplied approximate phase map. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The angular Riesz covector, using the angular fiber of the phase. -/
noncomputable def retainedAngular (ψ : ℝ × (E × E) → ℝ)
    (w : ℝ × (E × E)) : E :=
  fiberGradient (fun p : (ℝ × E) × E ↦ ψ (p.1.1,(p.2,p.1.2)))
    ((w.1,w.2.2),w.2.1)

noncomputable def actualRetainedPair (ψ : ℝ × (E × E) → ℝ)
    (w : ℝ × (E × E)) : ℝ × E :=
  (ψ w, retainedAngular ψ w)

theorem retainedAngular_eq_slice {ψ : ℝ × (E × E) → ℝ}
    {w : ℝ × (E × E)} (h : DifferentiableAt ℝ ψ w) :
    retainedAngular ψ w = (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun q ↦ ψ (w.1,(q,w.2.2))) w.2.1) := by
  apply fiberGradient_eq_slice
  have hL : Differentiable ℝ (fun p : (ℝ × E) × E ↦ (p.1.1,(p.2,p.1.2))) :=
    (differentiable_fst.comp differentiable_fst).prodMk
      (differentiable_snd.prodMk (differentiable_snd.comp differentiable_fst))
  exact h.comp _ (hL _)

theorem contDiffOn_actualRetainedPair {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContDiffOn ℝ ∞ (actualRetainedPair ψ) U := by
  let L : (ℝ × E) × E → ℝ × (E × E) := fun p ↦ (p.1.1,(p.2,p.1.2))
  let R : ℝ × (E × E) → (ℝ × E) × E := fun w ↦ ((w.1,w.2.2),w.2.1)
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have hR : ContDiff ℝ ∞ R := (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).prodMk
    (contDiff_fst.comp contDiff_snd)
  have hg := contDiffOn_fiberGradient (hU.preimage hL.continuous)
    (hψ.comp hL.contDiffOn (fun _ h ↦ h))
  exact hψ.prodMk (hg.comp hR.contDiffOn (fun _ h ↦ h))

/-- At zoom zero the actual pair is exactly the flat projection pair,
for every unit angular pole and every spatial point of the open phase domain. -/
theorem actualRetainedPair_flat {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p) ∈ U → ψ (0,p) = ⟪p.2,radialNormalize p.1⟫_ℝ)
    {q z : E} (hm : ((0:ℝ),(q,z)) ∈ U) (hq : ‖q‖ = 1) :
    actualRetainedPair ψ (0,(q,z)) = flatPhaseMap q z := by
  have he : (fun v : E ↦ ψ (0,(v,z))) =ᶠ[𝓝 q]
      (fun v : E ↦ ⟪z,radialNormalize v⟫_ℝ) := by
    have hc : Continuous (fun v : E ↦ ((0:ℝ),(v,z))) :=
      continuous_const.prodMk (continuous_id.prodMk continuous_const)
    filter_upwards [hc.continuousAt.eventually_mem (hU.mem_nhds hm)] with v hv
    exact hflat (v,z) hv
  unfold actualRetainedPair
  rw [retainedAngular_eq_slice ((hψ.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp))]
  rw [he.fderiv_eq, hflat _ hm]
  exact flat_phase_pair_eq q hq z

/-- Uniform differential closeness of the true scalar-angular pair
on a compact collar. -/
theorem actualRetainedPair_derivative_close {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p) ∈ U → ψ (0,p) = ⟪p.2,radialNormalize p.1⟫_ℝ)
    {K : Set (E × E)} (hK : IsCompact K) (hu : ∀ p ∈ K, ‖p.1‖ = 1)
    {r : ℝ} (hr : 0 < r) (hcollar : Icc (-r) r ×ˢ K ⊆ U) :
    ∃ ε > (0:ℝ), ε ≤ r ∧ ∀ e, |e| < ε → ∀ p ∈ K,
      DifferentiableAt ℝ (fun z ↦ actualRetainedPair ψ (e,(p.1,z))) p.2 ∧
      ‖fderiv ℝ (fun z ↦ actualRetainedPair ψ (e,(p.1,z))) p.2 -
          flatPhaseMap p.1‖ ≤ (1/4:ℝ) := by
  let F := actualRetainedPair ψ
  have hF := contDiffOn_actualRetainedPair hU hψ
  let J := (ContinuousLinearMap.inr ℝ ℝ (E × E)).comp (ContinuousLinearMap.inr ℝ E E)
  let D := (ContinuousLinearMap.compL ℝ E (ℝ × (E × E)) (ℝ × E)).flip J
  have hD : ContinuousOn (fun w ↦ D (fderiv ℝ F w)) U :=
    D.continuous.comp_continuousOn (hF.continuousOn_fderiv_of_isOpen hU (by simp))
  have hder (e : ℝ) (p : E × E) (hm : (e,p) ∈ U) :
      HasFDerivAt (fun z ↦ F (e,(p.1,z))) (D (fderiv ℝ F (e,p))) p.2 := by
    have hi := (hasFDerivAt_prodMk_right (𝕜 := ℝ) e p).comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact ((hF.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp p.2 hi
  obtain ⟨ε,hε,H⟩ := compact_uniform_parameter_zero_on_collar hK hr (hD.mono hcollar)
    (by norm_num : (0:ℝ) < 1/4)
  refine ⟨min ε r,lt_min hε hr,min_le_right _ _,?_⟩
  intro e he p hp
  have h0 : ((0:ℝ),p) ∈ U := hcollar ⟨⟨neg_nonpos.mpr hr.le,hr.le⟩,hp⟩
  have heU : (e,p) ∈ U := hcollar ⟨abs_le.mp (he.le.trans (min_le_right _ _)),hp⟩
  have hf : (fun z ↦ F (0,(p.1,z))) =ᶠ[𝓝 p.2] flatPhaseMap p.1 := by
    have hc : Continuous (fun z : E ↦ ((0:ℝ),(p.1,z))) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    filter_upwards [hc.continuousAt.eventually_mem (hU.mem_nhds h0)] with z hz
    exact actualRetainedPair_flat hU hψ hflat hz (hu p hp)
  have h0d := (hder 0 p h0).fderiv
  rw [hf.fderiv_eq, (flatPhaseMap p.1).hasFDerivAt.fderiv] at h0d
  have hh := H e (he.trans_le (min_le_left _ _)) p hp
  rw [dist_eq_norm, ← (hder e p heU).fderiv, ← h0d] at hh
  exact ⟨(hder e p heU).differentiableAt, hh.le⟩

/-- The actual scalar-angular phase box has uniform inverse diameter
on every convex spatial set in the compact collar. -/
theorem actualRetainedPair_inverse_on_parent {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p) ∈ U → ψ (0,p) = ⟪p.2,radialNormalize p.1⟫_ℝ)
    {C S : Set E} (hC : IsCompact C) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hu : ∀ q ∈ C, ‖q‖ = 1)
    {r : ℝ} (hr : 0 < r) (hcollar : Icc (-r) r ×ˢ (C ×ˢ S) ⊆ U) :
    ∃ ε > (0:ℝ), ∀ e, |e| < ε → ∀ q ∈ C, ∀ x ∈ S, ∀ y ∈ S,
      dist x y ≤ 4 * dist (actualRetainedPair ψ (e,(q,x))) (actualRetainedPair ψ (e,(q,y))) := by
  obtain ⟨ε,hε,_,H⟩ := actualRetainedPair_derivative_close hU hψ hflat
    (hC.prod hS) (fun p hp ↦ hu p.1 hp.1) hr hcollar
  refine ⟨ε,hε,fun e he q hq x hx y hy ↦ ?_⟩
  let f := fun z : E ↦ actualRetainedPair ψ (e,(q,z))
  exact dist_le_four_mul_dist_of_phase_derivative_close q (hu q hq) hcS
    (F := f) (DF := fderiv ℝ f)
    (fun z hz ↦ ((H e he (q,z) ⟨hq,hz⟩).1.hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ (H e he (q,z) ⟨hq,hz⟩).2) hx hy

/-- The scaled angular entry really is the Riesz representative of
the unnormalized physical signed phase derivative. Equality of physical
and scaled phases on an angular neighborhood suffices. -/
theorem actualRetainedPair_physical_angular
    {ψ : ℝ × (E × E) → ℝ} {φ : E → ℝ} {e : ℝ} {q x : E}
    (hψ : DifferentiableAt ℝ ψ (e,(q,x)))
    (hφ : φ =ᶠ[𝓝 q] (fun v ↦ e • ψ (e,(v,x)))) :
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ q) =
      e • retainedAngular ψ (e,(q,x)) := by
  have hL : Differentiable ℝ (fun v : E ↦ (e,(v,x))) :=
    (differentiable_const e).prodMk (differentiable_id.prodMk (differentiable_const x))
  have hD := (hψ.comp q (hL q)).hasFDerivAt.const_smul e
  have hD' : fderiv ℝ (fun v ↦ e • ψ (e,(v,x))) q =
      e • fderiv ℝ (fun v ↦ ψ (e,(v,x))) q := hD.fderiv
  rw [hφ.fderiv_eq, hD', retainedAngular_eq_slice hψ, map_smul]

/-- A zoomed actual phase pair has the same inverse Lipschitz factor
in physical coordinates: both phase and angular derivative carry the
same signed zoom. -/
theorem actualRetainedPair_physical_inverse
    {ψ : ℝ × (E × E) → ℝ} {e : ℝ} {q x y : E}
    (h : dist x y ≤ 4 * dist (actualRetainedPair ψ (e,(q,x)))
      (actualRetainedPair ψ (e,(q,y)))) :
    dist (e • x) (e • y) ≤ 4 * dist
      (e • actualRetainedPair ψ (e,(q,x)))
      (e • actualRetainedPair ψ (e,(q,y))) := by
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs] at *
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg e)
  linarith [show |e| * (4 * ‖actualRetainedPair ψ (e,(q,x)) -
    actualRetainedPair ψ (e,(q,y))‖) = 4 * (|e| * ‖actualRetainedPair ψ (e,(q,x)) -
    actualRetainedPair ψ (e,(q,y))‖) by ring]

/-- The retained scalar and angular constraints give a physical
phase-box diameter without any assumption that its shifted center
lies in the image of the phase map. -/
theorem actualRetainedPair_physical_box
    {ψ : ℝ × (E × E) → ℝ} {e a τ : ℝ} {q x y b : E}
    (h : dist x y ≤ 4 * dist (actualRetainedPair ψ (e,(q,x)))
      (actualRetainedPair ψ (e,(q,y))))
    (hxφ : |e * ψ (e,(q,x)) - a| ≤ τ)
    (hyφ : |e * ψ (e,(q,y)) - a| ≤ τ)
    (hxB : dist (e • retainedAngular ψ (e,(q,x))) b ≤ τ)
    (hyB : dist (e • retainedAngular ψ (e,(q,y))) b ≤ τ) :
    dist (e • x) (e • y) ≤ 8 * τ := by
  let fx := e • actualRetainedPair ψ (e,(q,x))
  let fy := e • actualRetainedPair ψ (e,(q,y))
  have hx : dist fx (a,b) ≤ τ := by
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨by simpa [fx,actualRetainedPair,Real.dist_eq,smul_eq_mul] using hxφ,
      by simpa [fx,actualRetainedPair] using hxB⟩
  have hy : dist fy (a,b) ≤ τ := by
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨by simpa [fy,actualRetainedPair,Real.dist_eq,smul_eq_mul] using hyφ,
      by simpa [fy,actualRetainedPair] using hyB⟩
  have ht := dist_triangle fx (a,b) fy
  rw [dist_comm (a,b) fy] at ht
  have hb := actualRetainedPair_physical_inverse h
  change dist (e • x) (e • y) ≤ 4 * dist fx fy at hb
  linarith

/-- Apply the compact phase-box estimate to a genuine normalized metric
phase furnished by the signed geodesic construction. -/
theorem exists_actual_metricPhase_retainedPair_inverse
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O K D : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C)
    (hK : IsCompact K) (hKO : K ⊆ O) (hu : ∀ q ∈ K, ‖q‖ = 1)
    {S : ℝ} (hS : 0 < S) (hnz : ∃ x : E, ‖x‖ ≠ 0)
    (hD : IsCompact D) (hconv : Convex ℝ D) (hDB : D ⊆ ball (0:E) (S/4)) :
    ∃ δ > (0:ℝ), ∃ Ψ : ℝ × (E × E) → ℝ,
      ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ ball (0:E) (S/4))) ∧
      (∀ p ∈ O ×ˢ ball (0:E) (S/4), Ψ (0,p) = ⟪p.2,radialNormalize p.1⟫_ℝ) ∧
      (∀ e, |e| < δ → ∀ q ∈ K, ∀ x ∈ D, ∀ y ∈ D,
        dist x y ≤ 4 * dist (actualRetainedPair Ψ (e,(q,x)))
          (actualRetainedPair Ψ (e,(q,y)))) := by
  obtain ⟨a,ha,Ψ,hΨ,hflat,_,_⟩ :=
    exists_actual_metricPhase_zoom_jets hU hG hp hsym h0 hG0 hC hC₀ hO hOC hS hnz
  let V := Ioo (-a) a ×ˢ (O ×ˢ ball (0:E) (S/4))
  have hV : IsOpen V := isOpen_Ioo.prod (hO.prod isOpen_ball)
  have hcoll : Icc (-(a/2)) (a/2) ×ˢ (K ×ˢ D) ⊆ V := by
    intro w hw
    exact ⟨⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩,hKO hw.2.1,hDB hw.2.2⟩
  obtain ⟨b,hb,H⟩ := actualRetainedPair_inverse_on_parent hV hΨ
    (fun p hp ↦ hflat p hp.2) hK hD hconv hu (half_pos ha) hcoll
  refine ⟨min a b,lt_min ha hb,Ψ,hΨ.mono ?_,hflat,?_⟩
  · intro w hw
    exact ⟨⟨(neg_le_neg (min_le_left a b)).trans_lt hw.1.1,
      hw.1.2.trans_le (min_le_left a b)⟩,hw.2⟩
  · exact fun e he ↦ H e (he.trans_le (min_le_right a b))

end Falconer
