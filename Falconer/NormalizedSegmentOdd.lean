import Falconer.ZoomSegmentJets

open Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Angular sign reversal commutes with normalization, even at zero
displacement. Oddness is needed only near the segment, not globally. -/
theorem normalizedSegmentPhase_opposite_poles
    {φ : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (q q' y v : E) (r : ℝ)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (q, y + (t*r) • v) ∈ U)
    (hns : ∀ t ∈ Icc (0 : ℝ) 1, (q', y + (t*r) • v) ∈ U)
    (hodd : ∀ x, (q,x) ∈ U → (q',x) ∈ U → φ (q',x) = -φ (q,x)) :
    normalizedSegmentPhase (spatialPhaseDifferential φ) q' y r v =
      -normalizedSegmentPhase (spatialPhaseDifferential φ) q y r v := by
  unfold normalizedSegmentPhase
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let x := y + (t*r) • v
  have hd (a : E) (ha : (a,x) ∈ U) :
      HasFDerivAt (fun z ↦ φ (a,z)) (spatialPhaseDifferential φ (a,x)) x := by
    exact ((hφ.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right a x)
  have hloc : (fun z ↦ φ (q',z)) =ᶠ[𝓝 x] (fun z ↦ -φ (q,z)) := by
    have hp : Continuous (fun z : E ↦ (q,z)) := continuous_const.prodMk continuous_id
    have hn : Continuous (fun z : E ↦ (q',z)) := continuous_const.prodMk continuous_id
    filter_upwards [(hU.preimage hp).mem_nhds (hs t ht),
      (hU.preimage hn).mem_nhds (hns t ht)] with z hz hnz
    exact hodd z hz hnz
  have he := hloc.fderiv_eq (𝕜 := ℝ)
  rw [(hd q' (hns t ht)).fderiv, (hd q (hs t ht)).neg.fderiv] at he
  change spatialPhaseDifferential φ (q',x) v = -spatialPhaseDifferential φ (q,x) v
  rw [he, ContinuousLinearMap.neg_apply]

/-- The sign symmetry of the actual zoom family descends to its
displacement-normalized segment without excluding the collision parameter. -/
theorem zoomSegmentPhase_neg_pole {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ e s : ℝ} {q : E}
    (hO : IsOpen O) (hB : IsOpen B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (ho : ∀ x ∈ B, Ψ (e,(-q,x)) = -Ψ (e,(q,x)))
    (he : e ∈ Ioo (-δ) δ) (hq : q ∈ O) (hnq : -q ∈ O)
    {y v : E} (hs : ∀ t ∈ Icc (0 : ℝ) 1, y+(t*s) • v ∈ B) :
    zoomSegmentPhase Ψ (e,((-q,y),(s,v))) =
      -(zoomSegmentPhase Ψ (e,((q,y),(s,v)))) := by
  let L : (ℝ × E) × (ℝ × E) → ℝ × (E × E) := fun p ↦ (p.1.1,p.1.2,p.2.2)
  have hL : ContDiff ℝ ∞ L := (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))
  unfold zoomSegmentPhase
  apply normalizedSegmentPhase_opposite_poles
    ((((isOpen_Ioo (a := -δ) (b := δ)).prod (hO.prod hB)).preimage hL.continuous))
    (hΨ.comp hL.contDiffOn (fun _ h ↦ h)) (e,q) (e,-q) (0,y) (0,v) s
  · intro t ht
    exact ⟨he,hq,hs t ht⟩
  · intro t ht
    exact ⟨he,hnq,hs t ht⟩
  · intro x hx _
    exact ho x.2 hx.2.2

omit [NormedSpace ℝ E] in
/-- A maximum of an odd angular function over a sign-symmetric set gives
a minimum at the antipode and controls the absolute value everywhere. -/
theorem min_and_abs_le_of_odd_max {f : E → ℝ} {S : Set E} {q : E}
    (hq : q ∈ S) (hS : ∀ x ∈ S, -x ∈ S)
    (ho : ∀ x ∈ S, f (-x) = -f x)
    (hm : ∀ x ∈ S, f x ≤ f q) :
    -q ∈ S ∧ ∀ x ∈ S, f (-q) ≤ f x ∧ |f x| ≤ f q := by
  refine ⟨hS q hq, fun x hx ↦ ?_⟩
  have hn := hm (-x) (hS x hx)
  rw [ho x hx] at hn
  exact ⟨by rw [ho q hq]; linarith, abs_le.mpr ⟨by linarith, hm x hx⟩⟩

/-- A C⁰ error below ρ²/4 forces any preferred point of the unit
sphere into the positive cap, without using any derivative information. -/
theorem norm_sub_lt_of_linear_preferred
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {q θ : V} {ε ρ : ℝ}
    (hq : ‖q‖ = 1) (hθ : ‖θ‖ = 1) (hρ : 0 < ρ)
    (hε : 4 * ε < ρ ^ 2)
    (hflat : ∀ u, ‖u‖ = 1 → |f u - ⟪u,θ⟫_ℝ| ≤ ε)
    (hprefer : f θ ≤ f q) :
    ‖q - θ‖ < ρ := by
  have ha := (abs_le.mp (hflat θ hθ)).1
  rw [real_inner_self_eq_norm_sq, hθ] at ha
  have hb := (abs_le.mp (hflat q hq)).2
  have hc : ‖q - θ‖ ^ 2 = 2 - 2 * ⟪q,θ⟫_ℝ := by
    rw [norm_sub_sq_real, hq, hθ]
    ring
  by_contra! hn
  have hd := pow_le_pow_left₀ hρ.le hn 2
  nlinarith

end Falconer
