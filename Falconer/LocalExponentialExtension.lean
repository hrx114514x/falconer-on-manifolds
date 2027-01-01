import Falconer.CompactLocalInverse
import Falconer.CompactRayPath
import Falconer.AmbientNormalChart
import Falconer.ExponentialZoom
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! A smooth bounded-input extension of a local coordinate exponential.
The extension retains the zero section exactly, not just near the origin. -/

open Set Metric Filter
open scoped ContDiff Topology
namespace Falconer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [HasContDiffBump (V × V)]

/-- Contract the input into the outer ball while fixing the inner ball. -/
noncomputable def shrinkExpInput (b : ContDiffBump (0 : V × V)) (w : V × V) : V × V :=
  b w • w

theorem shrinkExpInput_mem (b : ContDiffBump (0 : V × V)) (w : V × V) :
    shrinkExpInput b w ∈ ball 0 b.rOut := by
  rw [mem_ball, dist_zero_right]
  by_cases h : ‖w‖ < b.rOut
  · rw [shrinkExpInput, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) b.le_one) h
  · have hz := b.zero_of_le_dist (x := w) (by simpa [dist_zero_right] using le_of_not_gt h)
    simp [shrinkExpInput, hz, b.rOut_pos]

theorem shrinkExpInput_eq (b : ContDiffBump (0 : V × V)) {w : V × V}
    (hw : w ∈ closedBall 0 b.rIn) : shrinkExpInput b w = w := by
  simp [shrinkExpInput, b.one_of_mem_closedBall hw]

omit [NormedSpace ℝ V] [HasContDiffBump (V × V)] in
theorem exists_expInput_bump {U : Set (V × V)} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ b : ContDiffBump (0 : V × V), ball 0 b.rOut ⊆ U := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  exact ⟨⟨R / 2, R, by linarith, by linarith⟩, hball⟩

/-- Subtract the shrunk base projection and restore the original base. -/
noncomputable def extendLocalExp (b : ContDiffBump (0 : V × V)) (E : V × V → V)
    (w : V × V) : V :=
  w.1 + E (shrinkExpInput b w) - (shrinkExpInput b w).1

theorem contDiff_extendLocalExp (b : ContDiffBump (0 : V × V)) {E : V × V → V}
    {U : Set (V × V)} (hE : ContDiffOn ℝ ∞ E U) (hU : ball 0 b.rOut ⊆ U) :
    ContDiff ℝ ∞ (extendLocalExp b E) := by
  have hρ : ContDiff ℝ ∞ (shrinkExpInput b) := b.contDiff.smul contDiff_id
  have hc : ContDiff ℝ ∞ (E ∘ shrinkExpInput b) := by
    rw [← contDiffOn_univ]
    exact hE.comp hρ.contDiffOn (fun w _ ↦ hU (shrinkExpInput_mem b w))
  exact (contDiff_fst.add hc).sub (contDiff_fst.comp hρ)

theorem extendLocalExp_agrees (b : ContDiffBump (0 : V × V)) (E : V × V → V)
    {w : V × V} (hw : w ∈ closedBall 0 b.rIn) : extendLocalExp b E w = E w := by
  simp [extendLocalExp, shrinkExpInput_eq b hw]

theorem extendLocalExp_zero (b : ContDiffBump (0 : V × V)) {E : V × V → V}
    (hE : ∀ x : V, (x, (0 : V)) ∈ ball 0 b.rOut → E (x, 0) = x) (x : V) :
    extendLocalExp b E (x, 0) = x := by
  have h : (b (x, 0) • x, (0 : V)) ∈ ball 0 b.rOut := by
    simpa [shrinkExpInput, Prod.smul_mk] using shrinkExpInput_mem b (x, 0)
  simp [extendLocalExp, shrinkExpInput, Prod.smul_mk, hE _ h]

theorem extendLocalExp_velocity_jet (b : ContDiffBump (0 : V × V)) {E : V × V → V}
    {v : V} (hE : HasDerivAt (fun r : ℝ ↦ E (0, r • v)) v 0) :
    HasDerivAt (fun r : ℝ ↦ extendLocalExp b E (0, r • v)) v 0 := by
  have hc : Continuous fun r : ℝ ↦ ((0 : V), r • v) :=
    continuous_const.prodMk (continuous_id.smul continuous_const)
  have hm : ∀ᶠ r : ℝ in nhds 0, ((0 : V), r • v) ∈ ball 0 b.rIn := by
    have h0 : ((0 : V), (0 : ℝ) • v) ∈ ball (0 : V × V) b.rIn := by
      simpa using (mem_ball_self b.rIn_pos : (0 : V × V) ∈ ball 0 b.rIn)
    exact hc.continuousAt.eventually (isOpen_ball.mem_nhds h0)
  exact hE.congr_of_eventuallyEq (hm.mono fun r hr ↦
    (extendLocalExp_agrees b E (ball_subset_closedBall hr)))

section Zoom

variable [ProperSpace V]

/-- The rescaled extension agrees exactly with the physical local exponential
when the signed physical input belongs to the agreement ball. -/
theorem smul_expZoom_extendLocalExp_eq (b : ContDiffBump (0 : V × V))
    {E : V × V → V} {U : Set (V × V)} (hE : ContDiffOn ℝ ∞ E U)
    (hU : ball 0 b.rOut ⊆ U)
    (hzero : ∀ x : V, (x, (0 : V)) ∈ ball 0 b.rOut → E (x, 0) = x)
    {z v : V} {ε : ℝ} (hε : (ε • z, ε • v) ∈ closedBall 0 b.rIn) :
    ε • expZoom (extendLocalExp b E) (z, v, ε) = E (ε • z, ε • v) := by
  rw [smul_expZoom_eq (contDiff_extendLocalExp b hE hU)
    (extendLocalExp_zero b hzero), extendLocalExp_agrees b E hε]

/-- The extension introduces no change to the flat model. -/
theorem expZoom_extendLocalExp_zero (b : ContDiffBump (0 : V × V))
    {E : V × V → V} (z v : V) (hv : HasDerivAt (fun r : ℝ ↦ E (0, r • v)) v 0) :
    expZoom (extendLocalExp b E) (z, v, 0) = z + v :=
  expZoom_zero z v (extendLocalExp_velocity_jet b hv)

omit [ProperSpace V] in
theorem compact_uniform_local_exp_ray (b : ContDiffBump (0 : V × V))
    {E : V × V → V} {U : Set (V × V)} (hE : ContDiffOn ℝ ∞ E U)
    (hU : ball 0 b.rOut ⊆ U)
    (hzero : ∀ x : V, (x, (0 : V)) ∈ ball 0 b.rOut → E (x, 0) = x)
    {K : Set (V × V)} (hK : IsCompact K) {s : ℝ} (hs : 0 < s) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ p ∈ K, ∀ θ ∈ Icc (0 : ℝ) 1,
      (e • p.1, (θ * e) • p.2) ∈ ball (0 : V × V) b.rIn ∧
      E (e • p.1, (θ * e) • p.2) ∈ ball (0 : V) s := by
  obtain ⟨δ,hδ,h⟩ := compact_uniform_physical_exp_ray
    (contDiff_extendLocalExp b hE hU).continuous (extendLocalExp_zero b hzero 0)
    hK b.rIn_pos hs
  refine ⟨δ,hδ,fun e he p hp θ hθ ↦ ?_⟩
  obtain ⟨hr, hy⟩ := h e he p hp θ hθ
  exact ⟨hr, (extendLocalExp_agrees b E (ball_subset_closedBall hr)) ▸ hy⟩

end Zoom

section Ambient

open scoped InnerProductSpace

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [ProperSpace W]
  [HasContDiffBump (W × W)]

/-- The moving-hyperplane chart built from the extension uses the given
local exponential at every physical input inside its agreement ball. -/
theorem smul_ambientNormalChart_local_exp
    (b : ContDiffBump (0 : W × W)) {E : W × W → W} {U : Set (W × W)}
    (hE : ContDiffOn ℝ ∞ E U) (hU : ball 0 b.rOut ⊆ U)
    (hzero : ∀ x : W, (x, (0 : W)) ∈ ball 0 b.rOut → E (x, 0) = x)
    (K : W → W →L[ℝ] W) (e : ℝ) (q u : W) :
    let a := radialNormalize q
    let p := ambientNormalFoot a u
    let t := ambientNormalTime a u
    let v := t • movingMetricNormal (K (e • p)) a
    (e • p, e • v) ∈ closedBall 0 b.rIn →
      e • ambientNormalChart (extendLocalExp b E) K ((e,q),u) = E (e • p, e • v) := by
  dsimp only
  intro h
  change _ • expZoom (extendLocalExp b E) _ = _
  exact smul_expZoom_extendLocalExp_eq b hE hU hzero h

omit [HasContDiffBump (W × W)] [ProperSpace W] in
noncomputable def normalRayInput (K : W → W →L[ℝ] W) (x : ℝ × (W × W)) : W × W :=
  let a := radialNormalize x.2.1
  let p := ambientNormalFoot a x.2.2
  let t := ambientNormalTime a x.2.2
  (p, t • movingMetricNormal (K (x.1 • p)) a)

omit [HasContDiffBump (W × W)] [ProperSpace W] in
theorem contDiffOn_normalRayInput {K : W → W →L[ℝ] W}
    {C : Set (ℝ × (W × W))} {A : Set W} (hK : ContDiffOn ℝ ∞ K A)
    (hq : ∀ x ∈ C, x.2.1 ≠ 0)
    (hfoot : ∀ x ∈ C, x.1 • ambientNormalFoot (radialNormalize x.2.1) x.2.2 ∈ A)
    (hpos : ∀ x ∈ C, let a := radialNormalize x.2.1
      0 < ⟪a,K (x.1 • ambientNormalFoot a x.2.2) a⟫_ℝ) :
    ContDiffOn ℝ ∞ (normalRayInput K) C := by
  have hqcd : ContDiffOn ℝ ∞ (fun x : ℝ × (W × W) ↦ x.2.1) C :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have hacd : ContDiffOn ℝ ∞ (fun x : ℝ × (W × W) ↦ radialNormalize x.2.1) C :=
    ((hqcd.norm ℝ hq).inv (fun x hx ↦ norm_ne_zero_iff.mpr (hq x hx))).smul hqcd
  have hucd : ContDiffOn ℝ ∞ (fun x : ℝ × (W × W) ↦ x.2.2) C :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have htcd : ContDiffOn ℝ ∞ (fun x : ℝ × (W × W) ↦
    ambientNormalTime (radialNormalize x.2.1) x.2.2) C := hucd.inner ℝ hacd
  have hpcd : ContDiffOn ℝ ∞ (fun x : ℝ × (W × W) ↦
    ambientNormalFoot (radialNormalize x.2.1) x.2.2) C := hucd.sub (htcd.smul hacd)
  exact hpcd.prodMk (htcd.smul (contDiffOn_movingMetricNormal
    (hK.comp (contDiff_fst.contDiffOn.smul hpcd) hfoot) hacd hpos))

/-- Uniform validity of the physical normal rays over a compact family of
directions and source vectors; the local exponential agrees at scale-back. -/
theorem compact_uniform_ambientNormalChart_local_exp
    (b : ContDiffBump (0 : W × W)) {E : W × W → W} {U : Set (W × W)}
    (hE : ContDiffOn ℝ ∞ E U) (hU : ball 0 b.rOut ⊆ U)
    (hzero : ∀ x : W, (x, (0 : W)) ∈ ball 0 b.rOut → E (x, 0) = x)
    {K : W → W →L[ℝ] W} {C : Set (W × W)} (hC : IsCompact C)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hc : ContinuousOn (normalRayInput K) (Icc (-r) r ×ˢ C)) :
    ∃ δ > 0, ∀ e : ℝ, |e| < δ → ∀ y ∈ C,
      let p := normalRayInput K (e,y)
      (∀ θ ∈ Icc (0 : ℝ) 1,
        (e • p.1, (θ * e) • p.2) ∈ ball (0 : W × W) b.rIn ∧
        E (e • p.1, (θ * e) • p.2) ∈ ball (0 : W) s) ∧
      e • ambientNormalChart (extendLocalExp b E) K ((e,y.1),y.2) =
        E (e • p.1, e • p.2) := by
  obtain ⟨δ,hδ,h⟩ := compact_uniform_local_exp_ray b hE hU hzero
    ((isCompact_Icc.prod hC).image_of_continuousOn hc) hs
  refine ⟨min δ r, lt_min hδ hr, fun e he y hy ↦ ?_⟩
  let p := normalRayInput K (e,y)
  change (∀ θ ∈ Icc (0 : ℝ) 1, _) ∧ _
  have hp : p ∈ normalRayInput K '' (Icc (-r) r ×ˢ C) :=
    ⟨(e,y), ⟨abs_le.mp (he.le.trans (min_le_right δ r)),hy⟩, rfl⟩
  have hpath := h e (he.trans_le (min_le_left δ r)) p hp
  refine ⟨hpath, ?_⟩
  have hend := (hpath 1 ⟨zero_le_one, le_rfl⟩).1
  rw [one_mul] at hend
  exact smul_ambientNormalChart_local_exp b hE hU hzero K e y.1 y.2
    (ball_subset_closedBall hend)

/-- The local exponential and inverse metric on a smooth collar yield
one inverse on a common target ball. The derivative-smallness condition is
derived from the identity flat model on the compact input collar. -/
theorem exists_ambientNormalChart_local_inverse [CompleteSpace W]
    (b : ContDiffBump (0 : W × W)) {E : W × W → W} {U : Set (W × W)}
    (hE : ContDiffOn ℝ ∞ E U) (hU : ball 0 b.rOut ⊆ U)
    (hzero : ∀ x : W, (x, (0 : W)) ∈ ball 0 b.rOut → E (x, 0) = x)
    (hvel : ∀ v : W, HasDerivAt (fun t : ℝ ↦ E (0,t • v)) v 0)
    {K : W → W →L[ℝ] W} {A : Set W} (hK : ContDiffOn ℝ ∞ K A)
    (hKid : K 0 = ContinuousLinearMap.id ℝ W)
    {D : Set ((ℝ × W) × W)} (hD : IsOpen D)
    (hq : ∀ w ∈ D, w.1.2 ≠ 0)
    (hfoot : ∀ w ∈ D, w.1.1 • ambientNormalFoot (radialNormalize w.1.2) w.2 ∈ A)
    (hpos : ∀ w ∈ D, let a := radialNormalize w.1.2
      0 < ⟪a,K (w.1.1 • ambientNormalFoot a w.2) a⟫_ℝ)
    {C O : Set W} (hC : IsCompact C) (hO : IsOpen O) (hOC : O ⊆ C)
    {r S : ℝ} (hr : 0 < r) (hS : 0 < S)
    (hc : ∀ e ∈ Icc (-r) r, ∀ q ∈ C, ∀ u ∈ closedBall (0 : W) S, ((e,q),u) ∈ D)
    (hnz : ∃ x : W, ‖x‖ ≠ 0) :
    ∃ δ > 0, ∃ g : (ℝ × W) × W → W,
      let P := Ioo (-δ) δ ×ˢ O
      let f := ambientNormalChart (extendLocalExp b E) K
      ContDiffOn ℝ ∞ g (P ×ˢ ball (0 : W) (S/4)) ∧
      (∀ p ∈ P, ∀ z ∈ ball (0 : W) (S/4), g (p,z) ∈ closedBall (0 : W) (S/2) ∧
        f (p,g (p,z)) = z) ∧
      (∀ p ∈ P, ∀ z ∈ ball (0 : W) (S/4), ∀ x ∈ ball (0 : W) S,
        f (p,x) = z → x = g (p,z)) := by
  let B : ℝ × (W × W) → (ℝ × W) × W := fun x ↦ ((x.1,x.2.1),x.2.2)
  have hB : ContDiff ℝ ∞ B := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hG := contDiff_extendLocalExp b hE hU
  have hv' := fun v ↦ extendLocalExp_velocity_jet b (hvel v)
  have hF := (contDiffOn_ambientNormalChart _ K hG hK hq hfoot hpos).comp
    hB.contDiffOn (fun _ hx ↦ hx)
  exact exists_compact_local_inverse _ (hD.preimage hB.continuous) hF hC hO hOC hr hS
    (fun x hx ↦ hc x.1 hx.1 x.2.1 hx.2.1 x.2.2 hx.2.2)
    (fun p hp ↦ ambientNormalChart_zero _ K hKid hv' p.1 p.2 (hq _ hp))
    (fun e q hp ↦ ambientNormalChart_at_origin _ K hG
      (extendLocalExp_zero b hzero) hv' e q (hq _ hp) hKid) hnz

end Ambient

end Falconer
