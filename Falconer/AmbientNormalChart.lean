import Falconer.AnnularPhaseGradient
import Falconer.ExponentialZoom
import Falconer.MovingMetricNormal

/-! A fixed ambient fiber models all moving hyperplanes. The direction
parameter is normalized; signed times of either sign use the same chart. -/

namespace Falconer

open scoped InnerProductSpace ContDiff Topology
open Set

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def ambientNormalTime (a u : V) : ℝ := ⟪u,a⟫_ℝ

noncomputable def ambientNormalFoot (a u : V) : V :=
  u - ambientNormalTime a u • a

theorem ambientNormalFoot_orthogonal (a u : V) (ha : ‖a‖ = 1) :
    ⟪a,ambientNormalFoot a u⟫_ℝ = 0 := by
  rw [ambientNormalFoot, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ha, ambientNormalTime, real_inner_comm u a]
  ring

theorem ambientNormalFoot_add_time (a u : V) :
    ambientNormalFoot a u + ambientNormalTime a u • a = u := by
  exact sub_add_cancel _ _

theorem ambientNormalTime_neg (a u : V) : ambientNormalTime (-a) u = -ambientNormalTime a u := by
  simp [ambientNormalTime]

theorem ambientNormalFoot_neg (a u : V) : ambientNormalFoot (-a) u = ambientNormalFoot a u := by
  simp [ambientNormalFoot, ambientNormalTime_neg]

theorem norm_radialNormalize_of_ne_zero (q : V) (hq : q ≠ 0) : ‖radialNormalize q‖ = 1 := by
  rw [radialNormalize, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)

theorem radialNormalize_neg_eq (q : V) : radialNormalize (-q) = -radialNormalize q := by
  simp [radialNormalize]

variable [ProperSpace V]
/-- The scaled signed exponential map in one fixed ambient source. -/
noncomputable def ambientNormalChart (E : V × V → V) (K : V → V →L[ℝ] V)
    (w : (ℝ × V) × V) : V :=
  let a := radialNormalize w.1.2
  let p := ambientNormalFoot a w.2
  let t := ambientNormalTime a w.2
  expZoom E (p, t • movingMetricNormal (K (w.1.1 • p)) a, w.1.1)

/-- At scale zero the entire map is the identity, at every direction
in the annulus, not merely at a preferred pole. -/
theorem ambientNormalChart_zero (E : V × V → V) (K : V → V →L[ℝ] V)
    (hK : K 0 = ContinuousLinearMap.id ℝ V)
    (hvel : ∀ v, HasDerivAt (fun r : ℝ => E (0,r • v)) v 0)
    (q u : V) (hq : q ≠ 0) : ambientNormalChart E K ((0,q),u) = u := by
  change expZoom E (ambientNormalFoot (radialNormalize q) u,
    ambientNormalTime (radialNormalize q) u •
      movingMetricNormal (K ((0 : ℝ) • ambientNormalFoot (radialNormalize q) u)) (radialNormalize q), 0) = u
  rw [zero_smul, hK, movingMetricNormal_id _ (norm_radialNormalize_of_ne_zero q hq),
    expZoom_zero _ _ (hvel _), ambientNormalFoot_add_time]

omit [ProperSpace V] in
theorem ambientNormalChart_neg_direction (E : V × V → V) (K : V → V →L[ℝ] V)
    (e : ℝ) (q u : V) :
    ambientNormalChart E K ((e,-q),u) = ambientNormalChart E K ((e,q),u) := by
  simp [ambientNormalChart, radialNormalize_neg_eq, ambientNormalFoot_neg, ambientNormalTime_neg]

/-- Scaling back gives the chosen exponential on the actual foot and
normal velocity, with no unsigned time or absolute value inserted. -/
theorem smul_ambientNormalChart_eq (E : V × V → V) (K : V → V →L[ℝ] V)
    (hE : ContDiff ℝ ∞ E) (hzero : ∀ z, E (z,0) = z)
    (e : ℝ) (q u : V) :
    let a := radialNormalize q
    let p := ambientNormalFoot a u
    let t := ambientNormalTime a u
    e • ambientNormalChart E K ((e,q),u) =
      E (e • p, e • (t • movingMetricNormal (K (e • p)) a)) := by
  exact smul_expZoom_eq hE hzero _ _ _

/-- The ambient coordinate formula is smooth on any domain where the
coordinate metric normal is defined and its quadratic form positive. -/
theorem contDiffOn_ambientNormalChart (E : V × V → V) (K : V → V →L[ℝ] V)
    (hE : ContDiff ℝ ∞ E) {U : Set ((ℝ × V) × V)} {A : Set V}
    (hK : ContDiffOn ℝ ∞ K A)
    (hq : ∀ w ∈ U, w.1.2 ≠ 0)
    (hfoot : ∀ w ∈ U, w.1.1 • ambientNormalFoot (radialNormalize w.1.2) w.2 ∈ A)
    (hpos : ∀ w ∈ U,
      let a := radialNormalize w.1.2
      0 < ⟪a,K (w.1.1 • ambientNormalFoot a w.2) a⟫_ℝ) :
    ContDiffOn ℝ ∞ (ambientNormalChart E K) U := by
  have hqcd : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × V => w.1.2) U :=
    (contDiff_snd.comp contDiff_fst).contDiffOn
  have hacd : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × V => radialNormalize w.1.2) U :=
    ((hqcd.norm ℝ hq).inv (fun w hw => norm_ne_zero_iff.mpr (hq w hw))).smul hqcd
  have hucd : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × V => w.2) U := contDiff_snd.contDiffOn
  have hecd : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × V => w.1.1) U :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have htcd : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × V =>
      ambientNormalTime (radialNormalize w.1.2) w.2) U := hucd.inner ℝ hacd
  have hpcd : ContDiffOn ℝ ∞ (fun w : (ℝ × V) × V =>
      ambientNormalFoot (radialNormalize w.1.2) w.2) U := hucd.sub (htcd.smul hacd)
  have hKcd := hK.comp (hecd.smul hpcd) hfoot
  have hncd := contDiffOn_movingMetricNormal hKcd hacd hpos
  exact (contDiff_expZoom hE).comp_contDiffOn (hpcd.prodMk ((htcd.smul hncd).prodMk hecd))

/-- The chart keeps the origin fixed at all scales. This is the center
condition for the common quantitative inverse. -/
theorem ambientNormalChart_at_origin (E : V × V → V) (K : V → V →L[ℝ] V)
    (hE : ContDiff ℝ ∞ E) (hzero : ∀ z, E (z,0) = z)
    (hvel : ∀ v, HasDerivAt (fun r : ℝ => E (0,r • v)) v 0)
    (e : ℝ) (q : V) (hq : q ≠ 0) (hK : K 0 = ContinuousLinearMap.id ℝ V) :
    ambientNormalChart E K ((e,q),0) = 0 := by
  rcases eq_or_ne e 0 with rfl | he
  · exact ambientNormalChart_zero E K hK hvel q 0 hq
  · have h := smul_ambientNormalChart_eq E K hE hzero e q 0
    have hs : e • ambientNormalChart E K ((e,q),0) = 0 := by
      have hz : E (0,0) = 0 := hzero 0
      simpa only [ambientNormalFoot, ambientNormalTime, inner_zero_left, zero_smul, sub_zero,
        smul_zero, hz] using h
    exact (smul_eq_zero.mp hs).resolve_left he

/-- Read the signed time from an ambient inverse; no moving frame is
needed. This is the exact scalar phase used by the geometric interface. -/
noncomputable def ambientInversePhase (g : (ℝ × V) × V → V)
    (w : ℝ × (V × V)) : ℝ :=
  ambientNormalTime (radialNormalize w.2.1) (g ((w.1,w.2.1),w.2.2))

theorem ambientInversePhase_flat (E : V × V → V) (K : V → V →L[ℝ] V)
    (hK : K 0 = ContinuousLinearMap.id ℝ V)
    (hvel : ∀ v, HasDerivAt (fun r : ℝ => E (0,r • v)) v 0)
    (g : (ℝ × V) × V → V) (q z : V) (hq : q ≠ 0)
    (hinv : ambientNormalChart E K ((0,q),g ((0,q),z)) = z) :
    ambientInversePhase g (0,q,z) = ⟪z,radialNormalize q⟫_ℝ := by
  rw [ambientNormalChart_zero E K hK hvel _ _ hq] at hinv
  simpa only [ambientInversePhase, ambientNormalTime] using
    congrArg (fun u => ⟪u,radialNormalize q⟫_ℝ) hinv

omit [ProperSpace V] in
theorem ambientInversePhase_neg_direction_of_same_inverse
    (g : (ℝ × V) × V → V) (e : ℝ) (q z : V)
    (h : g ((e,-q),z) = g ((e,q),z)) :
    ambientInversePhase g (e,-q,z) = -ambientInversePhase g (e,q,z) := by
  simp only [ambientInversePhase, radialNormalize_neg_eq, h, ambientNormalTime_neg]

omit [ProperSpace V] in
/-- The signed phase is jointly smooth on the re-associated inverse
domain when that inverse is smooth and the directions are nonzero. -/
theorem contDiffOn_ambientInversePhase
    (g : (ℝ × V) × V → V) {U : Set ((ℝ × V) × V)}
    (hg : ContDiffOn ℝ ∞ g U) {S : Set (ℝ × (V × V))}
    (hmap : MapsTo (fun w : ℝ × (V × V) => ((w.1,w.2.1),w.2.2)) S U)
    (hq : ∀ w ∈ S, w.2.1 ≠ 0) :
    ContDiffOn ℝ ∞ (ambientInversePhase g) S := by
  have ha : ContDiff ℝ ∞ (fun w : ℝ × (V × V) => w.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hb : ContDiff ℝ ∞ (fun w : ℝ × (V × V) => w.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hmapcd : ContDiff ℝ ∞ (fun w : ℝ × (V × V) => ((w.1,w.2.1),w.2.2)) :=
    (contDiff_fst.prodMk ha).prodMk hb
  have hn : ContDiffOn ℝ ∞ (fun w : ℝ × (V × V) => radialNormalize w.2.1) S :=
    ((ha.contDiffOn.norm ℝ hq).inv
      (fun w hw => norm_ne_zero_iff.mpr (hq w hw))).smul ha.contDiffOn
  exact (hg.comp hmapcd.contDiffOn hmap).inner ℝ hn

end Falconer
