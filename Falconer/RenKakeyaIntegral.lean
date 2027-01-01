import Falconer.RenKakeyaCube
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Ren's finite weighted Kakeya count: the cell-volume lower bound is
proved from actual incidence and disjoint Euclidean cubes. The deep
multilinear Kakeya estimate remains a separate explicit hypothesis. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical

variable {d m j : ℕ} {ι : Type} [Fintype ι]

/-- The Euclidean wedge length in its Gram determinant form. -/
def renKakeyaWedge (w : Fin m → RenKakeyaSpace d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin m => ⟪w i,w j⟫)))

theorem renKakeyaWedge_fin (w : Fin m → RenKakeyaSpace d) :
    renKakeyaWedge w < ⊤ := ENNReal.ofReal_lt_top

/-- A tagged tuple from the actual specified families, not all tubes
that might happen to meet a spatial point. -/
def renKakeyaTuples (T : Fin m → Finset ι) : Finset (Fin m → ι) :=
  Finset.univ.filter (fun f => ∀ i, f i ∈ T i)

theorem mem_renKakeyaTuples (T : Fin m → Finset ι) (f : Fin m → ι) :
    f ∈ renKakeyaTuples T ↔ ∀ i, f i ∈ T i := by simp [renKakeyaTuples]

def renKakeyaTupleTube (a w : ι → RenKakeyaSpace d) (r : ℝ)
    (f : Fin m → ι) : Set (RenKakeyaSpace d) :=
  ⋂ i, renAnchorTube (w (f i)) (a (f i)) r

theorem renKakeyaTupleTube_measurable (a w : ι → RenKakeyaSpace d) (r : ℝ)
    (f : Fin m → ι) : MeasurableSet (renKakeyaTupleTube a w r f) :=
  MeasurableSet.iInter fun i => renAnchorTube_measurable _ _ _

def renKakeyaSum (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace d) (r : ℝ)
    (x : RenKakeyaSpace d) : ℝ≥0∞ :=
  ∑ f ∈ renKakeyaTuples T, (renKakeyaTupleTube a w r f).indicator
    (fun _ => renKakeyaWedge (fun i => w (f i))) x

def renKakeyaExponent (m : ℕ) : ℝ := 1/((m:ℝ)-1)

def renKakeyaExpression (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace d) (r : ℝ)
    (x : RenKakeyaSpace d) : ℝ≥0∞ :=
  (renKakeyaSum T a w r x)^(renKakeyaExponent m)

theorem renKakeyaExponent_pos (hm : 2 ≤ m) : 0 < renKakeyaExponent m := by
  unfold renKakeyaExponent
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  exact one_div_pos.mpr (by linarith)

theorem renKakeyaExpression_measurable (T : Fin m → Finset ι)
    (a w : ι → RenKakeyaSpace d) (r : ℝ) :
    Measurable (renKakeyaExpression T a w r) := by
  have hs : Measurable (renKakeyaSum T a w r) :=
    Finset.measurable_sum _ fun f _ => measurable_const.indicator (renKakeyaTupleTube_measurable a w r f)
  exact ENNReal.continuous_rpow_const.measurable.comp hs

/-- One witnessed tuple suffices for a pointwise wedge-weight lower
bound; no compatible choice across the spatial cubes is needed. -/
theorem renKakeyaExpression_witness (T : Fin m → Finset ι)
    (a w : ι → RenKakeyaSpace d) (r : ℝ) (hm : 2 ≤ m)
    (x : RenKakeyaSpace d) (Δ : ℝ≥0∞) (f : Fin m → ι)
    (hf : ∀ i, f i ∈ T i) (hx : ∀ i, x ∈ renAnchorTube (w (f i)) (a (f i)) r)
    (hΔ : Δ ≤ renKakeyaWedge (fun i => w (f i))) :
    Δ^(renKakeyaExponent m) ≤ renKakeyaExpression T a w r x := by
  apply ENNReal.rpow_le_rpow _ (renKakeyaExponent_pos hm).le
  have hsum := Finset.single_le_sum
    (f:=fun f => (renKakeyaTupleTube a w r f).indicator
      (fun _ => renKakeyaWedge (fun i => w (f i))) x)
    (fun _ _ => bot_le) ((mem_renKakeyaTuples T f).mpr hf)
  have hxs : x ∈ renKakeyaTupleTube a w r f := mem_iInter.mpr hx
  change (renKakeyaTupleTube a w r f).indicator (fun _ => renKakeyaWedge (fun i => w (f i))) x ≤ renKakeyaSum T a w r x at hsum
  rw [Set.indicator_of_mem hxs] at hsum
  exact hΔ.trans hsum

namespace FrostmanCube

/-- Every witnessed occupied cube is in the enlarged multilinear
expression's superlevel set. Integrating the disjoint union gives
the exact δ^d factor, with no counting assumption on the measure. -/
theorem renKakeyaIntegral_lower (C : FrostmanCube d)
    (P : Finset (GridLeaf d j))
    (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace d)
    (hw : ∀ t, ‖w t‖ = 1) (hm : 2 ≤ m)
    (r : ℝ) (Δ : ℝ≥0∞)
    (hhit : ∀ p ∈ P, ∃ f : Fin m → ι,
      (∀ i, f i ∈ T i) ∧
      (∀ i, (C.renKakeyaCube p ∩ renAnchorTube (w (f i)) (a (f i)) r).Nonempty) ∧
      Δ ≤ renKakeyaWedge (fun i => w (f i))) :
    (P.card:ℝ≥0∞)*ENNReal.ofReal (C.side/2^j)^d * Δ^(renKakeyaExponent m) ≤
      ∫⁻ x, renKakeyaExpression T a w (r+Real.sqrt d*(C.side/2^j)) x := by
  let U := ⋃ p ∈ P, C.renKakeyaCube p
  have hU : MeasurableSet U := P.measurableSet_biUnion fun p _ => C.renKakeyaCube_measurable p
  have hbound : ∀ x ∈ U, Δ^(renKakeyaExponent m) ≤
      renKakeyaExpression T a w (r+Real.sqrt d*(C.side/2^j)) x := by
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
    obtain ⟨f,hf,hfhit,hΔ⟩ := hhit p hp
    exact renKakeyaExpression_witness T a w _ hm x Δ f hf
      (fun i => C.renKakeyaCube_tube_widen p _ _ r (hw _) (hfhit i) hxp) hΔ
  calc
    _ = Δ^(renKakeyaExponent m) * volume U := by
      rw [renKakeyaCube_union_volume]; ring
    _ = ∫⁻ x, U.indicator (fun _ => Δ^(renKakeyaExponent m)) x :=
      (lintegral_indicator_const hU _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        exact hbound x hx
      · rw [Set.indicator_of_not_mem hx]
        exact bot_le

end FrostmanCube

/-- Wedge-weighted multilinear Kakeya upper bound at arbitrary physical
radius. This is a separate hypothesis, not obtained by the preceding
finite-cell argument. -/
def renCarberyValdimarssonBound (d m : ℕ) (K : ℝ≥0∞) : Prop :=
  ∀ (ι : Type) [Fintype ι], ∀ (T : Fin m → Finset ι)
    (a w : ι → RenKakeyaSpace d), (∀ t, ‖w t‖ = 1) →
      ∀ r : ℝ, 0 < r →
      (∫⁻ x, renKakeyaExpression T a w r x) ≤
        K*ENNReal.ofReal r^d*∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent m)

namespace FrostmanCube

/-- Cancellation of the actual physical δ^d in the lower and upper
bound. The original tube radius is Lδ, so the widened-radius factor
is only the fixed dimensional constant (L+√d)^d. -/
theorem renKakeya_count_of_CV (C : FrostmanCube d)
    (P : Finset (GridLeaf d j))
    (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace d)
    (hw : ∀ t, ‖w t‖ = 1) (hm : 2 ≤ m) (L : ℝ) (hL : 0 < L)
    (Δ K : ℝ≥0∞) (hCV : renCarberyValdimarssonBound d m K)
    (hhit : ∀ p ∈ P, ∃ f : Fin m → ι,
      (∀ i, f i ∈ T i) ∧
      (∀ i, (C.renKakeyaCube p ∩
        renAnchorTube (w (f i)) (a (f i)) (L*(C.side/2^j))).Nonempty) ∧
      Δ ≤ renKakeyaWedge (fun i => w (f i))) :
    (P.card:ℝ≥0∞) * Δ^(renKakeyaExponent m) ≤
      K*ENNReal.ofReal (L+Real.sqrt d)^d*∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent m) := by
  let δ := C.side/2^j
  have hδ : 0 < δ := div_pos C.pos (by positivity)
  have hL' : 0 < L+Real.sqrt d := add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)
  have hlow := C.renKakeyaIntegral_lower P T a w hw hm (L*δ) Δ hhit
  have hu := hCV ι T a w hw (L*δ+Real.sqrt d*δ) (by positivity)
  have h := hlow.trans hu
  rw [show L*δ+Real.sqrt d*δ = (L+Real.sqrt d)*δ by ring,
    ENNReal.ofReal_mul hL'.le, mul_pow] at h
  have hp0 : ENNReal.ofReal δ^d ≠ 0 := pow_ne_zero _ ((ENNReal.ofReal_pos.mpr hδ).ne')
  have hpf : ENNReal.ofReal δ^d ≠ ⊤ := by
    rw [← ENNReal.ofReal_pow hδ.le]; exact ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_left hp0 hpf).mp
  convert h using 1 <;> ring

end FrostmanCube
end
end Falconer
