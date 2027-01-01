import Falconer.PhaseCoordinateInterface
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactness.Compact

/-! Compact subsets with a nonvanishing angular covector have a finite cover
by neighborhoods with one fixed signed direction and a uniform positive gap. -/

open Set Metric
open scoped Topology

namespace Falconer

variable {P V E I : Type*} [PseudoMetricSpace P] [PseudoMetricSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_offCap_basis_axis (b : Basis I ℝ E) {L : E →L[ℝ] ℝ}
    (hL : L ≠ 0) : ∃ i, L (b i) ≠ 0 := by
  by_contra! h
  apply hL
  have hz : L.toLinearMap = 0 := b.ext (fun i => h i)
  ext x
  simpa using DFunLike.congr_fun hz x

theorem offCap_signed_product_cover (L : P × V → E →L[ℝ] ℝ)
    (hL : Continuous L) (axis : I → E)
    {K : Set (P × V)} (hK : IsCompact K)
    (hNZ : ∀ z ∈ K, ∃ i, L z (axis i) ≠ 0) :
    ∃ (s : Finset K) (r : K → ℝ) (i : K → I) (sgn : K → ℝ) (c : ℝ),
      0 < c ∧ (∀ z ∈ s, 0 < r z ∧ (sgn z = 1 ∨ sgn z = -1)) ∧
      (∀ w ∈ K, ∃ z ∈ s, w.1 ∈ ball z.1.1 (r z / 2) ∧ w.2 ∈ ball z.1.2 (r z / 2)) ∧
      (∀ z ∈ s, ∀ p ∈ closedBall z.1.1 (r z), ∀ v ∈ closedBall z.1.2 (r z),
        c ≤ sgn z * L (p,v) (axis (i z))) := by
  classical
  choose i hi using fun z : K => hNZ z.1 z.2
  let sgn (z : K) : ℝ := if 0 < L z.1 (axis (i z)) then 1 else -1
  let g (z : K) (w : P × V) : ℝ := sgn z * L w (axis (i z))
  have hpos (z : K) : 0 < g z z.1 := by
    unfold g sgn
    split_ifs with h
    · simpa using h
    · rw [neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (hi z))
  have hg (z : K) : Continuous (g z) :=
    continuous_const.mul ((ContinuousLinearMap.apply ℝ ℝ (axis (i z))).continuous.comp hL)
  have hopen (z : K) : IsOpen {w | g z z.1 / 2 < g z w} :=
    isOpen_lt continuous_const (hg z)
  have hr0 (z : K) : ∃ R > (0 : ℝ), ball z.1 R ⊆ {w | g z z.1 / 2 < g z w} :=
    Metric.isOpen_iff.mp (hopen z) z.1 (by simpa using half_lt_self (hpos z))
  choose R hR hsub using hr0
  let r (z : K) := R z / 2
  have hb : K ⊆ ⋃ z : K, ball z.1 (r z / 2) := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w,hw⟩, mem_ball_self (half_pos (half_pos (hR _)))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun z : K => ball z.1 (r z / 2)) (fun _ => isOpen_ball) hb
  let d (z : K) := g z z.1 / 2
  let c : ℝ := (s.insertNone.inf' Finset.insertNone_nonempty) (fun j =>
    j.elim 1 d)
  refine ⟨s, r, i, sgn, c, ?_, ?_, ?_, ?_⟩
  · apply (Finset.lt_inf'_iff Finset.insertNone_nonempty).mpr
    intro j hj
    cases j with
    | none => norm_num
    | some z => exact half_pos (hpos z)
  · intro z hz
    exact ⟨half_pos (hR z), by unfold sgn; split_ifs <;> simp⟩
  · intro w hw
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hw)
    obtain ⟨hzin, hbz⟩ := mem_iUnion.mp hz
    change max (dist w.1 z.1.1) (dist w.2 z.1.2) < r z / 2 at hbz
    exact ⟨z,hzin,(max_lt_iff.mp hbz).1,(max_lt_iff.mp hbz).2⟩
  · intro z hz p hp v hv
    have hball : (p,v) ∈ ball z.1 (R z) :=
      (max_lt_iff.mpr ⟨lt_of_le_of_lt hp (half_lt_self (hR z)),
        lt_of_le_of_lt hv (half_lt_self (hR z))⟩)
    exact (Finset.inf'_le _ (Finset.some_mem_insertNone.mpr hz)).trans
      (le_of_lt (hsub z hball))

open scoped RealInnerProductSpace

/-- The center of a gnomonic chart loses no nonzero covector that annihilates
the radial direction, provided the transverse embedding spans the tangent. -/
theorem exists_offCap_tangent_axis {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (q : W) (hq : ‖q‖ = 1)
    (T : E →L[ℝ] W) (honto : ∀ v : W, ⟪q, v⟫ = 0 → ∃ u, T u = v)
    (b : Basis I ℝ E) (L : W →L[ℝ] ℝ) (h0 : L q = 0) (hL : L ≠ 0) :
    ∃ i, L (T (b i)) ≠ 0 := by
  refine exists_offCap_basis_axis b (L := L.comp T) ?_
  intro hz
  apply hL
  ext v
  let t := ⟪q, v⟫
  have ht : ⟪q, v - t • q⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq]
    change t - t * 1 ^ 2 = 0
    ring
  obtain ⟨u, hu⟩ := honto _ ht
  have hzero := DFunLike.congr_fun hz u
  change L (T u) = 0 at hzero
  rw [hu, map_sub, map_smul, h0, smul_zero, sub_zero] at hzero
  exact hzero


/-- An ambient nonzero radial-invariant differential produces a nonzero
ordinary one-dimensional derivative at the center of an angular chart. -/
theorem exists_offCap_gnomonic_derivative {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W]
    {A J : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (q : W) (hq : ‖q‖ = 1) (T : A →ₗᵢ[ℝ] W)
    (honto : ∀ v : W, ⟪q, v⟫ = 0 → ∃ u, T u = v)
    (b : Basis J ℝ A) {f : W → ℝ} (hf : DifferentiableAt ℝ f q)
    (h0 : fderiv ℝ f q q = 0) (hn : fderiv ℝ f q ≠ 0) :
    ∃ i d, d ≠ 0 ∧ HasDerivAt (fun t : ℝ => f (gnomonicChart q T (t • b i))) d 0 := by
  obtain ⟨i, hi⟩ := exists_offCap_tangent_axis q hq T.toContinuousLinearMap
    honto b (fderiv ℝ f q) h0 hn
  refine ⟨i, fderiv ℝ f q (T (b i)), hi, ?_⟩
  simpa only [InnerProductSpace.toDual_symm_apply] using
    hasDerivAt_phase_gnomonic_axis_gradient q T (b i) hf


end Falconer
