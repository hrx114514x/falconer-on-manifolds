import Falconer.ActualRetainedMixed
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual translated cubical lattice centres for the retained phase boxes.
The coordinate inequality and the count below follow from lattice spacing,
rather than a separate abstract coordinate-Lipschitz hypothesis. -/

namespace Falconer
open scoped InnerProductSpace
open Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {d : ℕ}

/-- A translate of the cubic lattice in a fixed orthonormal frame. -/
noncomputable def retainedGridCenter (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (h : ℝ) (z : Fin d → ℤ) : E :=
  o + h • b.repr.symm ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => (z i : ℝ)))

/-- Coordinate differences on the actual lattice are bounded by the physical
distance divided by the lattice spacing. -/
theorem retainedGridCenter_coordinate_le (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h) (z w : Fin d → ℤ) (i : Fin d) :
    ((|z i - w i| : ℤ) : ℝ) ≤
      h⁻¹ * dist (retainedGridCenter b o h z) (retainedGridCenter b o h w) := by
  have hrepr : b.repr (retainedGridCenter b o h z - retainedGridCenter b o h w) i =
      h * ((z i : ℝ) - (w i : ℝ)) := by
    simp [retainedGridCenter, map_sub, map_add, map_smul]
    ring
  have hc := abs_real_inner_le_norm (b i)
    (retainedGridCenter b o h z - retainedGridCenter b o h w)
  rw [b.norm_eq_one, one_mul, ← b.repr_apply_apply, hrepr,
    abs_mul, abs_of_pos hh, ← dist_eq_norm] at hc
  push_cast
  rw [inv_mul_eq_div, le_div_iff₀ hh]
  linarith

/-- Nonzero spacing makes the cubical indexing injective. -/
theorem retainedGridCenter_injective (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) {h : ℝ} (hh : 0 < h) :
    Function.Injective (retainedGridCenter b o h) := by
  intro z w heq
  funext i
  have hc := retainedGridCenter_coordinate_le b o hh z w i
  rw [heq, dist_self, mul_zero] at hc
  have hz : ((|z i - w i| : ℤ) : ℝ) = 0 := le_antisymm hc (by positivity)
  exact sub_eq_zero.mp (abs_eq_zero.mp (by exact_mod_cast hz))

/-- A labelled family of genuinely distinct physical centres on the lattice
automatically supplies both of the grid premises of
`actualRetained_degree_both_actual`. -/
theorem retainedGridCenter_witness {D : Type*}
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (point : D → E) (grid : D → Fin d → ℤ)
    (hp : Function.Injective point)
    (hcent : ∀ z, point z = retainedGridCenter b o h (grid z)) :
    Function.Injective grid ∧
      (∀ z w i, ((|grid z i - grid w i| : ℤ) : ℝ) ≤ h⁻¹ * dist (point z) (point w)) := by
  refine ⟨?_, ?_⟩
  · intro z w heq
    apply hp
    rw [hcent z, hcent w, heq]
  · intro z w i
    rw [hcent z, hcent w]
    exact retainedGridCenter_coordinate_le b o hh (grid z) (grid w) i

/-- For a finite collection of true lattice centres satisfying the actual
physical phase-box conditions, the inverse factor four gives the count
with radius 8τ/spacing, including arbitrary translated scalar centre. -/
theorem actualRetained_latticeBox_card
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (s : Finset (Fin d → ℤ)) (point : (Fin d → ℤ) → E)
    {ψ : ℝ × (E × E) → ℝ} {e a τ : ℝ} {q v : E} {k : ℕ}
    (hcent : ∀ z ∈ s, e • point z = retainedGridCenter b o h z)
    (hInv : ∀ z ∈ s, ∀ w ∈ s, dist (point z) (point w) ≤ 4 *
      dist (actualRetainedPair ψ (e,(q,point z))) (actualRetainedPair ψ (e,(q,point w))))
    (hscalar : ∀ z ∈ s, |e * ψ (e,(q,point z)) - a| ≤ τ)
    (hangular : ∀ z ∈ s, dist (e • retainedAngular ψ (e,(q,point z))) v ≤ τ)
    (hsize : h⁻¹ * (8 * τ) ≤ (k : ℝ)) :
    s.card ≤ (2*k+1)^d := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨w,hw⟩ := hs
    apply card_grid_box_le s (fun i => w i - (k : ℤ))
    intro z hz i
    have hd := actualRetainedPair_physical_box (hInv z hz w hw)
      (hscalar z hz) (hscalar w hw) (hangular z hz) (hangular w hw)
    rw [hcent z hz,hcent w hw] at hd
    have hc := (retainedGridCenter_coordinate_le b o hh z w i).trans
      ((mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hh.le)).trans hsize)
    have hi : |z i - w i| ≤ (k : ℤ) := by exact_mod_cast hc
    have hi' := abs_le.mp hi
    push_cast
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- The exact dyadic-scale order of the physical box count. A finite set of
retained grid labels needs no extra choice of an integer radius. -/
theorem actualRetained_latticeBox_card_real
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (s : Finset (Fin d → ℤ)) (point : (Fin d → ℤ) → E)
    {ψ : ℝ × (E × E) → ℝ} {e a τ : ℝ} {q v : E} (hτ : 0 ≤ τ)
    (hcent : ∀ z ∈ s, e • point z = retainedGridCenter b o h z)
    (hInv : ∀ z ∈ s, ∀ w ∈ s, dist (point z) (point w) ≤ 4 *
      dist (actualRetainedPair ψ (e,(q,point z))) (actualRetainedPair ψ (e,(q,point w))))
    (hscalar : ∀ z ∈ s, |e * ψ (e,(q,point z)) - a| ≤ τ)
    (hangular : ∀ z ∈ s, dist (e • retainedAngular ψ (e,(q,point z))) v ≤ τ) :
    (s.card : ℝ) ≤ (16 * (1 + h⁻¹ * τ))^d := by
  let k := ⌈h⁻¹ * (8 * τ)⌉₊
  have H := actualRetained_latticeBox_card b o hh s point (k := k)
    hcent hInv hscalar hangular (Nat.le_ceil _)
  have H' : (s.card : ℝ) ≤ (2 * (k : ℝ) + 1)^d := by exact_mod_cast H
  have hk : (k : ℝ) < h⁻¹ * (8 * τ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hbase : 2 * (k : ℝ) + 1 ≤ 16 * (1 + h⁻¹ * τ) := by linarith
  exact H'.trans (pow_le_pow_left₀ (by positivity) hbase _)

/-- One depth-a cube has at most 2^{d l} depth-(a+l) descendants,
using the exact integer dyadic parent map. This applies also to negative
grid positions by Euclidean division. -/
theorem retainedGrid_dyadic_parent_card (s : Finset (Fin d → ℤ))
    (u : Fin d → ℤ) (l : ℕ)
    (hparent : ∀ z ∈ s, ∀ i, z i / ((2 : ℤ)^l) = u i) :
    s.card ≤ (2^l)^d := by
  let n := (2 : ℤ)^l
  have hn : 0 < n := by dsimp [n]; positivity
  apply card_grid_box_le s (fun i => u i * n)
  intro z hz i
  have hdiv := hparent z hz i
  change z i / n = u i at hdiv
  have hnon := Int.emod_nonneg (z i) (ne_of_gt hn)
  have hlt := Int.emod_lt_of_pos (z i) hn
  have he := Int.emod_add_ediv (z i) n
  rw [hdiv, mul_comm n (u i)] at he
  have hcast : ((2^l : ℕ) : ℤ) = n := by push_cast; rfl
  rw [hcast]
  omega

/-- Children sharing an actual integer dyadic parent have physical diameter
at most the Euclidean diagonal of that parent's cube. -/
theorem retainedGrid_dyadic_parent_diameter
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (z w : Fin d → ℤ) (l : ℕ)
    (hparent : ∀ i, z i / ((2 : ℤ)^l) = w i / ((2 : ℤ)^l)) :
    dist (retainedGridCenter b o h z) (retainedGridCenter b o h w) ≤
      Real.sqrt d * (h * (2 : ℝ)^l) := by
  have hs (i : Fin d) : |((z i : ℝ) - (w i : ℝ))| ≤ (2 : ℝ)^l := by
    let n := (2 : ℤ)^l
    have hn : 0 < n := by dsimp [n]; positivity
    have hz := Int.emod_nonneg (z i) (ne_of_gt hn)
    have hw := Int.emod_nonneg (w i) (ne_of_gt hn)
    have hz' := Int.emod_lt_of_pos (z i) hn
    have hw' := Int.emod_lt_of_pos (w i) hn
    have h1 := Int.emod_add_ediv (z i) n
    have h2 := Int.emod_add_ediv (w i) n
    have hp := hparent i
    change z i / n = w i / n at hp
    rw [hp] at h1
    have H : |z i - w i| ≤ n := abs_le.mpr (by constructor <;> omega)
    have H' : ((|z i - w i| : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast H
    simpa [n] using H'
  let x := retainedGridCenter b o h z - retainedGridCenter b o h w
  have hcoord (i : Fin d) : ‖b.repr x i‖ ≤ h * (2 : ℝ)^l := by
    have heq : b.repr x i = h * ((z i : ℝ) - (w i : ℝ)) := by
      simp [x,retainedGridCenter,map_sub,map_add,map_smul]
      ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (hs i) hh.le
  rw [dist_eq_norm, ← b.repr.norm_map x, EuclideanSpace.norm_eq]
  have hsum : (∑ i, ‖b.repr x i‖ ^ 2) ≤ (d : ℝ) * (h * (2 : ℝ)^l)^2 := by
    calc
      _ ≤ ∑ _ : Fin d, (h * (2 : ℝ)^l)^2 :=
        Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) _)
      _ = _ := by simp
  apply (Real.sqrt_le_sqrt hsum).trans
  rw [Real.sqrt_mul (by positivity : 0 ≤ (d : ℝ)), Real.sqrt_sq (by positivity)]

end Falconer
