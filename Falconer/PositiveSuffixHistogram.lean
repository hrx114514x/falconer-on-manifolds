import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite positive suffix histograms. Fine-bin energies are combined inside
each coarse group before using bounded overlap between coarse groups. The
per-product energy input and the coarse mass-square input remain explicit. -/

namespace Falconer

open scoped BigOperators
open Classical
noncomputable section

variable {I G J : Type*}

/-- Cross energy controlled by two local collision bounds with the same
constant. This is the Cauchy–Schwarz step behind the histogram triangle
inequality. -/
theorem suffix_hist_cross_le {bins : Finset J} (f g : J → ℝ)
    {K m n : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hf : ∑ j ∈ bins, (f j)^2 ≤ K * m^2)
    (hg : ∑ j ∈ bins, (g j)^2 ≤ K * n^2) :
    ∑ j ∈ bins, f j * g j ≤ K * m * n := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq bins f g
  have hsq : (∑ j ∈ bins, f j * g j)^2 ≤ (K * m * n)^2 := by
    calc
      _ ≤ (∑ j ∈ bins, (f j)^2) * (∑ j ∈ bins, (g j)^2) := hc
      _ ≤ (K * m^2) * (K * n^2) :=
        mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hK (sq_nonneg _))
      _ = _ := by ring
  have hp : 0 ≤ K * m * n := mul_nonneg (mul_nonneg hK hm) hn
  by_contra! h
  have hz := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (hp.trans_lt h) hp)
  nlinarith

/-- Summing all retained endpoint products within a group does not incur
the number of products: only the square of their summed masses is paid. -/
theorem suffix_hist_group_energy {bins : Finset J} {s : Finset I}
    (h : I → J → ℝ) (mass : I → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ i ∈ s, 0 ≤ mass i)
    (hlocal : ∀ i ∈ s, ∑ j ∈ bins, (h i j)^2 ≤ K * (mass i)^2) :
    ∑ j ∈ bins, (∑ i ∈ s, h i j)^2 ≤ K * (∑ i ∈ s, mass i)^2 := by
  calc
    _ = ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ bins, h i j * h k j := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ i ∈ s, ∑ k ∈ s, K * mass i * mass k :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
        suffix_hist_cross_le (h i) (h k) hK (hm i hi) (hm k hk) (hlocal i hi) (hlocal k hk)
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      ring

/-- The bounded number of nonzero coarse-group contributions at each
fine bin suffices; the total number of coarse groups does not appear. -/
theorem suffix_hist_overlap_energy [DecidableEq G]
    {bins : Finset J} {groups : Finset G} (h : G → J → ℝ) (D : ℕ)
    (hoverlap : ∀ j ∈ bins, (groups.filter (fun g => h g j ≠ 0)).card ≤ D) :
    ∑ j ∈ bins, (∑ g ∈ groups, h g j)^2 ≤
      (D : ℝ) * ∑ g ∈ groups, ∑ j ∈ bins, (h g j)^2 := by
  classical
  calc
    _ ≤ ∑ j ∈ bins, (D : ℝ) * ∑ g ∈ groups, (h g j)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      let t := groups.filter (fun g => h g j ≠ 0)
      have hsum : (∑ g ∈ t, h g j) = ∑ g ∈ groups, h g j := by
        dsimp [t]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro g hg
        split_ifs with hne
        · exact hne.symm
        · rfl
      rw [← hsum]
      have hc := Finset.sum_mul_sq_le_sq_mul_sq t (fun g => h g j) (fun _ => (1 : ℝ))
      have hcs : (∑ g ∈ t, h g j)^2 ≤ (t.card : ℝ) * ∑ g ∈ t, (h g j)^2 := by
        simpa [mul_comm] using hc
      apply hcs.trans
      apply mul_le_mul
      · exact_mod_cast hoverlap j hj
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · positivity
    _ = _ := by
      simp only [← Finset.mul_sum]
      rw [Finset.sum_comm]

/-- The grouping estimate applied to the full list of restricted products,
once each group has the requisite collision constant. -/
theorem suffix_hist_grouped_energy [DecidableEq G]
    {bins : Finset J} {groups : Finset G} (members : G → Finset I)
    (h : I → J → ℝ) (mass : I → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ g ∈ groups, ∀ i ∈ members g, 0 ≤ mass i)
    (hlocal : ∀ g ∈ groups, ∀ i ∈ members g,
      ∑ j ∈ bins, (h i j)^2 ≤ K * (mass i)^2)
    (D : ℕ) (hoverlap : ∀ j ∈ bins,
      (groups.filter (fun g => (∑ i ∈ members g, h i j) ≠ 0)).card ≤ D) :
    ∑ j ∈ bins, (∑ g ∈ groups, ∑ i ∈ members g, h i j)^2 ≤
      (D : ℝ) * K * ∑ g ∈ groups, (∑ i ∈ members g, mass i)^2 := by
  classical
  calc
    _ ≤ (D : ℝ) * ∑ g ∈ groups, ∑ j ∈ bins, (∑ i ∈ members g, h i j)^2 :=
      suffix_hist_overlap_energy (fun g j => ∑ i ∈ members g, h i j) D hoverlap
    _ ≤ (D : ℝ) * ∑ g ∈ groups, K * (∑ i ∈ members g, mass i)^2 := by
      gcongr
      exact suffix_hist_group_energy h mass hK (hm _ ‹_›) (hlocal _ ‹_›)
    _ = _ := by
      simp only [Finset.mul_sum, mul_assoc]

/-- Exact dyadic suffix cancellation when the suffix scale is intermediate
between the parent and target scales. No approximate power estimate. -/
theorem suffix_hist_dyadic_cancel (a p t : ℕ) (hap : a ≤ p) (hpt : p ≤ t)
    (M : ℝ) (hM : M ≠ 0) :
    (2 : ℝ)^(t-a) * (M^4)⁻¹ * ((2 : ℝ)^(t-p))⁻¹ *
      (M^4 * ((2 : ℝ)^(p-a))⁻¹) = 1 := by
  have hsplit : t-a = (t-p)+(p-a) := by omega
  rw [hsplit, pow_add]
  field_simp
  ring

/-- Normalized suffix energy after the local collision and coarse
mass-square estimate. The fourth power of parent mass and the two dyadic
gains are exactly canceled. -/
theorem suffix_hist_normalized_bound (a p t : ℕ)
    (hap : a ≤ p) (hpt : p ≤ t) (M E C D R : ℝ) (hM : 0 < M)
    (hE : E ≤ D * C * R * ((2 : ℝ)^(t-p))⁻¹ *
      (M^4 * ((2 : ℝ)^(p-a))⁻¹)) :
    (2 : ℝ)^(t-a) * (M^4)⁻¹ * E ≤ D * C * R := by
  calc
    _ ≤ (2 : ℝ)^(t-a) * (M^4)⁻¹ *
      (D * C * R * ((2 : ℝ)^(t-p))⁻¹ *
       (M^4 * ((2 : ℝ)^(p-a))⁻¹)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = D * C * R * ((2 : ℝ)^(t-a) * (M^4)⁻¹ *
      ((2 : ℝ)^(t-p))⁻¹ * (M^4 * ((2 : ℝ)^(p-a))⁻¹)) := by ring
    _ = _ := by rw [suffix_hist_dyadic_cancel a p t hap hpt M hM.ne', mul_one]

/-- Atomic fine-bin mass, where an atom may itself be an endpoint pair. -/
def suffixAtomHist [DecidableEq J] (s : Finset I) (bin : I → J)
    (w : I → ℝ) (j : J) : ℝ :=
  ∑ i ∈ s, if bin i = j then w i else 0

theorem suffixAtomHist_nonneg [DecidableEq J] (s : Finset I) (bin : I → J)
    (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (j : J) :
    0 ≤ suffixAtomHist s bin w j := by
  unfold suffixAtomHist
  apply Finset.sum_nonneg
  intro i hi
  split_ifs
  · exact hw i hi
  · rfl

/-- If every atom is assigned a fine bin in the given list, no mass is
lost by the histogram process. -/
theorem suffixAtomHist_mass [DecidableEq J] (s : Finset I) (bins : Finset J)
    (bin : I → J) (w : I → ℝ)
    (hbin : ∀ i ∈ s, bin i ∈ bins) :
    ∑ j ∈ bins, suffixAtomHist s bin w j = ∑ i ∈ s, w i := by
  unfold suffixAtomHist
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (bin i)]
  · simp
  · intro b hb hne
    simp [Ne.symm hne]
  · exact fun hx => False.elim (hx (hbin i hi))

/-- The exact energy of a fine histogram is the weighted collision mass
over pairs of atoms. This is an identity, not an analytic bound. -/
theorem suffixAtomHist_collision [DecidableEq J] (s : Finset I) (bins : Finset J)
    (bin : I → J) (w : I → ℝ)
    (hbin : ∀ i ∈ s, bin i ∈ bins) :
    ∑ j ∈ bins, (suffixAtomHist s bin w j)^2 =
      ∑ i ∈ s, ∑ k ∈ s, if bin i = bin k then w i * w k else 0 := by
  unfold suffixAtomHist
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_eq_single (bin i)]
  · by_cases he : bin i = bin k
    · simp [he, mul_comm]
    · simp [he, Ne.symm he]
  · intro b hb hne
    simp [Ne.symm hne]
  · exact fun hx => False.elim (hx (hbin i hi))

variable {X Y : Type*}

/-- Use full restricted endpoint masses, not only those atom pairs which
provided the retention witness. -/
def suffixEndpointHist [DecidableEq J] (A : Finset X) (B : Finset Y)
    (bin : X × Y → J) (u : X → ℝ) (v : Y → ℝ) : J → ℝ :=
  suffixAtomHist (A ×ˢ B) bin (fun q => u q.1 * v q.2)

theorem suffixEndpointHist_full_mass [DecidableEq J]
    (A : Finset X) (B : Finset Y) (bins : Finset J) (bin : X × Y → J)
    (u : X → ℝ) (v : Y → ℝ)
    (hbin : ∀ x ∈ A, ∀ y ∈ B, bin (x,y) ∈ bins) :
    ∑ j ∈ bins, suffixEndpointHist A B bin u v j =
      (∑ x ∈ A, u x) * (∑ y ∈ B, v y) := by
  unfold suffixEndpointHist
  rw [suffixAtomHist_mass]
  · rw [Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  · intro q hq
    exact hbin q.1 (Finset.mem_product.mp hq).1 q.2 (Finset.mem_product.mp hq).2

/-- A genuine nonzero histogram bin has an atom in that bin. -/
theorem suffixAtomHist_nonzero_has_atom [DecidableEq J] (s : Finset I)
    (bin : I → J) (w : I → ℝ) (j : J)
    (hj : suffixAtomHist s bin w j ≠ 0) : ∃ i ∈ s, bin i = j := by
  by_contra! h
  apply hj
  unfold suffixAtomHist
  exact Finset.sum_eq_zero fun i hi => if_neg (h i hi)

/-- Nearby real coarse coordinates have nearby integer floor bins,
including negative coordinates and boundary points. -/
theorem suffix_floor_interval {x y : ℝ} (r : ℕ) (h : |x-y| ≤ (r : ℝ)) :
    (⌊y⌋ : ℤ) - (r : ℤ) ≤ ⌊x⌋ ∧
      (⌊x⌋ : ℤ) ≤ ⌊y⌋ + (r : ℤ) := by
  have hxlo := Int.floor_le x
  have hxhi := Int.lt_floor_add_one x
  have hylo := Int.floor_le y
  have hyhi := Int.lt_floor_add_one y
  have hh := abs_le.mp h
  have hlo : ((⌊y⌋ : ℤ) : ℝ) - (r : ℝ) < ((⌊x⌋ : ℤ) : ℝ) + 1 := by linarith [hh.1]
  have hhi : ((⌊x⌋ : ℤ) : ℝ) < ((⌊y⌋ : ℤ) : ℝ) + (r : ℝ) + 1 := by linarith [hh.2]
  have hl : (⌊y⌋ : ℤ) - (r : ℤ) < ⌊x⌋ + 1 := by exact_mod_cast hlo
  have hu : (⌊x⌋ : ℤ) < ⌊y⌋ + (r : ℤ) + 1 := by exact_mod_cast hhi
  omega

/-- A finite collection of integer coarse bins within radius r of a
given fine-bin representative has at most 2r+1 members. -/
theorem suffix_interval_overlap (groups : Finset ℤ) (h : ℤ → ℝ)
    (center : ℤ) (r : ℕ)
    (hs : ∀ g ∈ groups, h g ≠ 0 → center - (r : ℤ) ≤ g ∧
      g ≤ center + (r : ℤ)) :
    (groups.filter fun g => h g ≠ 0).card ≤ 2*r+1 := by
  have hsub : groups.filter (fun g => h g ≠ 0) ⊆
      Finset.Icc (center - (r : ℤ)) (center + (r : ℤ)) := by
    intro g hg
    exact Finset.mem_Icc.mpr (hs g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2)
  apply (Finset.card_le_card hsub).trans
  rw [Int.card_Icc]
  omega

/-- Explicit constant overlap from coarse center-distance proximity:
the coordinates have already been scaled by the coarse bin width. -/
theorem suffix_scaled_center_overlap (groups : Finset ℤ) (h : ℤ → ℝ)
    (fineCoord : ℝ) (coarseCoord : ℤ → ℝ) (r : ℕ)
    (hgroup : ∀ g ∈ groups, ⌊coarseCoord g⌋ = g)
    (hnear : ∀ g ∈ groups, h g ≠ 0 → |coarseCoord g - fineCoord| ≤ (r : ℝ)) :
    (groups.filter fun g => h g ≠ 0).card ≤ 2*r+1 := by
  apply suffix_interval_overlap groups h ⌊fineCoord⌋ r
  intro g hg hne
  simpa [hgroup g hg] using suffix_floor_interval r (hnear g hg hne)

/-- Countably many fine bins (indeed any index type with summable
square energies): the finite grouping theorem implies both convergence
and the global energy bound. -/
theorem suffix_hist_grouped_tsum [DecidableEq G]
    {groups : Finset G} (members : G → Finset I)
    (h : I → J → ℝ) (mass : I → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ g ∈ groups, ∀ i ∈ members g, 0 ≤ mass i)
    (hsum : ∀ g ∈ groups, ∀ i ∈ members g, Summable (fun j => (h i j)^2))
    (hlocal : ∀ g ∈ groups, ∀ i ∈ members g,
      ∑' j, (h i j)^2 ≤ K * (mass i)^2)
    (D : ℕ) (hoverlap : ∀ j,
      (groups.filter (fun g => (∑ i ∈ members g, h i j) ≠ 0)).card ≤ D) :
    Summable (fun j => (∑ g ∈ groups, ∑ i ∈ members g, h i j)^2) ∧
      ∑' j, (∑ g ∈ groups, ∑ i ∈ members g, h i j)^2 ≤
      (D : ℝ) * K * ∑ g ∈ groups, (∑ i ∈ members g, mass i)^2 := by
  have hf : ∀ bins : Finset J,
      ∑ j ∈ bins, (∑ g ∈ groups, ∑ i ∈ members g, h i j)^2 ≤
      (D : ℝ) * K * ∑ g ∈ groups, (∑ i ∈ members g, mass i)^2 := by
    intro bins
    apply suffix_hist_grouped_energy members h mass hK hm _ D (fun j _ => hoverlap j)
    intro g hg i hi
    exact ((hsum g hg i hi).sum_le_tsum bins (fun j _ => sq_nonneg _)).trans (hlocal g hg i hi)
  have hs := summable_of_sum_le (fun j => sq_nonneg (∑ g ∈ groups, ∑ i ∈ members g, h i j)) hf
  exact ⟨hs, hs.tsum_le_of_sum_le hf⟩

/-- Full grouped estimate with a dyadic suffix and integer coarse-distance
indices. The two substantive inputs are the product collision bound and
the coarse mass-square bound; overlap is discharged by floor proximity. -/
theorem suffix_hist_normalized_grouped
    {bins : Finset J} {groups : Finset ℤ} (members : ℤ → Finset I)
    (h : I → J → ℝ) (mass : I → ℝ)
    (a p t r : ℕ) (hap : a ≤ p) (hpt : p ≤ t) (M C R : ℝ)
    (hM : 0 < M) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hm : ∀ g ∈ groups, ∀ i ∈ members g, 0 ≤ mass i)
    (hlocal : ∀ g ∈ groups, ∀ i ∈ members g,
      ∑ j ∈ bins, (h i j)^2 ≤ C * R * ((2 : ℝ)^(t-p))⁻¹ * (mass i)^2)
    (hcoarse : ∑ g ∈ groups, (∑ i ∈ members g, mass i)^2 ≤
      M^4 * ((2 : ℝ)^(p-a))⁻¹)
    (fineCoord : J → ℝ) (coarseCoord : ℤ → ℝ)
    (hgroup : ∀ g ∈ groups, ⌊coarseCoord g⌋ = g)
    (hnear : ∀ g ∈ groups, ∀ j ∈ bins,
      (∑ i ∈ members g, h i j) ≠ 0 → |coarseCoord g - fineCoord j| ≤ (r : ℝ)) :
    (2 : ℝ)^(t-a) * (M^4)⁻¹ *
      (∑ j ∈ bins, (∑ g ∈ groups, ∑ i ∈ members g, h i j)^2) ≤
      ((2*r+1 : ℕ) : ℝ) * C * R := by
  have hbound := suffix_hist_grouped_energy members h mass
    (K := C * R * ((2 : ℝ)^(t-p))⁻¹)
    (by positivity) hm hlocal (2*r+1)
    (fun j hj => suffix_scaled_center_overlap groups
      (fun g => ∑ i ∈ members g, h i j) (fineCoord j) coarseCoord r hgroup
      (fun g hg hne => hnear g hg j hj hne))
  apply suffix_hist_normalized_bound a p t hap hpt M _ C _ R hM
  calc
    _ ≤ ((2*r+1 : ℕ) : ℝ) * (C * R * ((2 : ℝ)^(t-p))⁻¹) *
        ∑ g ∈ groups, (∑ i ∈ members g, mass i)^2 := hbound
    _ ≤ ((2*r+1 : ℕ) : ℝ) * (C * R * ((2 : ℝ)^(t-p))⁻¹) *
        (M^4 * ((2 : ℝ)^(p-a))⁻¹) :=
      mul_le_mul_of_nonneg_left hcoarse (by positivity)
    _ = _ := by ring

end
end Falconer
