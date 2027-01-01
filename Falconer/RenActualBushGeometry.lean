import Falconer.RenTubeGeometry
import Falconer.GraphBound
import Falconer.RenDistinctTubes

/-! Actual graph-form discretized straight tubes for Ren's finite bush
degree estimate. Parameters are integer mesh addresses, so repeated
geometric labels cannot create unbounded multiplicity. -/
namespace Falconer
noncomputable section
open Classical Set Metric

structure RenGraphNetTube (d : ℕ) where
  chart : Fin d
  slope : Fin d → ℤ
  intercept : Fin d → ℤ
  deriving DecidableEq

namespace RenGraphNetTube
variable {d : ℕ}

def canonical (T : RenGraphNetTube d) : Prop :=
  T.slope T.chart = 0 ∧ T.intercept T.chart = 0

def sl (δ : ℝ) (T : RenGraphNetTube d) (j : Fin d) : ℝ :=
  if j = T.chart then 1 else δ * (T.slope j : ℝ)

def it (δ : ℝ) (T : RenGraphNetTube d) (j : Fin d) : ℝ :=
  if j = T.chart then 0 else δ * (T.intercept j : ℝ)

/-- Actual graph-strip incidence evaluated at the point's own
longitudinal coordinate. The width is physical, not an index. -/
def hit (δ e : ℝ) (T : RenGraphNetTube d) (x : Fin d → ℝ) : Prop :=
  ∀ j, |x j - (T.sl δ j * x T.chart + T.it δ j)| ≤ e

/-- Floor addresses uniquely tag an actual rounded dominant-chart
tube; the ignored longitudinal slope/intercept address is fixed. -/
def ofLine (δ : ℝ) (a w : Fin d → ℝ) (k : Fin d) : RenGraphNetTube d :=
  ⟨k,fun j => if j=k then 0 else ⌊renGraphSlope w k j/δ⌋,
    fun j => if j=k then 0 else ⌊renGraphIntercept a w k j/δ⌋⟩

theorem ofLine_canonical (δ : ℝ) (a w : Fin d → ℝ) (k : Fin d) :
    (ofLine δ a w k).canonical := by simp [canonical,ofLine]

theorem ofLine_sl (δ : ℝ) (a w : Fin d → ℝ) (k j : Fin d) :
    (ofLine δ a w k).sl δ j = renRoundedSlope δ w k j := by
  by_cases h : j=k <;> simp [sl,ofLine,renRoundedSlope,h,renTubeMesh]

theorem ofLine_it (δ : ℝ) (a w : Fin d → ℝ) (k j : Fin d) :
    (ofLine δ a w k).it δ j = renRoundedIntercept δ a w k j := by
  by_cases h : j=k <;> simp [it,ofLine,renRoundedIntercept,h,renTubeMesh]

theorem ofLine_slope_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (a w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hdom : ∀ j, |renGraphSlope w k j| ≤ 1) :
    ∀ j, |(ofLine δ a w k).sl δ j| ≤ 2 := by
  intro j
  rw [ofLine_sl]
  have h := abs_add_le (renRoundedSlope δ w k j-renGraphSlope w k j)
    (renGraphSlope w k j)
  rw [sub_add_cancel] at h
  linarith [ren_rounded_slope_error hδ w k hk j,hdom j]

theorem ofLine_hit {δ e : ℝ} (hδ : 0 < δ) (he : 0 ≤ e)
    (a w x : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (hdom : ∀ j, |renGraphSlope w k j| ≤ 1)
    (hx : |x k| ≤ 1) (t : ℝ)
    (hclose : ∀ j, |x j-(a j+t*w j)| ≤ e) :
    (ofLine δ a w k).hit δ (2*e+2*δ) x := by
  intro j
  rw [ofLine_sl,ofLine_it]
  exact ren_rounded_tube_containment hδ he a w x k hk hdom hx t hclose j

/-- Subtracting the two incidence relations gives the actual chord
equation for every coordinate. -/
theorem hit_chord {δ e : ℝ} {T : RenGraphNetTube d}
    {x y : Fin d → ℝ} (hx : T.hit δ e x) (hy : T.hit δ e y) (j : Fin d) :
    |(x j-y j)-T.sl δ j*(x T.chart-y T.chart)| ≤ 2*e := by
  have hh := abs_sub (x j-(T.sl δ j*x T.chart+T.it δ j))
    (y j-(T.sl δ j*y T.chart+T.it δ j))
  have heq : (x j-(T.sl δ j*x T.chart+T.it δ j)) -
      (y j-(T.sl δ j*y T.chart+T.it δ j)) =
      (x j-y j)-T.sl δ j*(x T.chart-y T.chart) := by ring
  rw [heq] at hh
  exact hh.trans (by linarith [hx j,hy j])

/-- A far pair of incident points must also be far along the tube's
dominant longitudinal coordinate. No division by a small chord is
needed in the near-pair regime, which is treated separately. -/
theorem hit_longitudinal_lower {δ e ℓ : ℝ} {T : RenGraphNetTube d}
    {x y : Fin d → ℝ} (hℓ : 0 < ℓ) (hsmall : 4*e ≤ ℓ)
    (hfar : ℓ ≤ ‖x-y‖) (hs : ∀ j, |T.sl δ j| ≤ 2)
    (hx : T.hit δ e x) (hy : T.hit δ e y) :
    ℓ/4 ≤ |x T.chart-y T.chart| := by
  have he : 0 ≤ e := (abs_nonneg _).trans (hx T.chart)
  have hmax : ‖x-y‖ ≤ 2*e+2*|x T.chart-y T.chart| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖x j-y j‖ ≤ _
    rw [Real.norm_eq_abs]
    have hh := abs_add_le ((x j-y j)-T.sl δ j*(x T.chart-y T.chart))
      (T.sl δ j*(x T.chart-y T.chart))
    rw [sub_add_cancel,abs_mul] at hh
    have hb := mul_le_mul_of_nonneg_right (hs j) (abs_nonneg (x T.chart-y T.chart))
    linarith [hit_chord hx hy j]
  linarith

/-- Two distinct mesh tubes with the same chart through one far
point pair have slopes in an explicit small interval. -/
theorem hit_pair_slope_diff {δ C ℓ : ℝ} {T U : RenGraphNetTube d}
    {x y : Fin d → ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 < ℓ)
    (hsmall : 4*(C*δ) ≤ ℓ) (hfar : ℓ ≤ ‖x-y‖)
    (hk : T.chart = U.chart) (hTs : ∀ j, |T.sl δ j| ≤ 2)
    (hx : T.hit δ (C*δ) x) (hy : T.hit δ (C*δ) y)
    (hx' : U.hit δ (C*δ) x) (hy' : U.hit δ (C*δ) y) (j : Fin d) :
    |T.sl δ j-U.sl δ j| ≤ 16*C*δ/ℓ := by
  have hlong := hit_longitudinal_lower hℓ hsmall hfar hTs hx hy
  have h1 := hit_chord hx hy j
  have h2 := hit_chord hx' hy' j
  rw [← hk] at h2
  have hh := abs_sub ((x j-y j)-U.sl δ j*(x T.chart-y T.chart))
    ((x j-y j)-T.sl δ j*(x T.chart-y T.chart))
  have he : ((x j-y j)-U.sl δ j*(x T.chart-y T.chart)) -
      ((x j-y j)-T.sl δ j*(x T.chart-y T.chart)) =
      (T.sl δ j-U.sl δ j)*(x T.chart-y T.chart) := by ring
  rw [he,abs_mul] at hh
  apply (le_div_iff₀ hℓ).mpr
  have hm := mul_le_mul_of_nonneg_left hlong (abs_nonneg (T.sl δ j-U.sl δ j))
  nlinarith

/-- The intercept bound uses only the actual bounded point coordinate,
so the same slope concentration gives a parameter-box concentration. -/
theorem hit_pair_intercept_diff {δ C ℓ B : ℝ} {T U : RenGraphNetTube d}
    {x y : Fin d → ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hB : 0 ≤ B) (hxb : ∀ j, |x j| ≤ B)
    (hsmall : 4*(C*δ) ≤ ℓ) (hfar : ℓ ≤ ‖x-y‖)
    (hk : T.chart = U.chart) (hTs : ∀ j, |T.sl δ j| ≤ 2)
    (hx : T.hit δ (C*δ) x) (hy : T.hit δ (C*δ) y)
    (hx' : U.hit δ (C*δ) x) (hy' : U.hit δ (C*δ) y) (j : Fin d) :
    |T.it δ j-U.it δ j| ≤ (2*C+16*C*B)*δ/ℓ := by
  have h2 := hx' j
  rw [← hk] at h2
  have hdiff := abs_sub (x j-(U.sl δ j*x T.chart+U.it δ j))
    (x j-(T.sl δ j*x T.chart+T.it δ j))
  have he : (x j-(U.sl δ j*x T.chart+U.it δ j)) -
      (x j-(T.sl δ j*x T.chart+T.it δ j)) =
      (T.it δ j-U.it δ j)+(T.sl δ j-U.sl δ j)*x T.chart := by ring
  rw [he] at hdiff
  have htri := abs_sub ((T.it δ j-U.it δ j)+(T.sl δ j-U.sl δ j)*x T.chart)
      ((T.sl δ j-U.sl δ j)*x T.chart)
  rw [add_sub_cancel_right,abs_mul] at htri
  have hs := hit_pair_slope_diff hδ hC hℓ hsmall hfar hk hTs hx hy hx' hy' j
  have hmul := mul_le_mul hs (hxb T.chart) (abs_nonneg _) (by positivity)
  have hh : |T.it δ j-U.it δ j| ≤ 2*C*δ+(16*C*δ/ℓ)*B := by
    linarith [hx j]
  apply (le_div_iff₀ hℓ).mpr
  have hm := mul_le_mul_of_nonneg_right hh hℓ.le
  have heq : (2*C*δ+(16*C*δ/ℓ)*B)*ℓ = 2*C*δ*ℓ+16*C*δ*B := by
    field_simp [hℓ.ne']
  rw [heq] at hm
  nlinarith [mul_le_mul_of_nonneg_left hℓ1 (show 0 ≤ 2*C*δ by positivity)]

/-- Parameter-index differences follow by cancelling the actual mesh
spacing. The canonical longitudinal index is identically zero. -/
theorem hit_pair_index_diff {δ C ℓ B : ℝ} {T U : RenGraphNetTube d}
    {x y : Fin d → ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hB : 0 ≤ B) (hxb : ∀ j, |x j| ≤ B)
    (hsmall : 4*(C*δ) ≤ ℓ) (hfar : ℓ ≤ ‖x-y‖)
    (hk : T.chart = U.chart) (hTs : ∀ j, |T.sl δ j| ≤ 2)
    (hTc : T.canonical) (hUc : U.canonical)
    (hx : T.hit δ (C*δ) x) (hy : T.hit δ (C*δ) y)
    (hx' : U.hit δ (C*δ) x) (hy' : U.hit δ (C*δ) y) (j : Fin d) :
    |(T.slope j:ℝ)-(U.slope j:ℝ)| ≤ 16*C/ℓ ∧
    |(T.intercept j:ℝ)-(U.intercept j:ℝ)| ≤ (2*C+16*C*B)/ℓ := by
  by_cases hj : j = T.chart
  · subst j
    rw [hTc.1,hTc.2,hk,hUc.1,hUc.2]
    push_cast
    simp only [sub_self,abs_zero]
    constructor <;> positivity
  · have hj' : j ≠ U.chart := by rwa [← hk]
    have hs := hit_pair_slope_diff hδ hC hℓ hsmall hfar hk hTs hx hy hx' hy' j
    have hi := hit_pair_intercept_diff hδ hC hℓ hℓ1 hB hxb hsmall hfar hk hTs hx hy hx' hy' j
    simp only [sl,it,if_neg hj,if_neg hj',← mul_sub,abs_mul,abs_of_pos hδ] at hs hi
    constructor
    · apply le_of_mul_le_mul_left _ hδ
      calc
        _ ≤ 16*C*δ/ℓ := hs
        _ = δ*(16*C/ℓ) := by ring
    · apply le_of_mul_le_mul_left _ hδ
      calc
        _ ≤ (2*C+16*C*B)*δ/ℓ := hi
        _ = δ*((2*C+16*C*B)/ℓ) := by ring

/-- Integer coordinate sets within a common index-radius box have the
actual lattice packing count. This works for negative mesh indices. -/
theorem index_box_card (S : Finset (Fin d → ℤ)) (a : Fin d → ℤ) (K : ℕ)
    (hS : ∀ z ∈ S, ∀ j, |(z j:ℝ)-(a j:ℝ)| ≤ K) :
    S.card ≤ (2*K+1)^d := by
  apply card_grid_box_le S (fun j => a j-(K:ℤ))
  intro z hz j
  have h := hS z hz j
  have h' : |z j-a j| ≤ (K:ℤ) := by exact_mod_cast h
  have habs := abs_le.mp h'
  push_cast
  omega

/-- Actual two-point multiplicity in one dominant-coordinate chart.
The mesh parameters themselves are the finite labels, not a multiset of
arbitrary tube names. -/
theorem hit_pair_chart_card (S : Finset (RenGraphNetTube d)) (k : Fin d)
    {δ C ℓ B : ℝ} {x y : Fin d → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hB : 0 ≤ B) (hxb : ∀ j, |x j| ≤ B)
    (hsmall : 4*(C*δ) ≤ ℓ) (hfar : ℓ ≤ ‖x-y‖)
    (hcanon : ∀ T ∈ S, T.canonical) (hs : ∀ T ∈ S, ∀ j, |T.sl δ j| ≤ 2)
    (hx : ∀ T ∈ S, T.hit δ (C*δ) x) (hy : ∀ T ∈ S, T.hit δ (C*δ) y) :
    (S.filter fun T => T.chart=k).card ≤
      (2*⌈16*C/ℓ⌉₊+1)^d*(2*⌈(2*C+16*C*B)/ℓ⌉₊+1)^d := by
  classical
  let F := S.filter fun T => T.chart=k
  by_cases hne : F.Nonempty
  · obtain ⟨T₀,hT₀⟩ := hne
    have hT₀' := Finset.mem_filter.mp hT₀
    let A := F.image RenGraphNetTube.slope
    let V := F.image RenGraphNetTube.intercept
    have hbox (T : RenGraphNetTube d) (hT : T ∈ F) (j : Fin d) :
        |(T.slope j:ℝ)-(T₀.slope j:ℝ)| ≤ 16*C/ℓ ∧
        |(T.intercept j:ℝ)-(T₀.intercept j:ℝ)| ≤ (2*C+16*C*B)/ℓ := by
      have hT' := Finset.mem_filter.mp hT
      exact hit_pair_index_diff hδ hC hℓ hℓ1 hB hxb hsmall hfar
        (hT'.2.trans hT₀'.2.symm) (hs T hT'.1) (hcanon T hT'.1) (hcanon T₀ hT₀'.1)
        (hx T hT'.1) (hy T hT'.1) (hx T₀ hT₀'.1) (hy T₀ hT₀'.1) j
    have hA : A.card ≤ (2*⌈16*C/ℓ⌉₊+1)^d := by
      apply index_box_card A T₀.slope
      intro z hz j
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hz
      exact (hbox T hT j).1.trans (Nat.le_ceil _)
    have hV : V.card ≤ (2*⌈(2*C+16*C*B)/ℓ⌉₊+1)^d := by
      apply index_box_card V T₀.intercept
      intro z hz j
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hz
      exact (hbox T hT j).2.trans (Nat.le_ceil _)
    have hF : F.card ≤ (A ×ˢ V).card := by
      apply Finset.card_le_card_of_injOn (fun T => (T.slope,T.intercept))
      · intro T hT
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hT,Finset.mem_image_of_mem _ hT⟩
      · intro T hT U hU hEq
        have hk' := (Finset.mem_filter.mp hT).2.trans (Finset.mem_filter.mp hU).2.symm
        cases T
        cases U
        simp_all
    exact hF.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul hA hV)
  · simp [F,Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Sum the genuine finite chart counts. The fixed-dimensional loss
(2d) is enough for Ren's small-slack bush argument. -/
theorem hit_pair_card (S : Finset (RenGraphNetTube d))
    {δ C ℓ B : ℝ} {x y : Fin d → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hB : 0 ≤ B) (hxb : ∀ j, |x j| ≤ B)
    (hsmall : 4*(C*δ) ≤ ℓ) (hfar : ℓ ≤ ‖x-y‖)
    (hcanon : ∀ T ∈ S, T.canonical) (hs : ∀ T ∈ S, ∀ j, |T.sl δ j| ≤ 2)
    (hx : ∀ T ∈ S, T.hit δ (C*δ) x) (hy : ∀ T ∈ S, T.hit δ (C*δ) y) :
    S.card ≤ d*((2*⌈16*C/ℓ⌉₊+1)^d*(2*⌈(2*C+16*C*B)/ℓ⌉₊+1)^d) := by
  classical
  calc
    _ = ∑ k ∈ S.image RenGraphNetTube.chart, (S.filter fun T => T.chart=k).card :=
      Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _k ∈ S.image RenGraphNetTube.chart,
        (2*⌈16*C/ℓ⌉₊+1)^d*(2*⌈(2*C+16*C*B)/ℓ⌉₊+1)^d :=
      Finset.sum_le_sum fun k _ => hit_pair_chart_card S k hδ hC hℓ hℓ1 hB hxb
        hsmall hfar hcanon hs hx hy
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (S.image RenGraphNetTube.chart))

/-- Quantitative two-point bush multiplicity (O(ℓ^{-2d})), with
a constant independent of the fine mesh spacing. -/
theorem hit_pair_card_real (S : Finset (RenGraphNetTube d))
    {δ C ℓ B : ℝ} {x y : Fin d → ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hB : 0 ≤ B) (hxb : ∀ j, |x j| ≤ B)
    (hsmall : 4*(C*δ) ≤ ℓ) (hfar : ℓ ≤ ‖x-y‖)
    (hcanon : ∀ T ∈ S, T.canonical) (hs : ∀ T ∈ S, ∀ j, |T.sl δ j| ≤ 2)
    (hx : ∀ T ∈ S, T.hit δ (C*δ) x) (hy : ∀ T ∈ S, T.hit δ (C*δ) y) :
    (S.card:ℝ) ≤ d*((32*C+3)^d*((4*C+32*C*B+3)^d))/ℓ^(2*d) := by
  have h := hit_pair_card S hδ hC hℓ hℓ1 hB hxb hsmall hfar hcanon hs hx hy
  have h1 : 2*(⌈16*C/ℓ⌉₊:ℝ)+1 ≤ (32*C+3)/ℓ := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 16*C/ℓ by positivity)
    have hm := mul_le_mul_of_nonneg_right (show 2*(⌈16*C/ℓ⌉₊:ℝ)+1 ≤ 32*C/ℓ+3 by
      rw [show 32*C/ℓ = 2*(16*C/ℓ) by ring]; linarith) hℓ.le
    apply (le_div_iff₀ hℓ).mpr
    have he : (32*C/ℓ+3)*ℓ = 32*C+3*ℓ := by field_simp [hℓ.ne']
    rw [he] at hm
    linarith
  have h2 : 2*(⌈(2*C+16*C*B)/ℓ⌉₊:ℝ)+1 ≤ (4*C+32*C*B+3)/ℓ := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ (2*C+16*C*B)/ℓ by positivity)
    have hm := mul_le_mul_of_nonneg_right (show 2*(⌈(2*C+16*C*B)/ℓ⌉₊:ℝ)+1
      ≤ (4*C+32*C*B)/ℓ+3 by
      rw [show (4*C+32*C*B)/ℓ = 2*((2*C+16*C*B)/ℓ) by ring]; linarith) hℓ.le
    apply (le_div_iff₀ hℓ).mpr
    have he : ((4*C+32*C*B)/ℓ+3)*ℓ = 4*C+32*C*B+3*ℓ := by field_simp [hℓ.ne']
    rw [he] at hm
    linarith
  calc
    _ ≤ (d:ℝ)*((2*(⌈16*C/ℓ⌉₊:ℝ)+1)^d*(2*(⌈(2*C+16*C*B)/ℓ⌉₊:ℝ)+1)^d) := by exact_mod_cast h
    _ ≤ (d:ℝ)*(((32*C+3)/ℓ)^d*((4*C+32*C*B+3)/ℓ)^d) := by gcongr
    _ = _ := by rw [div_pow,div_pow,div_mul_div_comm,← pow_add,show d+d=2*d by omega,mul_div_assoc] <;> ring

/-- The center (or a common fixed translate of the lower corner) of
an actual occupied mesh cell. Distinct cells have distinct indices. -/
def gridPoint (o : Fin d → ℝ) (δ : ℝ) (z : Fin d → ℤ) : Fin d → ℝ :=
  fun j => o j + δ*(z j:ℝ)

theorem gridPoint_sub_coordinate (o : Fin d → ℝ) (δ : ℝ)
    (z a : Fin d → ℤ) (j : Fin d) :
    (gridPoint o δ z) j-(gridPoint o δ a) j = δ*((z j:ℝ)-(a j:ℝ)) := by
  simp only [gridPoint]
  ring

/-- Nearby occupied cells have their longitudinal indices in a
single interval of length (2⌈ℓ/δ⌉+1). -/
theorem gridPoint_near_index {δ ℓ : ℝ} (hδ : 0 < δ)
    (o : Fin d → ℝ) (z a : Fin d → ℤ)
    (hnear : ‖gridPoint o δ z-gridPoint o δ a‖ ≤ ℓ) (j : Fin d) :
    |(z j:ℝ)-(a j:ℝ)| ≤ ℓ/δ := by
  have hh := (norm_le_pi_norm (gridPoint o δ z-gridPoint o δ a) j).trans hnear
  change ‖gridPoint o δ z j-gridPoint o δ a j‖ ≤ ℓ at hh
  rw [Real.norm_eq_abs,gridPoint_sub_coordinate,abs_mul,abs_of_pos hδ] at hh
  exact (le_div_iff₀ hδ).mpr (by rwa [mul_comm])

/-- A fixed longitudinal grid column has only boundedly many incident
occupied cells, because all transverse coordinates lie within two
physical widths of one another. -/
theorem gridPoint_hit_same_column {δ C : ℝ} (hδ : 0 < δ)
    (o : Fin d → ℝ) (T : RenGraphNetTube d) (z a : Fin d → ℤ)
    (hcolumn : z T.chart = a T.chart)
    (hz : T.hit δ (C*δ) (gridPoint o δ z))
    (ha : T.hit δ (C*δ) (gridPoint o δ a)) (j : Fin d) :
    |(z j:ℝ)-(a j:ℝ)| ≤ 2*C := by
  have hh := hit_chord hz ha j
  have he : gridPoint o δ z T.chart-gridPoint o δ a T.chart = 0 := by
    rw [gridPoint_sub_coordinate,hcolumn,sub_self,mul_zero]
  rw [he,mul_zero,sub_zero,gridPoint_sub_coordinate,abs_mul,abs_of_pos hδ] at hh
  exact (le_of_mul_le_mul_left (show δ*|(z j:ℝ)-(a j:ℝ)| ≤ δ*(2*C) from
    hh.trans_eq (by ring)) hδ)

/-- Actual mesh-cell incidence along a tube has at most one
constant-size transverse fiber per longitudinal mesh position.
This counts the assigned occupied cells themselves, not repeated
point labels and not all points of a thick region. -/
theorem gridPoint_near_hit_card (P : Finset (Fin d → ℤ))
    {δ C ℓ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ)
    (o : Fin d → ℝ) (T : RenGraphNetTube d) (a : Fin d → ℤ)
    (hnear : ∀ z ∈ P, ‖gridPoint o δ z-gridPoint o δ a‖ ≤ ℓ)
    (hhit : ∀ z ∈ P, T.hit δ (C*δ) (gridPoint o δ z)) :
    P.card ≤ (2*⌈ℓ/δ⌉₊+1)*(2*⌈2*C⌉₊+1)^d := by
  classical
  let K := ⌈ℓ/δ⌉₊
  let Q := P.image (fun z => z T.chart)
  have hQ : Q.card ≤ 2*K+1 := by
    have hsub : Q ⊆ Finset.Icc (a T.chart-(K:ℤ)) (a T.chart+(K:ℤ)) := by
      intro i hi
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
      have hh := (gridPoint_near_index hδ o z a (hnear z hz) T.chart).trans (Nat.le_ceil _)
      have hi' : |z T.chart-a T.chart| ≤ (K:ℤ) := by exact_mod_cast hh
      have habs := abs_le.mp hi'
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Int.card_Icc]
    omega
  have hF (i : ℤ) (hi : i ∈ Q) :
      ((P.filter fun z => z T.chart=i).card) ≤ (2*⌈2*C⌉₊+1)^d := by
    obtain ⟨z₀,hz₀,hi₀⟩ := Finset.mem_image.mp hi
    apply index_box_card _ z₀
    intro z hz j
    have hz' := Finset.mem_filter.mp hz
    exact (gridPoint_hit_same_column hδ o T z z₀
      (hz'.2.trans hi₀.symm) (hhit z hz'.1) (hhit z₀ hz₀) j).trans (Nat.le_ceil _)
  calc
    _ = ∑ i ∈ Q, (P.filter fun z => z T.chart=i).card := Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _i ∈ Q, (2*⌈2*C⌉₊+1)^d := Finset.sum_le_sum hF
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hQ

/-- Near-neighbor count (O(1+ℓ/δ)), with an explicit constant
depending only on width factor and dimension. -/
theorem gridPoint_near_hit_card_real (P : Finset (Fin d → ℤ))
    {δ C ℓ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ)
    (o : Fin d → ℝ) (T : RenGraphNetTube d) (a : Fin d → ℤ)
    (hnear : ∀ z ∈ P, ‖gridPoint o δ z-gridPoint o δ a‖ ≤ ℓ)
    (hhit : ∀ z ∈ P, T.hit δ (C*δ) (gridPoint o δ z)) :
    (P.card:ℝ) ≤ 3*(4*C+3)^d*(1+ℓ/δ) := by
  have h := gridPoint_near_hit_card P hδ hC hℓ o T a hnear hhit
  have h1 : 2*(⌈ℓ/δ⌉₊:ℝ)+1 ≤ 3*(1+ℓ/δ) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ ℓ/δ by positivity)
    linarith [show 0 ≤ ℓ/δ by positivity]
  have h2 : 2*(⌈2*C⌉₊:ℝ)+1 ≤ 4*C+3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2*C by positivity)
    linarith
  calc
    _ ≤ (2*(⌈ℓ/δ⌉₊:ℝ)+1)*(2*(⌈2*C⌉₊:ℝ)+1)^d := by exact_mod_cast h
    _ ≤ 3*(1+ℓ/δ)*(4*C+3)^d := by gcongr
    _ = _ := by ring

/-- The one selected incidence relation: point and tube degrees
always refer to the same edge subset, even when additional geometric
incidences are available. -/
def pointBush (T : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (a : Fin d → ℤ) :
    Finset (RenGraphNetTube d) := T.filter fun t => (a,t) ∈ E

def tubeAssigned (P : Finset (Fin d → ℤ))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (t : RenGraphNetTube d) :
    Finset (Fin d → ℤ) := P.filter fun p => (p,t) ∈ E

/-- Actual geometric bush maximum degree bound from far-neighbor
double counting; no abstract multiplicity or near-cell premise. -/
theorem actual_bush_degree
    (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d))
    (o : Fin d → ℝ) (a : Fin d → ℤ) (ha : a ∈ P)
    {δ C ℓ B M : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hB : 0 ≤ B) (hM : 0 < M)
    (hsmall : 4*(C*δ) ≤ ℓ)
    (hNear : 2*(3*(4*C+3)^d*(1+ℓ/δ)) ≤ M)
    (hP : ∀ p ∈ P, ∀ j, |gridPoint o δ p j| ≤ B)
    (hCanon : ∀ t ∈ T, t.canonical)
    (hSlope : ∀ t ∈ T, ∀ j, |t.sl δ j| ≤ 2)
    (hHit : ∀ p ∈ P, ∀ t ∈ T, (p,t) ∈ E → t.hit δ (C*δ) (gridPoint o δ p))
    (hTube : ∀ t ∈ T, M ≤ ((tubeAssigned P E t).card:ℝ)) :
    (((pointBush T E a).card):ℝ) ≤
      2*(P.card:ℝ)*((d:ℝ)*((32*C+3)^d*((4*C+32*C*B+3)^d))/ℓ^(2*d))/M := by
  classical
  let S := pointBush T E a
  let K := (d:ℝ)*((32*C+3)^d*((4*C+32*C*B+3)^d))/ℓ^(2*d)
  let far := fun p : Fin d → ℤ => ℓ ≤ ‖gridPoint o δ p-gridPoint o δ a‖
  let F := fun t => (tubeAssigned P E t).filter far
  have hS (t : RenGraphNetTube d) (ht : t ∈ S) : t ∈ T ∧ (a,t) ∈ E :=
    Finset.mem_filter.mp ht
  have hAssigned (t : RenGraphNetTube d) (p : Fin d → ℤ)
      (hp : p ∈ tubeAssigned P E t) : p ∈ P ∧ (p,t) ∈ E :=
    Finset.mem_filter.mp hp
  have hF (t : RenGraphNetTube d) (ht : t ∈ S) : M/2 ≤ ((F t).card:ℝ) := by
    let Q := (tubeAssigned P E t).filter fun p => ¬ far p
    have hQ : (Q.card:ℝ) ≤ 3*(4*C+3)^d*(1+ℓ/δ) := by
      apply gridPoint_near_hit_card_real Q hδ hC hℓ.le o t a
      · intro p hp
        exact le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2)
      · intro p hp
        have hp' := hAssigned t p (Finset.mem_filter.mp hp).1
        exact hHit p hp'.1 t (hS t ht).1 hp'.2
    have hsplit : (F t).card+Q.card = (tubeAssigned P E t).card := Finset.filter_card_add_filter_neg_card_eq_card far
    have hh : (F t).card+(Q.card:ℝ) = ((tubeAssigned P E t).card:ℝ) := by exact_mod_cast hsplit
    linarith [hTube t (hS t ht).1]
  let G := fun p => S.filter (fun t => (p,t) ∈ E ∧ far p)
  have hG (p : Fin d → ℤ) (hp : p ∈ P) : ((G p).card:ℝ) ≤ K := by
    by_cases hf : far p
    · have hFar : ℓ ≤ ‖gridPoint o δ a-gridPoint o δ p‖ := by rw [norm_sub_rev]; exact hf
      apply hit_pair_card_real (G p) hδ hC hℓ hℓ1 hB (hP a ha) hsmall hFar
      · intro t ht
        exact hCanon t (hS t (Finset.mem_filter.mp ht).1).1
      · intro t ht j
        exact hSlope t (hS t (Finset.mem_filter.mp ht).1).1 j
      · intro t ht
        have ht' := hS t (Finset.mem_filter.mp ht).1
        exact hHit a ha t ht'.1 ht'.2
      · intro t ht
        exact hHit p hp t (hS t (Finset.mem_filter.mp ht).1).1 (Finset.mem_filter.mp ht).2.1
    · have he : G p = ∅ := Finset.filter_eq_empty_iff.mpr fun t ht hh => hf hh.2
      rw [he,Finset.card_empty,Nat.cast_zero]
      positivity
  have hsum : (∑ t ∈ S, ((F t).card:ℝ)) = ∑ p ∈ P, ((G p).card:ℝ) := by
    have hF' (t : RenGraphNetTube d) :
        F t = P.filter (fun p => (p,t) ∈ E ∧ far p) := by
      ext p
      simp [F,tubeAssigned,and_assoc]
    simp_rw [hF',G,Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.sum_filter]
    rw [Finset.sum_comm]
  have hLower : (S.card:ℝ)*(M/2) ≤ ∑ t ∈ S, ((F t).card:ℝ) := by
    calc
      _ = ∑ _t ∈ S, M/2 := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hF
  have hUpper : (∑ p ∈ P, ((G p).card:ℝ)) ≤ (P.card:ℝ)*K := by
    calc
      _ ≤ ∑ _p ∈ P, K := Finset.sum_le_sum hG
      _ = _ := by simp [nsmul_eq_mul]
  have h := hLower.trans (hsum.le.trans hUpper)
  apply (le_div_iff₀ hM).mpr
  change (S.card:ℝ)*M ≤ 2*(P.card:ℝ)*K
  linarith

end RenGraphNetTube
end
end Falconer
