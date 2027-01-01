import Falconer.RenScalarCoverBridge
import Falconer.RenLiLocalGrowth
import Falconer.RenScalarWeightedUnit

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators Pointwise Topology
open Classical

/-- Exact span of a nonempty original finite sample family, zero for
the empty family. -/
def renBGSpan (B : Finset ℝ) : ℝ :=
  if h:B.Nonempty then B.max' h-B.min' h else 0

theorem renBGSpan_interval_le (B : Finset ℝ) {l u : ℝ} (hlu : l≤u)
    (hB : ∀ x∈B,l≤x ∧ x≤u) : renBGSpan B≤u-l := by
  unfold renBGSpan
  split
  · rename_i h
    linarith [(hB _ (B.max'_mem h)).2,(hB _ (B.min'_mem h)).1]
  · linarith

theorem renBGSpan_nonneg (B : Finset ℝ) : 0≤renBGSpan B := by
  unfold renBGSpan
  split
  · rename_i h
    exact sub_nonneg.mpr (B.min'_le _ (B.max'_mem h))
  · norm_num

/-- Exact maximum of density over the finite powerset. The scale s
keeps singleton and empty subsets well-defined, and no limiting
regularity premise is used. -/
def renBGDensity (s α : ℝ) (B : Finset ℝ) : ℝ :=
  (B.card:ℝ)/(max (renBGSpan B) s)^α

theorem renBG_density_max (P : Finset ℝ) {s α : ℝ}
    (hs : 0<s) (hP : P.Nonempty) :
    ∃ B:Finset ℝ, B⊆P ∧ B.Nonempty ∧
      ∀ C⊆P, renBGDensity s α C≤renBGDensity s α B := by
  obtain ⟨B,hB,hmax⟩ := P.powerset.exists_max_image (renBGDensity s α)
    ⟨P,Finset.mem_powerset.mpr (subset_refl _)⟩
  have hBP := Finset.mem_powerset.mp hB
  have hBpos : 0<renBGDensity s α B := by
    have h := hmax P (Finset.mem_powerset.mpr (subset_refl _))
    apply lt_of_lt_of_le _ h
    unfold renBGDensity
    have hcard : 0<P.card := Finset.card_pos.mpr hP
    exact div_pos (by exact_mod_cast hcard) (Real.rpow_pos_of_pos (hs.trans_le (le_max_right _ _)) _)
  have hBn : B.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hBpos
    simp [renBGDensity] at hBpos
  exact ⟨B,hBP,hBn,fun C hC=>hmax C (Finset.mem_powerset.mpr hC)⟩

/-- The genuinely maximally dense sample family has an actual normalized
local counting estimate at all radii above the original spacing. -/
theorem renBG_density_local_count (P B : Finset ℝ) {s α : ℝ}
    (hs : 0<s) (hα : 0≤α) (hBP : B⊆P)
    (hmax : ∀ C⊆P, renBGDensity s α C≤renBGDensity s α B)
    (hD : s≤renBGSpan B) :
    ∀ c r : ℝ, s≤r →
      ((renLiLocal B c r).card:ℝ) ≤ (B.card:ℝ)*(2*r/renBGSpan B)^α := by
  intro c r hr
  let C := renLiLocal B c r
  have hr0 : 0<r := hs.trans_le hr
  have hC : C⊆P := (filter_subset _ _).trans hBP
  have hCr : renBGSpan C≤2*r := by
    have H := renBGSpan_interval_le C (l:=c-r) (u:=c+r) (by linarith)
      (fun x hx=>by have H := abs_le.mp (mem_filter.mp hx).2; constructor <;> linarith)
    linarith
  have hbase : 0<renBGSpan B := hs.trans_le hD
  have hp : 0 < max (renBGSpan C) s := hs.trans_le (le_max_right _ _)
  have H := hmax C hC
  unfold renBGDensity at H
  rw [max_eq_left hD] at H
  have H' := (div_le_iff₀ (Real.rpow_pos_of_pos hp α)).mp H
  have H'' : (max (renBGSpan C) s)^α≤(2*r)^α := by
    apply Real.rpow_le_rpow hp.le _ hα
    exact max_le hCr (by linarith)
  calc
    _ ≤ (B.card:ℝ)/(renBGSpan B)^α*(max (renBGSpan C) s)^α := H'
    _ ≤ (B.card:ℝ)/(renBGSpan B)^α*(2*r)^α :=
      mul_le_mul_of_nonneg_left H'' (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by positivity) hbase.le]
      ring

/-- A genuinely s-separated finite subset of an interval of diameter D
has at most 2D/s+5 points; this follows from the existing original
integer-address injective counting lemma. -/
theorem renBG_span_packing (B : Finset ℝ) {s : ℝ}
    (hs : 0<s) (hBn:B.Nonempty)
    (hsep : ∀ x∈B,∀ y∈B,x≠y→s≤|x-y|) :
    (B.card:ℝ)≤2*renBGSpan B/s+5 := by
  let u := B.min' hBn
  let D := renBGSpan B
  have hD : 0≤D := renBGSpan_nonneg B
  have hD' : D=B.max' hBn-u := by simp [D,renBGSpan,hBn,u]
  let x (i:B) : ℝ := i.val
  have hall (i:B) : |x i-u|≤D := by
    rw [abs_of_nonneg (sub_nonneg.mpr (B.min'_le _ i.property)),hD']
    exact sub_le_sub_right (B.le_max' _ i.property) _
  have hsep' : ∀ i j:B,i≠j→s≤|x i-x j| :=
    fun i j hij=>hsep _ i.property _ j.property (fun h=>hij (Subtype.ext h))
  have H := renSeparated_ball_card_width x hs (show 0≤D/s by positivity) hsep' u
  have he : (Finset.univ.filter (fun i:B=>|x i-u|≤D/s*s))=Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i hi
    simpa [hs.ne'] using hall i
  rw [he] at H
  have H' : (B.card:ℝ)≤((2*⌈D/s⌉+3).toNat:ℝ) := by
    push_cast
    exact_mod_cast (by simpa using H)
  have hc : 0≤(⌈D/s⌉:ℤ) := Int.ceil_nonneg (by positivity)
  have hc2 : 0≤2*(⌈D/s⌉:ℤ)+3 := by omega
  have hcast : (((2*(⌈D/s⌉:ℤ)+3).toNat:ℕ):ℝ)=((2*(⌈D/s⌉:ℤ)+3:ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hc2
  rw [hcast] at H'
  push_cast at H'
  change (B.card:ℝ)≤2*D/s+5
  rw [mul_div_assoc]
  exact H'.trans (by linarith only [Int.ceil_lt_add_one (D/s)])

end
end Falconer
