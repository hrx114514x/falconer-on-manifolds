import Falconer.RenAffinePlateGeometry
import Falconer.RenSliceGrowthHook

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

/-- Actual weighted closed interval mass of a finite scalar law. -/
def renSliceScalarMass (A : Finset ℝ) (w : ℝ → ℝ) (c r : ℝ) : ℝ :=
  ∑ x ∈ A.filter (fun x => |x-c| ≤ r), w x

theorem renSliceScalarMass_nonneg (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A, 0≤w x) (c r : ℝ) : 0 ≤ renSliceScalarMass A w c r := by
  exact Finset.sum_nonneg fun x hx => hw x (Finset.mem_filter.mp hx).1

theorem renSliceScalarMass_le_total (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A, 0≤w x) (c r : ℝ) :
    renSliceScalarMass A w c r ≤ ∑ x∈A,w x := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hw x hx)

/-- A fixed quarter-radius interval has genuine mass at least the
reciprocal of the number of half-unit bins covering bounded support. -/
theorem renSliceScalar_quarter_mass (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A, 0≤w x) (ht : ∑ x∈A,w x=1)
    {L : ℝ} (hL : 0≤L) (hA : ∀ x∈A, |x|≤L) :
    ∃ c : ℝ, 1/(4*L+2) ≤ renSliceScalarMass A w c (1/4) := by
  let f := fun x : ℝ => ⌊x/(1/2:ℝ)⌋
  let B := A.image f
  have hn : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at ht
    simp at ht
  have hB : B.Nonempty := hn.image _
  have hb : (B.card:ℝ) ≤ 4*L+2 := by
    have hsub : B ⊆ Finset.Icc ⌊(-L)/(1/2:ℝ)⌋ ⌊L/(1/2:ℝ)⌋ := by
      intro k hk
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right
        (abs_le.mp (hA x hx)).1 (by norm_num)),Int.floor_le_floor (div_le_div_of_nonneg_right
        (abs_le.mp (hA x hx)).2 (by norm_num))⟩
    calc
      _ ≤ ((Finset.Icc ⌊(-L)/(1/2:ℝ)⌋ ⌊L/(1/2:ℝ)⌋).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := by
        have H := renPlate_floorInterval_card (δ:=(1/2:ℝ)) (by norm_num) (-L) L (by linarith)
        linarith
  let M := fun k : ℤ => ∑ x∈A.filter (fun x => f x=k), w x
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image B M hB
  have hcharge : (1:ℝ) ≤ B.card*M k := by
    rw [← ht]
    have he : ∑ x∈A,w x = ∑ j∈B,M j := by
      rw [← Finset.sum_fiberwise_of_maps_to (show ∀ x∈A, f x∈B from
        fun x hx => Finset.mem_image_of_mem f hx)]
    rw [he]
    calc
      _ ≤ ∑ _j∈B,M k := Finset.sum_le_sum hmax
      _ = _ := by simp [nsmul_eq_mul]
  have hM : 0≤M k := Finset.sum_nonneg fun x hx => hw x (Finset.mem_filter.mp hx).1
  have hmass : 1/(4*L+2) ≤ M k := (div_le_iff₀ (by positivity : 0<4*L+2)).mpr
    ((hcharge.trans (mul_le_mul_of_nonneg_right hb hM)).trans_eq (mul_comm _ _))
  refine ⟨(k:ℝ)/2+1/4,hmass.trans ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x hx _ => hw x (Finset.mem_filter.mp hx).1)
  intro x hx
  obtain ⟨hxA,hxf⟩ := Finset.mem_filter.mp hx
  have hlo := Int.floor_le (x/(1/2:ℝ))
  have hhi := Int.lt_floor_add_one (x/(1/2:ℝ))
  change ⌊x/(1/2:ℝ)⌋ = k at hxf
  rw [hxf] at hlo hhi
  exact Finset.mem_filter.mpr ⟨hxA,abs_le.mpr (by constructor <;> linarith)⟩

/-- A finite weighted law has a positive interval whose density of
exponent α is within two of the largest admissible density. There
is no regularity or measurable selection premise. -/
theorem renSliceScalar_density_select (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A, 0≤w x) (ht : ∑ x∈A,w x=1)
    {δ α c₀ ℓ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1/4) (hα : 0≤α) (hℓ : 0<ℓ)
    (hmass : ℓ ≤ renSliceScalarMass A w c₀ (1/4)) :
    ∃ c r : ℝ, δ≤r ∧ r≤1/4 ∧
      ℓ/2 ≤ renSliceScalarMass A w c r / r^α ∧
      0 < renSliceScalarMass A w c r ∧
      ∀ x t : ℝ, δ≤t → t≤1/4 →
        renSliceScalarMass A w x t / t^α ≤
          2*(renSliceScalarMass A w c r / r^α) := by
  let D : Set ℝ := {z | ∃ c r : ℝ, δ≤r ∧ r≤1/4 ∧ z=renSliceScalarMass A w c r/r^α}
  have hquarter : 0<(1/4:ℝ)^α := by positivity
  have hbase : ℓ≤renSliceScalarMass A w c₀ (1/4)/(1/4:ℝ)^α := by
    apply (le_div_iff₀ hquarter).mpr
    exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_one (by norm_num) (by norm_num) hα) hℓ.le).trans_eq
      (mul_one _)).trans hmass
  have hD : D.Nonempty := ⟨_,c₀,1/4,hδ1,le_rfl,rfl⟩
  have hB : BddAbove D := by
    refine ⟨1/δ^α,?_⟩
    rintro z ⟨c,r,hr,hr1,rfl⟩
    have hr0 := hδ.trans_le hr
    have H := renSliceScalarMass_le_total A w hw c r
    rw [ht] at H
    calc
      _ ≤ 1/r^α := div_le_div_of_nonneg_right H (Real.rpow_nonneg hr0.le _)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hδ _) (Real.rpow_le_rpow hδ.le hr hα)
  have hsup : ℓ≤sSup D := hbase.trans (le_csSup hB ⟨c₀,1/4,hδ1,le_rfl,rfl⟩)
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup hD (show sSup D/2<sSup D by linarith)
  obtain ⟨c,r,hr,hr1,rfl⟩ := hz
  have hr0 := hδ.trans_le hr
  have hpos : 0<renSliceScalarMass A w c r := by
    exact (div_pos_iff.mp (show 0<renSliceScalarMass A w c r/r^α by linarith)).resolve_right
      (fun h => not_lt_of_ge (Real.rpow_nonneg hr0.le _) h.2) |>.1
  refine ⟨c,r,hr,hr1,by linarith,hpos,?_⟩
  intro x t ht' ht1
  exact (le_csSup hB ⟨x,t,ht',ht1,rfl⟩).trans (by linarith)

end
end Falconer
