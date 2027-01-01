import Falconer.RenScalarWeightedMixed
import Falconer.RenLiFromHe
import Falconer.RenHeFromBG

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped Pointwise BigOperators Topology

/-- General fixed-width version of the original weighted interval mass
selection. The width does not change with the resolution. -/
theorem renSliceScalar_fixed_mass (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A, 0≤w x) (ht : ∑ x∈A,w x=1)
    {L h : ℝ} (hL : 0≤L) (hh : 0<h) (hA : ∀ x∈A, |x|≤L) :
    ∃ c : ℝ, 1/(2*L/h+2) ≤ renSliceScalarMass A w c (h/2) := by
  let f := fun x : ℝ => ⌊x/h⌋
  let B := A.image f
  have hn : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at ht
    simp at ht
  have hB : B.Nonempty := hn.image _
  have hb : (B.card:ℝ) ≤ 2*L/h+2 := by
    have hsub : B ⊆ Finset.Icc ⌊(-L)/h⌋ ⌊L/h⌋ := by
      intro k hk
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right
        (abs_le.mp (hA x hx)).1 hh.le),Int.floor_le_floor (div_le_div_of_nonneg_right
        (abs_le.mp (hA x hx)).2 hh.le)⟩
    calc
      _ ≤ ((Finset.Icc ⌊(-L)/h⌋ ⌊L/h⌋).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := by
        have H := renPlate_floorInterval_card (δ:=h) hh (-L) L (by linarith)
        convert H using 1 <;> ring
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
  have hmass : 1/(2*L/h+2) ≤ M k := (div_le_iff₀ (by positivity : 0<2*L/h+2)).mpr
    ((hcharge.trans (mul_le_mul_of_nonneg_right hb hM)).trans_eq (mul_comm _ _))
  refine ⟨(k:ℝ)*h+h/2,hmass.trans ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x hx _ => hw x (Finset.mem_filter.mp hx).1)
  intro x hx
  obtain ⟨hxA,hxf⟩ := Finset.mem_filter.mp hx
  have hlo := Int.floor_le (x/h)
  have hhi := Int.lt_floor_add_one (x/h)
  change ⌊x/h⌋ = k at hxf
  rw [hxf] at hlo hhi
  have hlo' := (le_div_iff₀ hh).mp hlo
  have hhi' := (div_lt_iff₀ hh).mp hhi
  exact Finset.mem_filter.mpr ⟨hxA,abs_le.mpr (by constructor <;> linarith)⟩

/-- Weighted mass of a restricted original support, estimated by the
actual finite cover of a translated support. Every original atom is
assigned to at least one covering centre. -/
theorem renSliceScalar_shifted_cover_mass (A B : Finset ℝ) (w : ℝ → ℝ)
    (hB : B⊆A) (hw : ∀ x∈A,0≤w x) (a r C : ℝ)
    (hr : 0≤r) (hC : 0≤C)
    (hball : ∀ c, renSliceScalarMass A w c r≤C) :
    ∑ x∈B,w x ≤ C*(renBSGBallNum r ((B.image (fun x=>x+a)):Set ℝ):ℝ) := by
  let S := B.image (fun x=>x+a)
  have hcover : renBSGFiniteBallCover r (S:Set ℝ) S := by
    intro z hz
    exact ⟨z,hz,by simpa using hr⟩
  obtain ⟨P,hP,hcard⟩ := renBSGBallNum_attained r (S:Set ℝ) ⟨S,hcover⟩
  have hhit (x : ℝ) (hx : x∈B) : ∃ c∈P,|x-(c-a)|≤r := by
    obtain ⟨c,hc,h⟩ := hP (x+a) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    refine ⟨c,hc,?_⟩
    simpa [Real.dist_eq,show x-(c-a)=x+a-c by ring] using h
  calc
    _ ≤ ∑ x∈B,∑ c∈P,if |x-(c-a)|≤r then w x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨c,hc,Hc⟩ := hhit x hx
      have HH : (if |x-(c-a)|≤r then w x else 0)≤
        ∑ z∈P,if |x-(z-a)|≤r then w x else 0 := by
        apply Finset.single_le_sum (f:=fun z=>if |x-(z-a)|≤r then w x else 0) _ hc
        intro z _
        dsimp only
        split
        · exact hw x (hB hx)
        · exact le_rfl
      simpa [Hc] using HH
    _ = ∑ c∈P,∑ x∈B,if |x-(c-a)|≤r then w x else 0 := Finset.sum_comm
    _ ≤ ∑ c∈P,renSliceScalarMass A w (c-a) r := by
      apply Finset.sum_le_sum
      intro c hc
      rw [renSliceScalarMass,Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hB (fun x hx _=>by
        split
        · exact hw x hx
        · exact le_rfl)
    _ ≤ ∑ _c∈P,C := Finset.sum_le_sum fun c _=>hball (c-a)
    _ = _ := by simp [hcard,nsmul_eq_mul,mul_comm,S]

theorem renSliceScalarMass_radius_mono (A : Finset ℝ) (w : ℝ → ℝ)
    (hw : ∀ x∈A,0≤w x) (c r s : ℝ) (hrs : r≤s) :
    renSliceScalarMass A w c r≤renSliceScalarMass A w c s := by
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.trans hrs⟩)
    (fun x hx _=>hw x (Finset.mem_filter.mp hx).1)

end
end Falconer
