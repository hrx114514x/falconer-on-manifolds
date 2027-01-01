import Falconer.RenNetOccupancy
import Falconer.RenDistinctTubes

/-! A genuinely separated representative set, obtained from the original
finite draw without moving any point. Occupancy is still measured on labels,
so repeated values cannot inflate the geometric point count. -/
namespace Falconer
noncomputable section
open Classical Set Metric

theorem renSampleOccupancy_filter {X : Type*} {n : ℕ} (S : Set X) (x : Fin n → X) :
    renSampleOccupancy S x = (Finset.univ.filter fun i => x i ∈ S).card := by
  classical
  unfold renSampleOccupancy
  rw [Fintype.card_subtype]

variable {X : Type*} [PseudoMetricSpace X]

/-- A maximal separated subset of the image of a finite sample is also
a cover of the full original sample. Distances equal to δ are permitted
in the covering and are not required to be strictly separated. -/
theorem ren_actual_separated_sample {n : ℕ} (x : Fin n → X) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∃ S : Finset X,
      (∀ z ∈ S, ∃ i, x i = z) ∧
      (∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ < dist y z) ∧
      (∀ i, ∃ z ∈ S, dist (x i) z ≤ δ) := by
  classical
  let A := Finset.univ.image x
  let sep (S : Finset X) := ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ < dist y z
  let F := A.powerset.filter sep
  have hF : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp),by simp [sep]⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hSA : S ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hsep : sep S := (Finset.mem_filter.mp hS).2
  refine ⟨S,?_,hsep,?_⟩
  · intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hSA hz)
    exact ⟨i,hi⟩
  · intro i
    by_contra hbad
    have hnot : x i ∉ S := fun hi => hbad ⟨x i,hi,by simpa⟩
    have hfar (z : X) (hz : z ∈ S) : δ < dist (x i) z :=
      lt_of_not_ge fun hh => hbad ⟨z,hz,hh⟩
    have hsep' : sep (insert (x i) S) := by
      intro y hy z hz hne
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hfar z (Finset.mem_of_mem_insert_of_ne hz hne.symm)
      · rcases Finset.mem_insert.mp hz with rfl|hz
        · rw [dist_comm]; exact hfar y hy
        · exact hsep y hy z hz hne
    have hmem : insert (x i) S ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hSA⟩),hsep'⟩
    have hc := hmax _ hmem
    rw [Finset.card_insert_of_not_mem hnot] at hc
    omega

/-- Count the actual geometric points in any test set using original
labels. In particular the count is valid for all Borel or non-Borel tests
and does not depend on any extra measure normalization. -/
theorem ren_actual_sample_count {n : ℕ} (x : Fin n → X)
    (S : Finset X) (hS : ∀ z ∈ S, ∃ i, x i = z) (B : Set X) :
    (S.filter (fun z => z ∈ B)).card ≤ renSampleOccupancy B x := by
  classical
  rw [renSampleOccupancy_filter]
  apply (Finset.card_le_card (show _ ⊆ ((Finset.univ.filter fun i => x i ∈ B).image x) from ?_)).trans
    Finset.card_image_le
  intro z hz
  obtain ⟨hS',hB⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,hi⟩ := hS z hS'
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi ▸ hB⟩,hi⟩

/-- A covering by δ-balls and a label occupancy cap give the true
cardinality lower bound for the selected points. -/
theorem ren_actual_sample_lower {n : ℕ} (x : Fin n → X)
    (S : Finset X) (δ L : ℝ) (hL : 0 ≤ L)
    (hcover : ∀ i, ∃ z ∈ S, dist (x i) z ≤ δ)
    (hcap : ∀ z ∈ S, (renSampleOccupancy (closedBall z δ) x : ℝ) ≤ L) :
    (n:ℝ) ≤ S.card * L := by
  classical
  choose f hf hdist using hcover
  have hsub : (Finset.univ : Finset (Fin n)).image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hf i
  have hfib (z : X) (hz : z ∈ (Finset.univ : Finset (Fin n)).image f) :
      (((Finset.univ : Finset (Fin n)).filter (fun i => f i = z)).card : ℝ) ≤ L := by
    have hle : ((Finset.univ : Finset (Fin n)).filter (fun i => f i = z)).card ≤
        (Finset.univ.filter fun i => x i ∈ closedBall z δ).card := by
      apply Finset.card_le_card
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      have hh := hdist i
      rw [he] at hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_closedBall.mpr hh⟩
    rw [← renSampleOccupancy_filter] at hle
    exact (by exact_mod_cast hle : (_:ℝ) ≤ _).trans (hcap z (hsub hz))
  have h := ren_card_le_image_mul (Finset.univ : Finset (Fin n)) f L hfib
  calc
    (n:ℝ) ≤ ((Finset.univ : Finset (Fin n)).image f).card * L := by simpa using h
    _ ≤ S.card * L := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hL

/-- Both multiplicative losses are explicit: one from the fine-scale
multiplicity bound and one from the larger-scale occupancy count.
The resulting relative point counting inequality is the prepared
separated-point condition in the Ren incidence adapter. -/
theorem ren_actual_sample_relative {n : ℕ} (x : Fin n → X)
    (S : Finset X) (hS : ∀ z ∈ S, ∃ i, x i = z) (B : Set X)
    {δ u C b r : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hLower : (n:ℝ) ≤ S.card * (C*δ^(-4*u)))
    (hUpper : (renSampleOccupancy B x : ℝ) ≤ C*δ^(-4*u)*(n:ℝ)*r^b) :
    (((S.filter (fun z => z ∈ B)).card : ℝ)) ≤
      C^2*δ^(-8*u)*(S.card:ℝ)*r^b := by
  classical
  have hcount := ren_actual_sample_count x S hS B
  calc
    _ ≤ (renSampleOccupancy B x : ℝ) := by exact_mod_cast hcount
    _ ≤ C*δ^(-4*u)*(n:ℝ)*r^b := hUpper
    _ ≤ C*δ^(-4*u)*((S.card:ℝ)*(C*δ^(-4*u)))*r^b := by gcongr
    _ = _ := by
      rw [show -8*u = (-4*u)+(-4*u) by ring,Real.rpow_add hδ]
      ring

end
end Falconer
