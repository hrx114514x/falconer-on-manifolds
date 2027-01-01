import Falconer.RenGraphCoarseImage

namespace Falconer
noncomputable section
open Classical Set Metric
namespace RenGraphNetTube
variable {d : ℕ}

theorem coarseTag_same_parent_index {δ Δ : ℝ} (hδ : 0<δ) (hΔ : 0<Δ)
    (T U : RenGraphNetTube d) (hT : T.canonical) (hU : U.canonical)
    (he : T.coarseTag δ Δ=U.coarseTag δ Δ) :
    T.chart=U.chart ∧ ∀ i, |(T.slope i:ℝ)-(U.slope i:ℝ)|≤2*Δ/δ ∧
      |(T.intercept i:ℝ)-(U.intercept i:ℝ)|≤2*Δ/δ := by
  have hc' : (T.coarseTag δ Δ).chart=(U.coarseTag δ Δ).chart := congrArg RenGraphNetTube.chart he
  have hc : T.chart=U.chart := hc'
  refine ⟨hc,?_⟩
  intro i
  by_cases hi : i=T.chart
  · subst i
    have h1 := hT.1
    have h2 := hT.2
    have h3 := hU.1
    have h4 := hU.2
    rw [hc] at h1 h2 ⊢
    simp [h1,h2,h3,h4,show 0≤2*Δ/δ by positivity]
  · have hu : i≠U.chart := by rwa [← hc]
    have hs1 := coarseTag_sl_error (δ:=δ) hΔ T i
    have hs2 := coarseTag_sl_error (δ:=δ) hΔ U i
    have hi1 := coarseTag_it_error (δ:=δ) hΔ T i
    have hi2 := coarseTag_it_error (δ:=δ) hΔ U i
    rw [←he] at hs2 hi2
    have hs := abs_sub ((T.coarseTag δ Δ).sl Δ i-U.sl δ i)
      ((T.coarseTag δ Δ).sl Δ i-T.sl δ i)
    have hit := abs_sub ((T.coarseTag δ Δ).it Δ i-U.it δ i)
      ((T.coarseTag δ Δ).it Δ i-T.it δ i)
    rw [show _ - _ = T.sl δ i-U.sl δ i by ring] at hs
    rw [show _ - _ = T.it δ i-U.it δ i by ring] at hit
    have hs' : |T.sl δ i-U.sl δ i|≤2*Δ := by linarith
    have hi' : |T.it δ i-U.it δ i|≤2*Δ := by linarith
    simp only [sl,it,hi,hu,if_false,← mul_sub,abs_mul,abs_of_pos hδ] at hs' hi'
    exact ⟨(le_div_iff₀ hδ).mpr (by linarith [hs']),
      (le_div_iff₀ hδ).mpr (by linarith [hi'])⟩

/-- Actual fine parameter multiplicity over a fixed parent. The
integer slope and intercept identities, not arbitrary labels, enforce
the fixed-dimensional capacity (1+Δ/δ)^(2d). -/
theorem coarseTag_fibre_card {δ Δ : ℝ} (hδ : 0<δ) (hΔ : 0<Δ)
    (T : Finset (RenGraphNetTube d)) (U : RenGraphNetTube d)
    (hT : ∀ t∈T, t.canonical) :
    ((T.filter fun t => t.coarseTag δ Δ=U).card)≤(2*⌈2*Δ/δ⌉₊+1)^(2*d) := by
  let F := T.filter fun t => t.coarseTag δ Δ=U
  by_cases hf : F.Nonempty
  · obtain ⟨t₀,ht₀⟩ := hf
    let A := F.image RenGraphNetTube.slope
    let V := F.image RenGraphNetTube.intercept
    have hbox (t : RenGraphNetTube d) (ht : t∈F) :
        t.chart=t₀.chart ∧ ∀ i, |(t.slope i:ℝ)-(t₀.slope i:ℝ)|≤2*Δ/δ ∧
          |(t.intercept i:ℝ)-(t₀.intercept i:ℝ)|≤2*Δ/δ := by
      obtain ⟨htT,he⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht₀T,he₀⟩ := Finset.mem_filter.mp ht₀
      exact coarseTag_same_parent_index hδ hΔ t t₀ (hT t htT) (hT t₀ ht₀T) (he.trans he₀.symm)
    have hA : A.card≤(2*⌈2*Δ/δ⌉₊+1)^d := by
      apply index_box_card A t₀.slope
      intro z hz i
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact ((hbox t ht).2 i).1.trans (Nat.le_ceil _)
    have hV : V.card≤(2*⌈2*Δ/δ⌉₊+1)^d := by
      apply index_box_card V t₀.intercept
      intro z hz i
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact ((hbox t ht).2 i).2.trans (Nat.le_ceil _)
    have hF : F.card≤(A ×ˢ V).card := by
      apply Finset.card_le_card_of_injOn (fun t => (t.slope,t.intercept))
      · intro t ht
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ht,Finset.mem_image_of_mem _ ht⟩
      · intro t ht s hs heq
        have hchart := (hbox t ht).1.trans (hbox s hs).1.symm
        cases t
        cases s
        simp_all
    calc
      _ ≤ _ := hF
      _ = A.card*V.card := Finset.card_product _ _
      _ ≤ _ := by rw [show 2*d=d+d by omega,pow_add]; exact Nat.mul_le_mul hA hV
  · simp [F,Finset.not_nonempty_iff_eq_empty.mp hf] at *

end RenGraphNetTube
end
end Falconer
