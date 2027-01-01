import Falconer.RenGraphCoarseGeometry

namespace Falconer
noncomputable section
open Classical Set Metric
namespace RenGraphNetTube
variable {d : ℕ}

/-- At dyadic coarse scale the boundary slopes ±2 are actual mesh
points. Rounding down therefore preserves the exact canonical slope
box required by the dual-nice definition. -/
theorem coarseTag_dyadic_sl_bound (δ : ℝ) (N : ℕ) (T : RenGraphNetTube d)
    (hs : ∀ i, |T.sl δ i|≤2) :
    ∀ i, |(T.coarseTag δ (renDepthRadius N)).sl (renDepthRadius N) i|≤2 := by
  let Δ := renDepthRadius N
  have hΔ : 0<Δ := renDepthRadius_pos N
  let K : ℤ := 2^(N+1)
  have hK : (K:ℝ)*Δ=2 := by
    dsimp only [K,Δ]
    push_cast
    unfold renDepthRadius
    rw [pow_succ,inv_pow]
    field_simp
  intro i
  by_cases hi : i=T.chart
  · simp [sl,coarseTag,hi]
  · simp only [coarseTag,sl,hi,if_false]
    have hlow : -(K:ℝ)≤δ*(T.slope i:ℝ)/Δ := by
      apply (le_div_iff₀ hΔ).mpr
      have hh := (abs_le.mp (hs i)).1
      simp only [sl,hi,if_false] at hh
      calc
        _ = -2 := by rw [neg_mul,hK]
        _ ≤ _ := hh
    have hhigh : δ*(T.slope i:ℝ)/Δ≤(K:ℝ) := by
      apply (div_le_iff₀ hΔ).mpr
      have hh := (abs_le.mp (hs i)).2
      simp only [sl,hi,if_false] at hh
      rwa [hK]
    have h1 := Int.floor_mono hlow
    have h2 := Int.floor_mono hhigh
    rw [←Int.cast_neg,Int.floor_intCast] at h1
    rw [Int.floor_intCast] at h2
    have h1' : -(K:ℝ)≤(⌊δ*(T.slope i:ℝ)/Δ⌋:ℝ) := by exact_mod_cast h1
    have h2' : (⌊δ*(T.slope i:ℝ)/Δ⌋:ℝ)≤(K:ℝ) := by exact_mod_cast h2
    change |Δ*(⌊δ*(T.slope i:ℝ)/Δ⌋:ℝ)|≤2
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left h1' hΔ.le],
      by nlinarith [mul_le_mul_of_nonneg_left h2' hΔ.le]⟩

/-- The coarse families retain precisely the parent images of original
edges; these subsets are not constructed independently. -/
theorem coarse_incidence_graph {δ Δ C B : ℝ} (hδ : 0<δ) (hΔ : δ≤Δ)
    (hΔ1 : Δ≤1) (hC : 0≤C) (hB : 0≤B)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d))
    (hbound : ∀ p∈P, ∀ i, |gridPoint o δ p i|≤B)
    (hs : ∀ t∈T, ∀ i, |t.sl δ i|≤2)
    (hhit : ∀ p∈P, F p⊆T ∧ ∀ t∈F p, t.hit δ (C*δ) (gridPoint o δ p)) :
    let Pc := P.image (coarsePoint o δ Δ)
    let Tc := T.image (coarseTag δ Δ)
    let Fc := fun Q => ((P.filter fun p => coarsePoint o δ Δ p=Q).biUnion F).image (coarseTag δ Δ)
    (∀ Q∈Pc, Fc Q⊆Tc ∧ ∀ t∈Fc Q, t.hit Δ ((C+B+5)*Δ) (gridPoint o Δ Q)) ∧
    (∀ Q∈Pc, ∀ t∈Fc Q, ∃ p∈P, ∃ s∈F p,
       coarsePoint o δ Δ p=Q ∧ coarseTag δ Δ s=t) := by
  dsimp only
  constructor
  · intro Q hQ
    constructor
    · intro t ht
      obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨p,hp,hsF⟩ := Finset.mem_biUnion.mp hs'
      exact Finset.mem_image.mpr ⟨s,(hhit p (Finset.mem_filter.mp hp).1).1 hsF,rfl⟩
    · intro t ht
      obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨p,hp,hsF⟩ := Finset.mem_biUnion.mp hs'
      obtain ⟨hp,hpq⟩ := Finset.mem_filter.mp hp
      rw [← hpq]
      exact coarseTag_coarsePoint_hit hδ hΔ hΔ1 hC hB s o p (hbound p hp _)
        (hs s ((hhit p hp).1 hsF)) ((hhit p hp).2 s hsF)
  · intro Q hQ t ht
    obtain ⟨s,hs',hst⟩ := Finset.mem_image.mp ht
    obtain ⟨p,hp,hsF⟩ := Finset.mem_biUnion.mp hs'
    obtain ⟨hp,hpq⟩ := Finset.mem_filter.mp hp
    exact ⟨p,hp,s,hsF,hpq,hst⟩

end RenGraphNetTube
end
end Falconer
