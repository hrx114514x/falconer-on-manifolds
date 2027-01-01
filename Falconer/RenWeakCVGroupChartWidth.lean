import Falconer.RenWeakCVTubeChart
import Falconer.RenWeakCVNetPacking

namespace Falconer
noncomputable section
open Set Metric MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 2000000

/-- One occupied net group gives an actual bounded chart for discrete
grid induction, with unchanged original tube labels and all original
center/tube hits. Its base-fibre multiplicity is bounded independently
of the tube labels. -/
theorem renWeakCV_group_chart_width {m l : ℕ} {ι : Type*}
    (P : Finset (RenKakeyaSpace (m+l))) (T : Fin m → Finset ι)
    (a v : ι → RenKakeyaSpace (m+l)) (q : Fin m → RenKakeyaSpace (m+l))
    {D η δ B R W : ℝ} (hD : 0 < D) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hB : 0 ≤ B) (hR : 1 ≤ R) (hW : 1 ≤ W)
    (hq : ∀ i, ‖q i‖=1) (hGram : D^2 ≤ (renGram q).det)
    (hsmall : 2*(((m+l:ℕ):ℝ)*((m+l).factorial:ℝ)/D)*η*R ≤ 1)
    (hP : ∀ p ∈ P, ‖p‖ ≤ B)
    (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → δ ≤ dist p p')
    (hhit : ∀ p ∈ P, ∀ i, ∃ t ∈ T i, ‖v t-q i‖ ≤ η ∧
      ‖renPerpendicular (v t) (p-a t)‖ ≤ W*δ) :
    let C := ((m+l:ℕ):ℝ)*((m+l).factorial:ℝ)/D
    ∃ G : RenKakeyaSpace (m+l) →L[ℝ] (Fin (m+l) → ℝ),
    ∃ U : Fin m → Finset ι,
      Function.Injective G ∧
      (∀ i, U i ⊆ T i) ∧
      (∀ p ∈ P, ‖G p‖ ≤ C*B) ∧
      (∀ i t, t ∈ U i → ∀ j, j≠Fin.castAdd l i →
        R*|G (v t) j| ≤ |G (v t) (Fin.castAdd l i)|) ∧
      (∀ p ∈ P, ∀ i, ∃ t ∈ U i, ∃ τ : ℝ, ∀ j,
        |G p j-(G (a t) j+τ*G (v t) j)| ≤ 2*C*(W*δ)) ∧
      (∀ Q : Finset (RenKakeyaSpace (m+l)), Q ⊆ P →
        ∀ z : Fin (m+l) → ℝ, ∀ w : ℝ, 0 ≤ w →
        (∀ p ∈ Q, ∀ i, |G p i-z i| ≤ w) →
        (Q.card:ℝ) ≤ (2*(((m+l:ℕ):ℝ)*w)/δ+1)^(m+l)) := by
  dsimp only
  let C := ((m+l:ℕ):ℝ)*((m+l).factorial:ℝ)/D
  obtain ⟨F,G,hFG,hGq,hF,hG⟩ := renWeakCV_normalize_frame q hq hD hGram
  let U := fun i => (T i).filter (fun t => ‖v t-q i‖ ≤ η)
  refine ⟨G,U,Function.LeftInverse.injective hFG,fun i => Finset.filter_subset _ _,?_,?_,?_,?_⟩
  · intro p hp
    exact (G.le_opNorm p).trans (mul_le_mul hG (hP p hp) (norm_nonneg _) (by positivity))
  · intro i t ht j hj
    have ht' := (Finset.mem_filter.mp ht).2
    have hz : ‖renPerpendicular (v t) (a t-a t)‖ ≤ W*δ := by
      simp [renPerpendicular]; positivity
    exact (renWeakCV_actual_near_tube G (v t) (q i) (a t) (a t)
      (Fin.castAdd l i) hG hη (by positivity : 0 ≤ W*δ) hR (hGq i) ht' hsmall hz).1 j hj
  · intro p hp i
    obtain ⟨t,ht,hv,hh⟩ := hhit p hp i
    exact ⟨t,Finset.mem_filter.mpr ⟨ht,hv⟩,
      (renWeakCV_actual_near_tube G (v t) (q i) (a t) p
        (Fin.castAdd l i) hG hη (by positivity : 0 ≤ W*δ) hR (hGq i) hv hsmall hh).2⟩
  · intro Q hQ z w hw hcell
    have H := renWeakCV_transformed_cell_packing volume F Q G z
      (show 0 ≤ ((m+l:ℕ):ℝ) by positivity) hw hδ hF
      (fun p _ => hFG p) hcell (fun p hp p' hp' hne => hsep p (hQ hp) p' (hQ hp') hne)
    simpa [RenKakeyaSpace] using H

end
end Falconer
