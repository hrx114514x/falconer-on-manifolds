import Falconer.RenKakeyaGram

/-! Transport the exact Kakeya count to the raw occupied half-open
addresses already used by the incidence sampler. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical

namespace FrostmanCube

variable {d j m : ℕ}

def renKakeyaLeaves (P : Finset (List (Fin d → Bool)))
    (hdepth : ∀ p ∈ P, p.length = j) : Finset (GridLeaf d j) :=
  P.attach.image (fun p => ⟨p.val,hdepth p.val p.property⟩)

theorem renKakeyaLeaves_mem (P : Finset (List (Fin d → Bool)))
    (hdepth : ∀ p ∈ P, p.length = j) (p : GridLeaf d j) :
    p ∈ renKakeyaLeaves P hdepth ↔ p.val ∈ P := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    rw [← he]
    exact q.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨p.val,h⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem renKakeyaLeaves_card (P : Finset (List (Fin d → Bool)))
    (hdepth : ∀ p ∈ P, p.length = j) :
    (renKakeyaLeaves P hdepth).card = P.card := by
  unfold renKakeyaLeaves
  rw [Finset.card_image_of_injective]
  · simp
  · intro p q h
    apply Subtype.ext
    exact congrArg (fun a : GridLeaf d j => a.val) h

/-- The witness tube can intersect each assigned raw cube at its own
actual point. The finite count never requires resampling or a common
center lying exactly in all original tubes. -/
theorem renKakeya_count_of_gram_addresses {ι : Type} [Fintype ι]
    (C : FrostmanCube d) (j : ℕ)
    (P : Finset (List (Fin d → Bool))) (hdepth : ∀ p ∈ P, p.length = j)
    (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace d)
    (hw : ∀ t, ‖w t‖ = 1) (hm : 2 ≤ m) (L : ℝ) (hL : 0 < L)
    (Δ : ℝ) (hΔ : 0 < Δ) (K : ℝ≥0∞)
    (hCV : renCarberyValdimarssonUnitBound d m K)
    (M : ℕ) (hM : ∀ i, (T i).card ≤ M)
    (hhit : ∀ p ∈ P, ∃ f : Fin m → ι,
      (∀ i, f i ∈ T i) ∧
      (∀ i, ∃ x : RenKakeyaSpace d,
        patchEuclidCoords d x ∈ (C.descend p).carrier ∧
        x ∈ renAnchorTube (w (f i)) (a (f i)) (L*(C.side/2^j))) ∧
      Δ^2 ≤ (renGram (fun i => w (f i))).det) :
    (P.card:ℝ≥0∞) ≤
      (K*ENNReal.ofReal (L+Real.sqrt d)^d*(M:ℝ≥0∞)^((m:ℝ)/((m:ℝ)-1))) /
        (ENNReal.ofReal Δ)^(renKakeyaExponent m) := by
  rw [← renKakeyaLeaves_card P hdepth]
  apply C.renKakeya_count_of_gram_unit_CV _ T a w hw hm L hL Δ hΔ K hCV M hM
  intro p hp
  obtain ⟨f,hf,hx,hgram⟩ := hhit p.val ((renKakeyaLeaves_mem P hdepth p).mp hp)
  exact ⟨f,hf,fun i => by
    obtain ⟨x,hxc,hxt⟩ := hx i
    exact ⟨x,hxc,hxt⟩,hgram⟩

end FrostmanCube
end
end Falconer
