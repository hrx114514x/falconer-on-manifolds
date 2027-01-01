import Falconer.RenBushActualFreeze
import Falconer.RenKakeyaAddress

/-! Exact freeze-to-occupied-cube count. The original relation supplies
both near-axis points and retained tube witnesses, while an injective
physical point-to-cell assignment preserves the finite cardinal. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d j m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Combine the actual rich-bush tuple freeze with the actual half-open
Kakeya volume bound. This theorem has no abstract witness-tuple or
wedge premise. The only deep input is the indicated unit CV bound. -/
theorem renBushKakeya_actual_freeze
    (C : FrostmanCube d) (P : Finset (RenKakeyaSpace d)) (T : Finset ι)
    (R : RenKakeyaSpace d → ι → Prop) [DecidableRel R]
    (Far : RenKakeyaSpace d → RenKakeyaSpace d → Prop) [DecidableRel Far]
    (hP : P.Nonempty)
    (addr : RenKakeyaSpace d → List (Fin d → Bool))
    (hinj : Set.InjOn addr (↑P : Set (RenKakeyaSpace d)))
    (hdepth : ∀ p ∈ P,(addr p).length=j)
    (haddr : ∀ p ∈ P, patchEuclidCoords d p ∈ (C.descend (addr p)).carrier)
    (hm : 2 ≤ m) (hd : m-1 ≤ Module.finrank ℝ (RenKakeyaSpace d))
    (r B D L : ℝ) (hB0 : 0 ≤ B) (hr : 0 < r) (hD : 0 < D) (hL : 0 < L)
    (hB : ∀ p ∈ renBushCenters P T R, B ≤ ((renBushActualNeighbors P T R Far p).card:ℝ))
    (hplate : ∀ p ∈ renBushCenters P T R, ∀ V : Submodule ℝ (RenKakeyaSpace d),
      Module.finrank ℝ V = m-1 →
      ((renBushPlateBand (renBushPcut P T R) p r V).card:ℝ) ≤ B/2)
    (hdiam : ∀ p ∈ P, ∀ q ∈ P, ‖q-p‖ ≤ D)
    (axis origin : ι → RenKakeyaSpace d) (hunit : ∀ t, ‖axis t‖ = 1)
    (hhit : ∀ p ∈ P, ∀ t ∈ T, R p t →
      p ∈ renAnchorTube (axis t) (origin t) (L*(C.side/2^j)))
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*(4*(L*(C.side/2^j))/r)) ≤ (r/D)^(2*m)/2)
    (M : ℕ) (hdegrees : ∀ p ∈ P, (T.filter (R p)).card ≤ M)
    (K : ℝ≥0∞) (hCV : renCarberyValdimarssonUnitBound d m K) :
    ∃ q : Fin m → RenKakeyaSpace d, (∀ i, q i ∈ P) ∧
      ((renBushCenters P T R).card:ℝ)*(B/2)^m ≤
        ((renBushFrozenBase P T R Far r q).card:ℝ)*(P.card:ℝ)^m ∧
      ((renBushFrozenBase P T R Far r q).card:ℝ≥0∞) ≤
        (K*ENNReal.ofReal (L+Real.sqrt d)^d*(M:ℝ≥0∞)^((m:ℝ)/((m:ℝ)-1))) /
          (ENNReal.ofReal ((r/D)^m/2))^(renKakeyaExponent m) := by
  classical
  let δ := L*(C.side/2^j)
  have hδ : 0 ≤ δ := mul_nonneg hL.le (div_nonneg C.pos.le (by positivity))
  have hline : ∀ p ∈ P, ∀ t ∈ T, R p t →
      ∃ a : ℝ, ‖p-(origin t+a • axis t)‖ ≤ δ := by
    intro p hp t ht hR
    exact (renAnchorTube_iff_physical _ _ _ δ (hunit t)).mp (hhit p hp t ht hR)
  obtain ⟨q,hq,hcount,hvalid⟩ := renBushActual_freeze_axes P T R Far hP r B D δ hB0 hr hD hδ m
    (by omega) hd hB hplate hdiam axis origin (fun t _ => hunit t) hline hsmall
  let V := renBushFrozenBase P T R Far r q
  let A := V.image addr
  let Tfam := fun i => T.filter (R (q i))
  have hVsub : V ⊆ P := by intro p hp; exact (hvalid p hp).1
  have hCard : A.card = V.card := Finset.card_image_of_injOn (hinj.mono (by exact hVsub))
  have hAd : ∀ a ∈ A, a.length = j := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact hdepth p (hVsub hp)
  have hFam : ∀ i, (Tfam i).card ≤ M := fun i => hdegrees _ (hq i)
  have hAt : ∀ a ∈ A, ∃ f : Fin m → ι,
      (∀ i,f i ∈ Tfam i) ∧
      (∀ i, ∃ x : RenKakeyaSpace d, patchEuclidCoords d x ∈ (C.descend a).carrier ∧
        x ∈ renAnchorTube (axis (f i)) (origin (f i)) (L*(C.side/2^j))) ∧
      (((r/D)^m)/2)^2 ≤ (renGram (fun i => axis (f i))).det := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hpP,f,hf,hgram⟩ := hvalid p hp
    exact ⟨f,fun i => Finset.mem_filter.mpr ⟨(hf i).1,(hf i).2.2.2⟩,
      fun i => ⟨p,haddr p hpP,hhit p hpP (f i) (hf i).1 (hf i).2.2.1⟩,hgram⟩
  refine ⟨q,hq,hcount,?_⟩
  have hK := C.renKakeya_count_of_gram_addresses j A hAd Tfam origin axis hunit hm L hL
    ((r/D)^m/2) (by positivity) K hCV M hFam hAt
  rw [hCard] at hK
  exact hK

end
end FrostmanCube
end Falconer
