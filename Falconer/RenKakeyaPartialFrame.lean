import Falconer.RenFrameSlice
import Falconer.RenKakeyaFrame
import Falconer.SmoothPatchEuclidCoords

/-! Actual fixed orthogonal-frame Kakeya for any number of families
2 ≤ m ≤ d. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 2500000

variable {m l : ℕ} {ι : Type} [Fintype ι]

def renPartialFrameCoords (b : OrthonormalBasis (Fin (m+l)) ℝ (RenKakeyaSpace (m+l))) :
    RenKakeyaSpace (m+l) ≃ᵐ ((Fin m → ℝ) × (Fin l → ℝ)) :=
  (renFrameCoords b).trans (patchJointCoords m l).toHomeomorph.toMeasurableEquiv

theorem renPartialFrameCoords_measurePreserving
    (b : OrthonormalBasis (Fin (m+l)) ℝ (RenKakeyaSpace (m+l))) :
    MeasurePreserving (renPartialFrameCoords b) :=
  (patchJointCoords_measurePreserving m l).comp (renFrameCoords_measurePreserving b)

theorem renPartialFrame_tube_subset
    (b : OrthonormalBasis (Fin (m+l)) ℝ (RenKakeyaSpace (m+l)))
    (i : Fin m) (a w x : RenKakeyaSpace (m+l))
    (hw : w = b (Fin.castAdd l i) ∨ w = -(b (Fin.castAdd l i)))
    (hx : x ∈ renAnchorTube w a 1) :
    renPartialFrameCoords b x ∈
      renFrameEnvelope i (renPartialFrameCoords b a).1 ×ˢ renFrameCrossBox (renPartialFrameCoords b a).2 := by
  have h := renFrameEnvelope_mem.mp (renFrame_tube_subset b (Fin.castAdd l i) a w x hw hx)
  apply mem_prod.mpr
  constructor
  · apply renFrameEnvelope_mem.mpr
    intro j hj
    change |(patchJointCoords m l (renFrameCoords b x)).1 j-(patchJointCoords m l (renFrameCoords b a)).1 j| ≤ 1
    simp only [patchJointCoords_fst]
    apply h
    intro he
    apply hj
    exact Fin.ext (congrArg (fun k : Fin (m+l) => k.val) he)
  · apply renFrameCrossBox_mem.mpr
    intro j
    change |(patchJointCoords m l (renFrameCoords b x)).2 j-(patchJointCoords m l (renFrameCoords b a)).2 j| ≤ 1
    simp only [patchJointCoords_snd]
    apply h
    intro he
    have hf := congrArg (fun k : Fin (m+l) => k.val) he
    change m+j.val = i.val at hf
    have hi := i.isLt
    omega

theorem renPartialFrame_wedge_eq_one
    (b : OrthonormalBasis (Fin (m+l)) ℝ (RenKakeyaSpace (m+l)))
    (w : Fin m → RenKakeyaSpace (m+l))
    (hw : ∀ i, w i = b (Fin.castAdd l i) ∨ w i = -(b (Fin.castAdd l i))) :
    renKakeyaWedge w = 1 := by
  have hs (i : Fin m) : ∃ s : ℝ, (s=1 ∨ s = -1) ∧ w i = s•b (Fin.castAdd l i) := by
    rcases hw i with hi | hi
    · exact ⟨1,Or.inl rfl,by simpa using hi⟩
    · exact ⟨-1,Or.inr rfl,by simpa using hi⟩
  choose s hs hs' using hs
  rw [show w = (fun i => s i•b (Fin.castAdd l i)) from funext hs',renKakeyaWedge_signed _ _ hs]
  apply renKakeyaWedge_orthonormal
  · intro i j hij
    have h : Fin.castAdd l i ≠ Fin.castAdd l j := fun he => hij (Fin.ext (congrArg (fun k : Fin (m+l) => k.val) he))
    simpa [h] using (orthonormal_iff_ite.mp b.orthonormal) (Fin.castAdd l i) (Fin.castAdd l j)
  · exact fun i => b.orthonormal.norm_eq_one (Fin.castAdd l i)

theorem renPartialFrame_sum_bound
    (b : OrthonormalBasis (Fin (m+l)) ℝ (RenKakeyaSpace (m+l)))
    (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace (m+l))
    (hw : ∀ i t, t ∈ T i → w t = b (Fin.castAdd l i) ∨ w t = -(b (Fin.castAdd l i)))
    (x : RenKakeyaSpace (m+l)) :
    renKakeyaSum T a w 1 x ≤
      ∏ i, renFrameSliceCount T (fun t => (renPartialFrameCoords b (a t)).1)
        (fun t => (renPartialFrameCoords b (a t)).2) i (renPartialFrameCoords b x) := by
  unfold renKakeyaSum renFrameSliceCount
  calc
    _ ≤ ∑ f ∈ renKakeyaTuples T, ∏ i, (renFrameEnvelope i (renPartialFrameCoords b (a (f i))).1 ×ˢ
        renFrameCrossBox (renPartialFrameCoords b (a (f i))).2).indicator
        (fun _ => (1:ℝ≥0∞)) (renPartialFrameCoords b x) := by
      apply Finset.sum_le_sum
      intro f hf
      have hTf := (mem_renKakeyaTuples T f).mp hf
      have hW := renPartialFrame_wedge_eq_one b (fun i => w (f i)) (fun i => hw i _ (hTf i))
      by_cases hx : x ∈ renKakeyaTupleTube a w 1 f
      · rw [Set.indicator_of_mem hx,hW]
        have he (i : Fin m) : (renFrameEnvelope i (renPartialFrameCoords b (a (f i))).1 ×ˢ
            renFrameCrossBox (renPartialFrameCoords b (a (f i))).2).indicator
            (fun _ => (1:ℝ≥0∞)) (renPartialFrameCoords b x) = 1 :=
          Set.indicator_of_mem (renPartialFrame_tube_subset b i _ _ _ (hw i _ (hTf i)) (mem_iInter.mp hx i)) _
        simp [he]
      · rw [Set.indicator_of_not_mem hx]; exact bot_le
    _ = _ := by
      rw [renKakeyaTuples_eq_piFinset]
      exact (Finset.prod_univ_sum T (fun i t => (renFrameEnvelope i (renPartialFrameCoords b (a t)).1 ×ˢ
        renFrameCrossBox (renPartialFrameCoords b (a t)).2).indicator (fun _ => (1:ℝ≥0∞))
          (renPartialFrameCoords b x))).symm

theorem renCarberyValdimarsson_partial_frame (n l : ℕ)
    (b : OrthonormalBasis (Fin (n+2+l)) ℝ (RenKakeyaSpace (n+2+l)))
    (T : Fin (n+2) → Finset ι) (a w : ι → RenKakeyaSpace (n+2+l))
    (hw : ∀ i t, t ∈ T i → w t = b (Fin.castAdd l i) ∨ w t = -(b (Fin.castAdd l i))) :
    (∫⁻ x, renKakeyaExpression T a w 1 x) ≤
      (2:ℝ≥0∞)^(n+2+l)*∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent (n+2)) := by
  let p : ℝ := 1/((n:ℝ)+1)
  have hp : 0 ≤ p := by positivity
  have he : renKakeyaExponent (n+2) = p := by unfold renKakeyaExponent p; push_cast; ring
  let F := fun z : (Fin (n+2) → ℝ) × (Fin l → ℝ) =>
    ∏ i, renFrameSliceCount T (fun t => (renPartialFrameCoords b (a t)).1)
      (fun t => (renPartialFrameCoords b (a t)).2) i z^p
  have hb : ∀ x, renKakeyaExpression T a w 1 x ≤ F (renPartialFrameCoords b x) := by
    intro x
    unfold renKakeyaExpression
    rw [he]
    change _ ≤ ∏ i, renFrameSliceCount T (fun t => (renPartialFrameCoords b (a t)).1)
      (fun t => (renPartialFrameCoords b (a t)).2) i (renPartialFrameCoords b x)^p
    rw [ENNReal.prod_rpow_of_nonneg hp]
    exact ENNReal.rpow_le_rpow (renPartialFrame_sum_bound b T a w hw x) hp
  calc
    _ ≤ ∫⁻ x, F (renPartialFrameCoords b x) := lintegral_mono hb
    _ = ∫⁻ z, F z := (MeasurePreserving.lintegral_map_equiv F (renPartialFrameCoords b)
      (renPartialFrameCoords_measurePreserving b)).symm
    _ ≤ _ := by rw [he]; exact renFrameSlice_global n l T _ _

end
end Falconer
