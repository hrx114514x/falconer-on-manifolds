import Falconer.RenFrameEnvelope
import Falconer.RenKakeyaGram

/-! Actual multilinear Kakeya for families parallel, up to sign, to
one full orthonormal frame. The variable-axis Carbery–Valdimarsson
theorem is much stronger and is not asserted here. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 2500000

variable {m : ℕ} {ι : Type} [Fintype ι]

def renFrameCoords (b : OrthonormalBasis (Fin m) ℝ (RenKakeyaSpace m)) :
    RenKakeyaSpace m ≃ᵐ (Fin m → ℝ) :=
  b.measurableEquiv.trans (EuclideanSpace.measurableEquiv (Fin m))

theorem renFrameCoords_measurePreserving
    (b : OrthonormalBasis (Fin m) ℝ (RenKakeyaSpace m)) :
    MeasurePreserving (renFrameCoords b) :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin m)).comp b.measurePreserving_measurableEquiv

theorem renFrameCoords_apply (b : OrthonormalBasis (Fin m) ℝ (RenKakeyaSpace m))
    (x : RenKakeyaSpace m) (i : Fin m) :
    renFrameCoords b x i = ⟪b i,x⟫ := b.repr_apply_apply x i

/-- A genuine unit cylinder with one fixed orthonormal-frame direction
is contained in its width-2 coordinate envelope. -/
theorem renFrame_tube_subset (b : OrthonormalBasis (Fin m) ℝ (RenKakeyaSpace m))
    (i : Fin m) (a w x : RenKakeyaSpace m)
    (hw : w = b i ∨ w = -(b i)) (hx : x ∈ renAnchorTube w a 1) :
    renFrameCoords b x ∈ renFrameEnvelope i (renFrameCoords b a) := by
  apply renFrameEnvelope_mem.mpr
  intro j hj
  have hor : ⟪b j,w⟫ = 0 := by
    have he : ⟪b j,b i⟫ = 0 := by
      simpa [hj] using (orthonormal_iff_ite.mp b.orthonormal) j i
    rcases hw with hw | hw
    · rwa [hw]
    · rw [hw,inner_neg_right,he,neg_zero]
  rw [renFrameCoords_apply,renFrameCoords_apply,← inner_sub_right]
  have he : ⟪b j,renPerpendicular w (x-a)⟫ = ⟪b j,x-a⟫ := by
    rw [renPerpendicular,inner_sub_right,real_inner_smul_right,hor,mul_zero,sub_zero]
  rw [← he]
  calc
    _ ≤ ‖b j‖*‖renPerpendicular w (x-a)‖ := abs_real_inner_le_norm _ _
    _ = ‖renPerpendicular w (x-a)‖ := by rw [b.orthonormal.norm_eq_one j,one_mul]
    _ ≤ 1 := hx

theorem renFrame_wedge_eq_one (b : OrthonormalBasis (Fin m) ℝ (RenKakeyaSpace m))
    (w : Fin m → RenKakeyaSpace m)
    (hw : ∀ i, w i = b i ∨ w i = -(b i)) :
    renKakeyaWedge w = 1 := by
  have hs (i : Fin m) : ∃ s : ℝ, (s=1 ∨ s = -1) ∧ w i = s•b i := by
    rcases hw i with hi | hi
    · exact ⟨1,Or.inl rfl,by simpa using hi⟩
    · exact ⟨-1,Or.inr rfl,by simpa using hi⟩
  choose s hs hs' using hs
  rw [show w = (fun i => s i•b i) from funext hs',renKakeyaWedge_signed _ _ hs]
  apply renKakeyaWedge_orthonormal
  · intro i j hij
    simpa [hij] using (orthonormal_iff_ite.mp b.orthonormal) i j
  · exact b.orthonormal.norm_eq_one

theorem renKakeyaTuples_eq_piFinset (T : Fin m → Finset ι) :
    renKakeyaTuples T = Fintype.piFinset T := by
  ext f
  rw [mem_renKakeyaTuples,Fintype.mem_piFinset]

theorem renFrame_sum_bound (b : OrthonormalBasis (Fin m) ℝ (RenKakeyaSpace m))
    (T : Fin m → Finset ι) (a w : ι → RenKakeyaSpace m)
    (hw : ∀ i t, t ∈ T i → w t = b i ∨ w t = -(b i))
    (x : RenKakeyaSpace m) :
    renKakeyaSum T a w 1 x ≤
      ∏ i, renFrameCount T (fun t => renFrameCoords b (a t)) i (renFrameCoords b x) := by
  unfold renKakeyaSum renFrameCount
  calc
    _ ≤ ∑ f ∈ renKakeyaTuples T, ∏ i, (renFrameEnvelope i (renFrameCoords b (a (f i)))).indicator
        (fun _ => (1:ℝ≥0∞)) (renFrameCoords b x) := by
      apply Finset.sum_le_sum
      intro f hf
      have hTf := (mem_renKakeyaTuples T f).mp hf
      have hW := renFrame_wedge_eq_one b (fun i => w (f i)) (fun i => hw i _ (hTf i))
      by_cases hx : x ∈ renKakeyaTupleTube a w 1 f
      · rw [Set.indicator_of_mem hx,hW]
        have he (i : Fin m) : (renFrameEnvelope i (renFrameCoords b (a (f i)))).indicator
            (fun _ => (1:ℝ≥0∞)) (renFrameCoords b x) = 1 :=
          Set.indicator_of_mem (renFrame_tube_subset b i _ _ _ (hw i _ (hTf i)) (mem_iInter.mp hx i)) _
        simp [he]
      · rw [Set.indicator_of_not_mem hx]; exact bot_le
    _ = _ := by
      rw [renKakeyaTuples_eq_piFinset]
      exact (Finset.prod_univ_sum T (fun i t => (renFrameEnvelope i (renFrameCoords b (a t))).indicator (fun _ => (1:ℝ≥0∞)) (renFrameCoords b x))).symm

/-- Full-dimensional orthonormal-frame families satisfy the actual
unit-cylinder weighted Kakeya inequality with the fixed constant
2^d. This proves a genuine higher-m special case using Finner. -/
theorem renCarberyValdimarsson_frame (n : ℕ)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (RenKakeyaSpace (n+2)))
    (T : Fin (n+2) → Finset ι) (a w : ι → RenKakeyaSpace (n+2))
    (hw : ∀ i t, t ∈ T i → w t = b i ∨ w t = -(b i)) :
    (∫⁻ x, renKakeyaExpression T a w 1 x) ≤
      (2:ℝ≥0∞)^(n+2)*∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent (n+2)) := by
  let p : ℝ := 1/((n:ℝ)+1)
  have hp : 0 ≤ p := by positivity
  have he : renKakeyaExponent (n+2) = p := by unfold renKakeyaExponent p; push_cast; ring
  have hep : ((n+1:ℕ):ℝ)*p = 1 := by unfold p; push_cast; field_simp
  let F := fun z : Fin (n+2) → ℝ => ∏ i, renFrameCount T (fun t => renFrameCoords b (a t)) i z^p
  have hb : ∀ x, renKakeyaExpression T a w 1 x ≤ F (renFrameCoords b x) := by
    intro x
    unfold renKakeyaExpression
    rw [he]
    change _ ≤ ∏ i, renFrameCount T (fun t => renFrameCoords b (a t)) i (renFrameCoords b x)^p
    rw [ENNReal.prod_rpow_of_nonneg hp]
    exact ENNReal.rpow_le_rpow (renFrame_sum_bound b T a w hw x) hp
  calc
    _ ≤ ∫⁻ x, F (renFrameCoords b x) := lintegral_mono hb
    _ = ∫⁻ z, F z := (MeasurePreserving.lintegral_map_equiv F (renFrameCoords b)
      (renFrameCoords_measurePreserving b)).symm
    _ ≤ ∏ i, ((T i).card*(2:ℝ≥0∞)^(n+1))^p := renFrameCount_global n T _
    _ = _ := by
      rw [he]
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
      rw [Finset.prod_mul_distrib]
      have h2 : ((2:ℝ≥0∞)^(n+1))^p = 2 := by
        rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,hep,ENNReal.rpow_one]
      simp only [h2,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm]

end
end Falconer
