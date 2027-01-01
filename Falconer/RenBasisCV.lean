import Falconer.RenBasisSection
import Falconer.RenActualCanonical

/-! Uniform nonorthogonal common-basis Kakeya; no determinant-dependent
constant survives. The axes must remain fixed within each family. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal BigOperators RealInnerProductSpace
open Classical
set_option maxHeartbeats 3000000

variable {n : ℕ} {ι : Type} [Fintype ι]

def renBasisCount (v : Fin (n+1) → RenKakeyaSpace (n+1))
    (T : Fin (n+1) → Finset ι) (a : ι → RenKakeyaSpace (n+1))
    (i : Fin (n+1)) (z : Fin n → ℝ) : ℝ≥0∞ :=
  ∑ t ∈ T i, (renBasisSection v i (a t)).indicator (fun _ => (1:ℝ≥0∞)) z

theorem renBasisCount_measurable (v : Fin (n+1) → RenKakeyaSpace (n+1))
    (T : Fin (n+1) → Finset ι) (a : ι → RenKakeyaSpace (n+1)) (i : Fin (n+1)) :
    Measurable (renBasisCount v T a i) :=
  Finset.measurable_sum _ fun t _ => measurable_const.indicator (renBasisSection_measurable _ _ _)

theorem renBasisCount_integral (v : Fin (n+1) → RenKakeyaSpace (n+1))
    (T : Fin (n+1) → Finset ι) (a : ι → RenKakeyaSpace (n+1)) (i : Fin (n+1))
    (hv : ‖v i‖ = 1) (hdet : (renBasisMatrix v).det ≠ 0) :
    (∫⁻ z, renBasisCount v T a i z) ≤ (T i).card * (ENNReal.ofReal |(renBasisMatrix v).det⁻¹| * (4:ℝ≥0∞)^(n+1)) := by
  unfold renBasisCount
  rw [lintegral_finset_sum _ (fun t _ => measurable_const.indicator (renBasisSection_measurable _ _ _))]
  calc
    _ ≤ ∑ _t ∈ T i, ENNReal.ofReal |(renBasisMatrix v).det⁻¹| * (4:ℝ≥0∞)^(n+1) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [lintegral_indicator_const (renBasisSection_measurable _ _ _),one_mul]
      exact renBasisSection_volume v i (a t) hv hdet
    _ = _ := by simp

theorem renBasisSum_bound (v : Fin (n+1) → RenKakeyaSpace (n+1))
    (T : Fin (n+1) → Finset ι) (a w : ι → RenKakeyaSpace (n+1))
    (hv : ∀ i, ‖v i‖=1)
    (hw : ∀ i t, t∈T i → w t=v i ∨ w t=-(v i))
    (y : Fin (n+1) → ℝ) :
    renKakeyaSum T a w 1 (renBasisMap v y) ≤
      renKakeyaWedge v * ∏ i, renBasisCount v T a i (renDeleteCoord i y) := by
  unfold renKakeyaSum renBasisCount
  rw [Finset.prod_univ_sum]
  rw [Finset.mul_sum,← renKakeyaTuples_eq_piFinset]
  apply Finset.sum_le_sum
  intro f hf
  have hTf := (mem_renKakeyaTuples T f).mp hf
  have hs (i : Fin (n+1)) : ∃ s : ℝ, (s=1 ∨ s = -1) ∧ w (f i) = s•v i := by
    rcases hw i _ (hTf i) with hi | hi
    · exact ⟨1,Or.inl rfl,by simpa using hi⟩
    · exact ⟨-1,Or.inr rfl,by simpa using hi⟩
  choose s hs hs' using hs
  have hW : renKakeyaWedge (fun i => w (f i)) = renKakeyaWedge v := by
    rw [show (fun i => w (f i)) = (fun i => s i•v i) from funext hs',renKakeyaWedge_signed _ _ hs]
  by_cases hx : renBasisMap v y ∈ renKakeyaTupleTube a w 1 f
  · rw [Set.indicator_of_mem hx,hW]
    have he (i : Fin (n+1)) : (renBasisSection v i (a (f i))).indicator (fun _ => (1:ℝ≥0∞)) (renDeleteCoord i y) = 1 := by
      apply Set.indicator_of_mem
      have hT := mem_iInter.mp hx i
      have ht : renBasisMap v y ∈ renAnchorTube (v i) (a (f i)) 1 := by
        rcases hw i _ (hTf i) with hh | hh
        · simpa [hh] using hT
        · rwa [hh,renAnchorTube_neg_axis] at hT
      have hy : i.insertNth (y i) (renDeleteCoord i y) = y := by
        apply Fin.insertNth_eq_iff.mpr
        exact ⟨rfl,rfl⟩
      rw [← hy] at ht
      exact (renBasisTube_insert v i (y i) (renDeleteCoord i y) (a (f i)) (hv i)).mp ht
    simp [he]
  · rw [Set.indicator_of_not_mem hx]; exact bot_le

theorem renCarberyValdimarsson_basis (n : ℕ)
    (v : Fin (n+2) → RenKakeyaSpace (n+2))
    (T : Fin (n+2) → Finset ι) (a w : ι → RenKakeyaSpace (n+2))
    (hv : ∀ i, ‖v i‖=1)
    (hw : ∀ i t, t∈T i → w t=v i ∨ w t=-(v i))
    (hdet : (renBasisMatrix v).det ≠ 0) :
    (∫⁻ x, renKakeyaExpression T a w 1 x) ≤
      ((4:ℝ≥0∞)^(n+2))^(1+renKakeyaExponent (n+2)) *
        ∏ i, ((T i).card:ℝ≥0∞)^(renKakeyaExponent (n+2)) := by
  let D := ENNReal.ofReal |(renBasisMatrix v).det|
  let C := (4:ℝ≥0∞)^(n+2)
  let p : ℝ := 1/((n:ℝ)+1)
  have hp : 0 ≤ p := by positivity
  have he : renKakeyaExponent (n+2) = p := by unfold renKakeyaExponent p; push_cast; ring
  have hD0 : D ≠ 0 := by dsimp [D]; exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne'
  have hDt : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hi : ENNReal.ofReal |(renBasisMatrix v).det⁻¹| = D⁻¹ := by
    rw [abs_inv,ENNReal.ofReal_inv_of_pos (abs_pos.mpr hdet)]
  let f := renKakeyaExpression T a w 1
  have hfm : Measurable f := renKakeyaExpression_measurable T a w 1
  have hI : (∫⁻ y, f (renBasisMap v y)) = D⁻¹*(∫⁻ x, f x) := by
    rw [← lintegral_map hfm (renBasisMap_measurable v),renBasisMap_volume v hdet,hi,lintegral_smul_measure,smul_eq_mul]
  have hpoint (y : Fin (n+2) → ℝ) : f (renBasisMap v y) ≤
      D^p*∏ i, renBasisCount v T a i (renDeleteCoord i y)^p := by
    dsimp [f,renKakeyaExpression]
    rw [he,ENNReal.prod_rpow_of_nonneg hp,← ENNReal.mul_rpow_of_nonneg _ _ hp]
    exact ENNReal.rpow_le_rpow (by dsimp [D]; rw [← renBasisWedge_det]; exact renBasisSum_bound v T a w hv hw y) hp
  have hF : Measurable (fun y : Fin (n+2) → ℝ =>
      ∏ i, renBasisCount v T a i (renDeleteCoord i y)^p) :=
    Finset.measurable_prod _ fun i _ => ((renBasisCount_measurable v T a i).comp (renDeleteCoord_measurable i)).pow_const _
  have hB : (∫⁻ y, f (renBasisMap v y)) ≤
      D^p*∏ i, ((T i).card*(D⁻¹*C))^p := by
    calc
      _ ≤ ∫⁻ y, D^p*∏ i, renBasisCount v T a i (renDeleteCoord i y)^p := lintegral_mono hpoint
      _ = D^p*(∫⁻ y, ∏ i, renBasisCount v T a i (renDeleteCoord i y)^p) := lintegral_const_mul _ hF
      _ ≤ D^p*∏ i, (∫⁻ z, renBasisCount v T a i z)^p :=
        mul_le_mul_left' (renFinner_global n _ (renBasisCount_measurable v T a)) _
      _ ≤ _ := mul_le_mul_left' (Finset.prod_le_prod' fun i _ =>
        ENNReal.rpow_le_rpow (by rw [← hi]; exact renBasisCount_integral v T a i (hv i) hdet) hp) _
  rw [hI] at hB
  rw [he]
  have hcancel : D * D⁻¹ = 1 := ENNReal.mul_inv_cancel hD0 hDt
  calc
    _ = D * (D⁻¹*(∫⁻ x, f x)) := by rw [← mul_assoc,hcancel,one_mul]
    _ ≤ D*(D^p*∏ i, ((T i).card*(D⁻¹*C))^p) := mul_le_mul_left' hB _
    _ = _ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
      rw [Finset.prod_mul_distrib]
      have hpow : (∏ _ : Fin (n+2), (D⁻¹)^p*C^p) = (D⁻¹)^(1+p)*C^(1+p) := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
        have hpn : p*(n+2:ℕ) = 1+p := by dsimp [p]; push_cast; field_simp; ring
        simp_rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,hpn]
      rw [hpow]
      have hd : D*D^p=D^(1+p) := by
        calc
          _ = D^(1:ℝ)*D^p := by simp only [ENNReal.rpow_one]
          _ = _ := (ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp).symm
      have hc : D*D^p*(D⁻¹)^(1+p)=1 := by
        rw [hd,
          ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1+p),hcancel,ENNReal.one_rpow]
      calc
        _ = (D*D^p*(D⁻¹)^(1+p))*(C^(1+p)*∏ i, ((T i).card:ℝ≥0∞)^p) := by ring
        _ = _ := by rw [hc,one_mul]

end
end Falconer
