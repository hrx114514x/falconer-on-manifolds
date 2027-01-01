import Falconer.IntrinsicChargedTinyShellShifted
import Falconer.IntrinsicTinyVariableLocalShellShifted
import Falconer.ActualLiteralWeightedMaskOriginalDeficit
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
theorem intrinsic_chargedTinyLocalShellShifted_of_variable {E:Type*} [MetricSpace E] [Zero E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (D:E×E→ℝ) (w:E→E→E) (r s S σ rectBudget:ℝ) (nθ:ℕ) (hrb:0≤rectBudget)
    (H:IntrinsicTinyVariableLocalShellShifted D w r s S σ rectBudget nθ) :
    IntrinsicChargedTinyLocalShellShifted D w r s S σ (nθ:ℝ) := by
  intro μ ν iμ iν A B x y R hR hx hy hAx hBy hsep hA hB hdis hAr hBr hDc hDp hμ hν hFμ hFν G hG hRate
  obtain ⟨p,hp,hmin⟩ := (hA.prod hB).exists_isMinOn (show (A×ˢB).Nonempty from ⟨(x,y),hx,hy⟩) hDc
  obtain ⟨q,hq,hmax⟩ := (hA.prod hB).exists_isMaxOn (show (A×ˢB).Nonempty from ⟨(x,y),hx,hy⟩) hDc
  have hp0 : 0<D p := hDp p hp
  have hpq : D p≤D q := hmin hq
  have hSupp : ∀ᵐ z ∂(μ.prod ν).restrict (A×ˢB),D z∈Icc (D p) (D q) := by
    filter_upwards [ae_restrict_mem (hA.measurableSet.prod hB.measurableSet)] with z hz
    exact ⟨hmin hz,hmax hz⟩
  obtain ⟨C,e,hC,he,hRate⟩ := hRate
  have hr := actualLiteral_weighted_mask_original_deficit (μ.prod ν) D (A×ˢB) G
    (fun N=>(hG N).1) nθ hp0 hpq hSupp C e hRate
  let idx : ℕ→Finset Unit := fun _=>{()}
  let X : ℕ→Unit→Set E := fun _ _=>A
  let Y : ℕ→Unit→Set E := fun _ _=>B
  have hΓ (N:ℕ) : (⋃ i∈idx N,X N i×ˢY N i)=A×ˢB := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
      exact hp
    · intro hp
      exact mem_iUnion₂.mpr ⟨(),by simp [idx],hp⟩
  have h := H μ ν A B x y R hR hx hy hAx hBy hsep hA hB hdis hAr hBr hDc hDp hμ hν hFμ hFν
    Unit idx X Y
    (fun N=>by simp [idx]; exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hrb)
    (fun N i hi=>⟨hA.measurableSet,hB.measurableSet⟩)
    (fun N i hi j hj hij=>(hij (Subsingleton.elim _ _)).elim)
  dsimp only at h
  have hh := h (fun N=>by rw [hΓ N]) G
    (fun N=>by rw [hΓ N]; exact hG N)
    ⟨(D q^(-(nθ:ℝ)/2))⁻¹*C,e,
      mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (hp0.le.trans hpq) _)) hC,he,fun N=>by rw [hΓ N]; exact hr N⟩
  have hΓf : (fun N=>⋃ i∈idx N,X N i×ˢY N i)=(fun _=>A×ˢB) := funext hΓ
  rw [hΓf] at hh
  exact hh
end
end Falconer
