import Falconer.ActualBScaleBudget
import Falconer.ActualBCanonicalNumbers
import Falconer.ActualSuffixProjectionFamily
open Set MeasureTheory
namespace Falconer
noncomputable section

/-- Actual longest descriptor controls the true full-anchor inverse
radii. The original finite mask count is paid by the manuscript's
extra factor Z, with no new exponent loss. -/
theorem actualDescriptor_symbol_budget {E : Type} [NormedAddCommGroup E] {d : ℕ}
    (Tests : FullAnchorTests (SuffixAnchorIndex d) E)
    (s : Finset MaskDescriptor) (L : ℕ)
    {R σ c Cmask : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hc₁ : c≤1/2)
    (hCmask : 0≤Cmask)
    (hrad : ∀ j,Tests.radius j=suffixProjectionRadius R σ c j)
    (hL : ∀ D∈s,D.2.1≤L)
    (hpay : max 1 (s.card:ℝ)*Cmask≤c*R^σ) :
    let Z := R^σ
    let Dscale := c⁻¹*directionTestScale R σ L
    1≤Dscale ∧ (∀ D∈s,∀ k : List (Fin d→Bool),
      Tests.radius (D,k)≤1/2 ∧ (Tests.radius (D,k))⁻¹≤Dscale) ∧
    max 1 (s.card:ℝ)*Cmask*Dscale≤rejectionSymbolBudget Z ((2:ℝ)^L) := by
  dsimp only
  have hc1 : c≤1 := hc₁.trans (by norm_num)
  have hscale (l:ℕ) : 1≤directionTestScale R σ l := le_max_left _ _
  have hcInv : 1≤c⁻¹ := by
    rw [←one_div]
    exact (le_div_iff₀ hc).mpr (by simpa using hc1)
  have hmono (l:ℕ) (hl:l≤L) : directionTestScale R σ l≤directionTestScale R σ L := by
    unfold directionTestScale
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hl)) (by positivity))
  refine ⟨one_le_mul_of_one_le_of_one_le hcInv (hscale L),?_,?_⟩
  · intro D hD k
    rw [hrad]
    dsimp [suffixProjectionRadius]
    refine ⟨(div_le_self hc.le (hscale D.2.1)).trans hc₁,?_⟩
    rw [inv_div,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left (hmono D.2.1 (hL D hD)) (by positivity)
  · have hz : 0<R^σ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
    have hZ : 1≤R^σ := Real.one_le_rpow hR hσ
    have heq : rejectionSymbolBudget (R^σ) ((2:ℝ)^L)=R^σ*directionTestScale R σ L := by
      unfold rejectionSymbolBudget directionTestScale
      rw [←Real.rpow_mul_natCast (zero_lt_one.trans_le hR).le,div_eq_mul_inv,
        ←Real.rpow_neg (zero_lt_one.trans_le hR).le,Real.rpow_natCast]
      congr 2
      ring
    calc
      _ ≤ (c*R^σ)*(c⁻¹*directionTestScale R σ L) :=
        mul_le_mul_of_nonneg_right hpay (mul_nonneg (inv_nonneg.mpr hc.le) (directionTestScale_pos R σ L).le)
      _ = R^σ*directionTestScale R σ L := by field_simp; ring
      _ = _ := heq.symm

/-- Choose the actual common W for canonical B. It controls both
true normalized original mask budgets and the cap partition jets,
and has exactly the rejection scale used in the IBP contraction. -/
theorem actualB_joint_W_selection {Z Y L c Ccap Bdiam Aw Wmask : ℝ}
    (hZ : 1≤Z) (hY : 0<Y) (hL : 0≤L) (hc : 0<c)
    (hAw : 1≤Aw) (hCcap : 0≤Ccap) (hcap : Ccap≤Aw) (hB : 0≤Bdiam) (hdiam : 3*Bdiam≤Aw)
    (hmask : Wmask≤rejectionSymbolBudget Z L) :
    let W₀ := 1+rejectionSymbolBudget Z L+(rejectionCapRadius Z Y c)⁻¹+Y/Z^30
    let W := Aw*W₀
    1≤W ∧ Wmask≤W ∧ Ccap*(rejectionCapRadius Z Y c)⁻¹≤W ∧ (3*Bdiam)*W₀≤W := by
  dsimp only
  obtain ⟨hW,hM,hCap,hDer⟩ := rejectionJointCost_dominates (X:=1) hZ hY hc hL
  have hW₀ : 0≤1+rejectionSymbolBudget Z L+(rejectionCapRadius Z Y c)⁻¹+Y/Z^30 :=
    zero_le_one.trans hW
  refine ⟨one_le_mul_of_one_le_of_one_le hAw hW,?_,?_,mul_le_mul_of_nonneg_right hdiam hW₀⟩
  · exact hmask.trans (hM.trans (le_mul_of_one_le_left hW₀ hAw))
  · exact mul_le_mul hcap hCap (inv_nonneg.mpr (rejectionCapRadius_pos (zero_lt_one.trans_le hZ) hY hc).le)
      (zero_le_one.trans hAw)
end
end Falconer
