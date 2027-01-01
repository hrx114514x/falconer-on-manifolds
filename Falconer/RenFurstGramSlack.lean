import Falconer.RenFurstExponent
import Falconer.RenKakeyaGram

/-! The actual Gram determinant stability controls the square of the
wedge. Reserve enough of the same epsilon for the squared volume,
rather than treating an unsquared perturbation bound as a determinant
bound. -/
namespace Falconer
noncomputable section
open Filter

theorem renFurst_choose_epsilon_gram {m q κ s : ℝ}
    (hm : 2 ≤ m) (hq : 0 ≤ q) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 0 ≤ s) (hs' : s < m-1) :
    ∃ ε > 0, ε < 1/4 ∧
      (2*m+1)*renFurstPlateChoice q*ε/κ < 1 ∧
      (renFurstTupleLoss m q+renFurstKakeyaLoss m q κ)*ε < renFurstGap m s := by
  obtain ⟨e,he,he1,hw,hgap⟩ := renFurst_choose_epsilon hm hq hκ hκ1 hs hs'
  let ε := e/2
  have hp : 0 < renFurstPlateChoice q := by unfold renFurstPlateChoice; positivity
  have hL : 0 < renFurstTupleLoss m q+renFurstKakeyaLoss m q κ := by
    have hm0 : 0 < m-1 := by linarith
    unfold renFurstTupleLoss renFurstKakeyaLoss renFurstBushLoss renFurstDegreeLoss
    positivity
  refine ⟨ε,by positivity,by dsimp [ε]; linarith,?_,?_⟩
  · rw [div_lt_iff₀ hκ] at hw ⊢
    dsimp [ε]
    calc
      _ ≤ (m+1)*renFurstPlateChoice q*e := by
        nlinarith [mul_nonneg hp.le he.le]
      _ < 1*κ := hw
  · exact (mul_le_mul_of_nonneg_left (show ε ≤ e by dsimp [ε]; linarith) hL.le).trans_lt hgap

theorem renFurst_gram_slack {m q κ ε C b : ℝ}
    (hκ : 0 < κ) (hsmall : (2*m+1)*renFurstPlateChoice q*ε/κ < 1)
    (hC : 0 ≤ C) (hb : 0 < b) :
    ∀ᶠ R : ℝ in atTop,
      C*R^(-1+renFurstPlateChoice q*ε/κ) ≤
        b*R^(-2*m*renFurstPlateChoice q*ε/κ) := by
  let a := renFurstPlateChoice q*ε/κ
  have ha : 0 < 1-(2*m+1)*a := by
    dsimp [a]
    have he : (2*m+1)*(renFurstPlateChoice q*ε/κ) =
      (2*m+1)*renFurstPlateChoice q*ε/κ := by ring
    rw [he]
    linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually_gt_atTop (C/b)] with R hR hlarge
  have hR0 : 0 < R := by linarith
  have hmul := (div_lt_iff₀ hb).mp hlarge
  have hh := mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hR0 (-1+a))
  have hpow : R^(1-(2*m+1)*a)*R^(-1+a) = R^(-2*m*a) := by
    rw [← Real.rpow_add hR0]
    congr 1 <;> ring
  have hstrict : C*R^(-1+a) < b*R^(-2*m*a) := by
    calc
      _ < (R^(1-(2*m+1)*a)*b)*R^(-1+a) := hh
      _ = b*(R^(1-(2*m+1)*a)*R^(-1+a)) := by ring
      _ = _ := by rw [hpow]
  convert hstrict.le using 1 <;> dsimp [a] <;> congr 1 <;> ring

end
end Falconer
