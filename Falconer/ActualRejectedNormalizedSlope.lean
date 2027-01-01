import Falconer.ActualRejectedAngularDrift
import Falconer.ActualRemoteDecay

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- The actual signed scalar phase on a compact angular line has a global
normalized slope extension preserving every required jet on its inner
box. Only the genuine positive-order physical slope budgets enter. -/
theorem actualRejected_normalized_slice_extension
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (G : A → E) (hG : ContDiff ℝ ∞ G)
    (e : ℝ) (x y : E) (z v : A)
    {δ τ W sign c : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hs : sign = 1 ∨ sign = -1)
    (hdom : ∀ t ∈ ball (0:ℝ) δ, (e,(G (z+t • v),x)) ∈ U ∧
      (e,(G (z+t • v),y)) ∈ U)
    (Q : ℕ → ℝ) (J : ℕ)
    (hfloor : ∀ t ∈ Icc (-(δ/2)) (δ/2),
      c*τ ≤ sign*((rejectedChartSlope ψ G e x (z+t • v) -
        rejectedChartSlope ψ G e y (z+t • v)) v))
    (hjet : ∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
      ‖iteratedFDeriv ℝ j (deriv (fun t : ℝ =>
        e*(ψ (e,(G (z+t • v),x))-ψ (e,(G (z+t • v),y))))) t‖ ≤ τ*(Q j*W^j)) :
    let P := fun t : ℝ => e*(ψ (e,(G (z+t • v),x))-ψ (e,(G (z+t • v),y)))
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), HasDerivAt (fun t => sign*P t) (τ*g t) t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), c ≤ g t) ∧
      (∀ t ∈ Icc (-(δ/2)) (δ/2), ∀ j, 0 < j → j ≤ J →
        ‖iteratedFDeriv ℝ j g t‖ ≤ Q j*W^j) := by
  dsimp only
  let P := fun t : ℝ => e*(ψ (e,(G (z+t • v),x))-ψ (e,(G (z+t • v),y)))
  let B := ball (0:ℝ) δ
  have hM (a : E) : ContDiff ℝ ∞ (fun t : ℝ => (e,(G (z+t • v),a))) :=
    contDiff_const.prodMk ((hG.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).prodMk contDiff_const)
  have hP : ContDiffOn ℝ ∞ P B :=
    contDiffOn_const.mul ((hψ.comp (hM x).contDiffOn (fun t ht => (hdom t ht).1)).sub
      (hψ.comp (hM y).contDiffOn (fun t ht => (hdom t ht).2)))
  have hPd : ContDiffOn ℝ ∞ (deriv P) B := by
    apply (hP.derivWithin isOpen_ball.uniqueDiffOn (by simp)).congr
    intro t ht
    exact (derivWithin_of_isOpen isOpen_ball ht).symm
  let g₀ := (sign/τ) • deriv P
  have hg₀ : ContDiffOn ℝ ∞ g₀ B := by simpa [g₀,Pi.smul_apply] using (hPd.const_smul (sign/τ))
  obtain ⟨g,hg,hgE⟩ := remote_slice_extend_collar (m := (0:ℝ))
    (r := δ/2) (R := δ) (by positivity) (by linarith) hg₀
  have hmem (t : ℝ) (ht : t ∈ Icc (-(δ/2)) (δ/2)) :
      t ∈ closedBall (0:ℝ) (δ/2) ∧ t ∈ B := by
    have h := abs_le.mpr ht
    rw [← Real.norm_eq_abs] at h
    exact ⟨by simpa [mem_closedBall,dist_zero_right] using h,
      by simpa [B,mem_ball,dist_zero_right] using h.trans_lt (by linarith : δ/2 < δ)⟩
  have hD (t : ℝ) (ht : t ∈ Icc (-(δ/2)) (δ/2)) :=
    actualRejected_slice_hasDerivAt hU hψ G hG e x y z v t
      (hdom t (hmem t ht).2).1 (hdom t (hmem t ht).2).2
  refine ⟨g,hg,?_,?_,?_⟩
  · intro t ht
    have hh := (hD t ht).const_mul sign
    have heq := (hgE t (hmem t ht).1).eq_of_nhds
    rw [heq]
    have hd := (hD t ht).deriv
    change HasDerivAt (fun t => sign*P t) (τ*(sign/τ*deriv P t)) t
    convert hh using 1
    rw [show deriv P t = _ from hd]
    field_simp
  · intro t ht
    rw [(hgE t (hmem t ht).1).eq_of_nhds]
    change c ≤ sign/τ*deriv P t
    rw [div_mul_eq_mul_div,le_div_iff₀ hτ]
    exact (hD t ht).deriv ▸ hfloor t ht
  · intro t ht j hj hjJ
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, (hgE t (hmem t ht).1).iteratedDeriv_eq j,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    rw [show g₀ = (sign/τ) • deriv P from rfl,
      iteratedFDeriv_const_smul_apply ((hPd.contDiffAt (isOpen_ball.mem_nhds (hmem t ht).2)).of_le (WithTop.coe_le_coe.mpr le_top))]
    have hns : ‖sign/τ‖ = τ⁻¹ := by
      rcases hs with rfl | rfl <;> simp [Real.norm_eq_abs,abs_div,abs_of_pos hτ,one_div]
    calc
      _ ≤ ‖sign/τ‖*‖iteratedFDeriv ℝ j (deriv P) t‖ := norm_smul_le _ _
      _ ≤ τ⁻¹*(τ*(Q j*W^j)) := by rw [hns]; exact mul_le_mul_of_nonneg_left (hjet t ht j hj hjJ) (by positivity)
      _ = _ := by field_simp
end Falconer
