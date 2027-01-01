import Falconer.RenGraphCoarsePointCounts
import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Regular point reduction at the dyadic half scale: the true fine
point law and upper bound on occupied coarse cells yield an actual
complete-fiber bin with both coarse and every local normalized
point profile. All losses are explicit logarithmic factors. -/
theorem renGraph_regular_point_preparation
    (b : OrthonormalBasis (Fin d) ℝ E) (n : ℕ)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (hP : P.Nonempty)
    (t K Kr : ℝ) (ht : 0 ≤ t) (hK : 1 ≤ K) (hKr : 1 ≤ Kr)
    (hpoint : renGraphPointProfile b (renDepthRadius (2*n)) o P K t)
    (hregular : ((P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n))).card:ℝ) ≤ Kr*(renDepthRadius n)^(-t)) :
    let δ := renDepthRadius (2*n)
    let Δ := renDepthRadius n
    let π := RenGraphNetTube.coarsePoint o δ Δ
    let J : ℝ := (Nat.log 2 P.card+1:ℕ)
    ∃ G : Finset (Fin d → ℤ),G.Nonempty ∧ G⊆P ∧ (P.card:ℝ) ≤ J*G.card ∧
      renGraphPointProfile b δ o G (J*K) t ∧
      renGraphPointProfile b Δ o (G.image π) (2*J*K*3^t) t ∧
      (∀ Q∈G.image π, (P.card:ℝ)*Δ^t ≤ 2*J*Kr*(G.filter fun p=>π p=Q).card) ∧
      (∀ Q∈G.image π,∀ c r,δ ≤ r  → r ≤ Δ  →
        (renGraphPointCubeCount b o δ (G.filter fun p=>π p=Q) c r:ℝ) ≤
          (2*J*K*Kr)*(G.filter fun p=>π p=Q).card*(r/Δ)^t) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let π := RenGraphNetTube.coarsePoint o δ Δ
  let J : ℝ := (Nat.log 2 P.card+1:ℕ)
  have hδ := renDepthRadius_pos (2*n)
  have hΔ := renDepthRadius_pos n
  have hδΔ : δ ≤ Δ := by unfold δ Δ renDepthRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hΔ1 : Δ ≤ 1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hJ : 1 ≤ J := by dsimp only [J]; push_cast; linarith [show 0 ≤ (Nat.log 2 P.card:ℝ) by positivity]
  obtain ⟨G,hsub,L,hG,hL,hsize,hbin,hprof⟩ := renGraph_coarse_weighted_point_family b o hδ hδΔ P hP
  let Y := G.image π
  have hsize' : (P.card:ℝ) ≤ J*G.card := by dsimp [J]; exact_mod_cast hsize
  have hcoarse : (Y.card:ℝ) ≤ Kr*Δ^(-t) := (show (Y.card:ℝ) ≤ (P.image π).card by exact_mod_cast Finset.card_le_card (Finset.image_mono π hsub)).trans hregular
  have hGct : (G.card:ℝ) ≤ 2*(L:ℝ)*Y.card := by
    calc
      _ = ∑ Q∈Y,((renParentFibre G π Q).card:ℝ) := by exact_mod_cast Finset.card_eq_sum_card_image π G
      _  ≤  ∑ _Q∈Y,2*(L:ℝ) := Finset.sum_le_sum fun Q hQ=>by exact_mod_cast (hbin Q hQ).2.le
      _ = _ := by simp [mul_comm,mul_left_comm]
  have hLlow : (P.card:ℝ)*Δ^t ≤ 2*J*Kr*L := by
    have hh : (P.card:ℝ) ≤ (2*J*Kr*L)*Δ^(-t) := by
      calc
        _  ≤  _ := hsize'
        _  ≤  J*(2*(L:ℝ)*Y.card) := mul_le_mul_of_nonneg_left hGct (by linarith)
        _  ≤  J*(2*(L:ℝ)*(Kr*Δ^(-t))) := by gcongr
        _ = _ := by ring
    have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hΔ.le t)
    rw [mul_assoc,←Real.rpow_add hΔ,neg_add_cancel,Real.rpow_zero,mul_one] at hh'
    exact hh'
  have hcell (Q : Fin d → ℤ) (hQ : Q∈Y) : (P.card:ℝ)*Δ^t ≤ 2*J*Kr*(G.filter fun p=>π p=Q).card :=
    hLlow.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (hbin Q hQ).1) (by positivity))
  refine ⟨G,hG,hsub,hsize',?_,?_,hcell,?_⟩
  · have hh := renGraph_pointProfile_sub b δ o P G K t J hδ (by positivity) hsub (by simpa using hsize') hpoint
    change renGraphPointProfile b δ o G (J*K) t
    rw [mul_comm]
    exact hh
  · intro c r hr hr1
    exact hprof t K ht hK hpoint c r hr
  · intro Q hQ c r hr hr1
    have hr0 := hδ.trans_le hr
    let GQ := G.filter fun p=>π p=Q
    have hGQsub : GQ⊆P := (Finset.filter_subset _ _).trans hsub
    have hh : (renGraphPointCubeCount b o δ GQ c r:ℝ) ≤ renGraphPointCubeCount b o δ P c r := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hGQsub)
    have h1 := hcell Q hQ
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (div_nonneg hr0.le hΔ.le) t)
    have he : Δ^t*(r/Δ)^t=r^t := by
      rw [←Real.mul_rpow hΔ.le (div_nonneg hr0.le hΔ.le),mul_div_cancel₀ _ hΔ.ne']
    rw [mul_assoc,he] at h2
    calc
      _  ≤  _ := hh
      _  ≤  _ := hpoint c r hr (hr1.trans hΔ1)
      _  ≤  K*((2*J*Kr*GQ.card)*(r/Δ)^t) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

end
end Falconer
