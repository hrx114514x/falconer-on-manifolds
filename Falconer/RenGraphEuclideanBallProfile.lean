import Falconer.RenGraphNiceTransfers

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual occupied coordinate cubes give a bounded Euclidean
point-ball law at every center, with fixed factor 4^t and original
cardinality, including radii beyond the working unit box. -/
theorem renGraph_euclidean_ball_profile
    (b : OrthonormalBasis (Fin d) ℝ E) {δ : ℝ} (hδ : 0<δ)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (K t : ℝ)
    (hK : 1≤K) (ht : 0≤t) (hp : renGraphPointProfile b δ o P K t)
    (c : E) (r : ℝ) (hr : δ≤r) :
    ((P.filter fun p=>‖renSampleCellCorner b o δ p-c‖≤r).card:ℝ)≤
      (K*4^t)*P.card*r^t := by
  have hr0 := hδ.trans_le hr
  let a := fun i => b.repr c i-2*r
  by_cases hsmall : 4*r≤1
  · have hs : P.filter (fun p=>‖renSampleCellCorner b o δ p-c‖≤r)⊆
        P.filter (fun p => (renPhysicalCell b o δ p ∩
          {y | ∀ i, a i≤b.repr y i ∧ b.repr y i<a i+4*r}).Nonempty) := by
      intro p hp'
      obtain ⟨hmem,hd⟩ := Finset.mem_filter.mp hp'
      let y := renSampleCellCorner b o δ p
      refine Finset.mem_filter.mpr ⟨hmem,y,?_,?_⟩
      · apply (renPhysicalCell_iff b o hδ p y).mpr
        intro i
        have he : b.repr y i=RenGraphNetTube.gridPoint o δ p i := renGraphLift_coord _ _ _
        rw [he]
        constructor <;> linarith
      · intro i
        have hcoord : |b.repr y i-b.repr c i|≤‖y-c‖ := by
          rw [show b.repr y i-b.repr c i=b.repr (y-c) i by simp]
          exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b.repr (y-c)) i : |b.repr (y-c) i|≤‖b.repr (y-c)‖).trans_eq (b.repr.norm_map (y-c))
        obtain ⟨hl,hu⟩ := abs_le.mp (hcoord.trans hd)
        dsimp [a]
        constructor <;> linarith
    have hct := hp a (4*r) (by linarith) hsmall
    exact (show ((P.filter fun p=>‖renSampleCellCorner b o δ p-c‖≤r).card:ℝ)≤
      renGraphPointCubeCount b o δ P a (4*r) by exact_mod_cast Finset.card_le_card hs).trans
        (hct.trans_eq (by rw [Real.mul_rpow (by norm_num) hr0.le]; ring))
  · have hh : ((P.filter fun p=>‖renSampleCellCorner b o δ p-c‖≤r).card:ℝ)≤P.card := by exact_mod_cast Finset.card_filter_le _ _
    have hk : 1≤K*(4*r)^t := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (le_of_not_ge hsmall) ht)
    calc
      _ ≤ _ := hh
      _ ≤ (K*(4*r)^t)*P.card := by simpa using mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hr0.le]; ring

end
end Falconer
