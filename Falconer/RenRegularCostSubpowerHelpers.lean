import Falconer.RenUniformSubpower
import Falconer.RenGraphActualNormalizedSaturation
import Falconer.RenGraphRichLocalProduct

namespace Falconer
noncomputable section

theorem ren_subpower_pair_plate_cost {ι : Type*} (d : ℕ) (Bmax C : ℝ) (hC : 0≤C)
    (B : ℕ→ℝ) (hB : ∀ n,0≤B n ∧ B n≤Bmax) :
    renUniformSubpower (fun n (_:ι→ℝ)=>renGraphPairPlateCost d (B n) C) := by
  apply ren_subpower_uniform_bounds _ 1 (renGraphPairPlateCost d Bmax C) (by norm_num)
  intro n x
  obtain ⟨hl,hu⟩ := hB n
  unfold renGraphPairPlateCost
  constructor
  · nlinarith [show 0≤2*(d:ℝ)*(2*C+1) by positivity,show 0≤8*(1+B n)*d*C by positivity]
  · exact add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left hu 1) (by norm_num)) (Nat.cast_nonneg d)) hC) _

theorem ren_subpower_graph_weak_cost {ι : Type*} (d m : ℕ)
    (B : ℕ→ℝ) (Bmax C q t θ : ℝ) (hC : 0≤C)
    (hB : ∀ n,0≤B n ∧ B n≤Bmax)
    {Kp Kt : ℕ→(ι→ℝ)→ℝ} (hKp : renUniformSubpower Kp) (hKt : renUniformSubpower Kt) :
    renUniformSubpower (fun n x=>renGraphDualWeakCost d (m*n) (B n) C (Kp n x) (Kt n x) q t θ) := by
  unfold renGraphDualWeakCost
  apply ren_subpower_mul
  · apply ren_subpower_mul
    · apply ren_subpower_mul
      · apply ren_subpower_add
        · exact ren_subpower_const 1 (by norm_num)
        · exact ren_subpower_mul (ren_subpower_depth_add m 1 (by norm_num)) (ren_subpower_const _ (by positivity))
      · exact ren_subpower_mul hKp (ren_subpower_const _ (by positivity))
    · exact ren_subpower_rpow (ren_subpower_mul hKt
        (ren_subpower_rpow (ren_subpower_pair_plate_cost d Bmax C hC B hB) q)) θ
  · apply ren_subpower_const
    unfold renGraphPairPackingCost
    positivity

theorem ren_subpower_graph_degree_floor {ι : Type*} (d : ℕ) (C q : ℝ)
    {K : ℕ→(ι→ℝ)→ℝ} (hK : renUniformSubpower K) :
    renUniformSubpower (fun n x=>renGraphDegreeFloorCost d C (K n x) q) := by
  unfold renGraphDegreeFloorCost
  exact ren_subpower_inv (ren_subpower_mul hK (ren_subpower_const _ (Real.rpow_pos_of_pos
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) q)))

theorem ren_subpower_graph_parent_degree {ι : Type*} (d : ℕ) (B C q : ℝ) (hB : 0≤B) (hC : 0≤C)
    {K : ℕ→(ι→ℝ)→ℝ} (hK : renUniformSubpower K) :
    renUniformSubpower (fun n x=>renOriginalFineParentDegreeCost d B C (K n x) q) := by
  unfold renOriginalFineParentDegreeCost
  apply ren_subpower_mul
  · apply ren_subpower_mul hK
    apply ren_subpower_const
    positivity
  · apply ren_subpower_const
    exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) q

theorem ren_subpower_finite_family {ι j : Type*} (S : Finset j) (f : j→ℕ→(ι→ℝ)→ℝ)
    (hf : ∀ i∈S,renUniformSubpower (f i)) (η : ℝ) (hη : 0<η) :
    ∃ ε : ℝ, ε>0 ∧ ∃ N : ℕ, ∀ n≥N,∀ x:ι→ℝ,
      (∀ i,1≤x i ∧ x i≤renDepthRadius n^(-ε)) →
      ∀ i∈S,renDepthRadius n^η≤f i n x ∧ f i n x≤renDepthRadius n^(-η) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨η,hη,0,by simp⟩
  | insert a S ha ih =>
    obtain ⟨ε,hε,N,hN⟩ := ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨ε',hε',N',hN'⟩ := hf a (Finset.mem_insert_self _ _) η hη
    refine ⟨min ε ε',lt_min hε hε',max N N',?_⟩
    intro n hn x hx i hi
    have hδ := renDepthRadius_pos n
    have hδ1 : renDepthRadius n≤1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
    obtain rfl|hi := Finset.mem_insert.mp hi
    · exact hN' n ((le_max_right _ _).trans hn) x (fun i=>⟨(hx i).1,(hx i).2.trans
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_right _ _)))⟩)
    · exact hN n ((le_max_left _ _).trans hn) x (fun i=>⟨(hx i).1,(hx i).2.trans
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left _ _)))⟩) i hi

end
end Falconer
