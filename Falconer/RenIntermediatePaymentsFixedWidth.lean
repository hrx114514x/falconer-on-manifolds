import Falconer.RenIntermediatePaymentsSubpower
import Falconer.RenRegularCostAbsorb
import Falconer.RenRegularCostSubpowerHelpers

namespace Falconer
noncomputable section
open Classical Finset Filter
open scoped Topology

local macro "ren_budget2" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact ren_subpower_const _ (by positivity)
    | apply ren_subpower_input
    | apply ren_subpower_mul
    | apply ren_subpower_div
    | apply ren_subpower_inv
    | apply ren_subpower_add
    | apply ren_subpower_max
    | apply ren_subpower_pow
    | apply ren_subpower_rpow
  )

set_option maxHeartbeats 1600000 in
/-- All intermediate slicing losses, after separating the principal
size factors δ^-q and δ^-2q, are fixed subpowers of the original loss. -/
theorem renIntermediateFinalCosts_subpower_width_input
    (d j : ℕ) (τ : ℝ) (hd : 0 < d) (hτ : 0 < τ) :
    ∀ i : Fin 7,renUniformSubpower (fun _ (x:Fin 2 → ℝ)=>renIntermediateFinalCostVector d j τ (x 0) (x 1) i) := by
  let B := fun (_:ℕ) (x:Fin 2 → ℝ)=>x 0
  have hB : renUniformSubpower B := ren_subpower_input 0
  let x := fun (_:ℕ) (x:Fin 2 → ℝ)=>x 1
  have hx : renUniformSubpower x := ren_subpower_input 1
  let sep := fun n u=>(x n u)^(-4/τ)
  have hsep : renUniformSubpower sep := ren_subpower_rpow hx _
  let H := fun n u=>⌈max 2 (8*(B n u+1)/sep n u)⌉₊
  have hH : renUniformSubpower (fun n u=>(H n u:ℝ)) := by
    dsimp only [H]
    apply ren_subpower_natceil
    ren_budget2
  let Pair := fun n u=>(d:ℝ)*(35*7)^(d-1)*(sep n u)^(-((d-1:ℕ):ℝ))
  have hPair : renUniformSubpower Pair := by dsimp only [Pair]; ren_budget2
  let M := fun n u=>(((2*H n u+1)^(d-1)*(2*H n u+1)^(d-1):ℕ):ℝ)
  let W := fun n u=>(((2*(2*H n u+2)+1)^(d-1):ℕ):ℝ)
  have hM : renUniformSubpower M := by
    dsimp only [M]
    push_cast
    ren_budget2
  have hW : renUniformSubpower W := by
    dsimp only [W]
    push_cast
    ren_budget2
  let C₀ := fun n u=>(x n u)^3*Pair n u
  have hC₀ : renUniformSubpower C₀ := by dsimp only [C₀]; ren_budget2
  let K := fun n u=>1+(x n u)^3*C₀ n u*M n u+W n u*x n u*(1+x n u*C₀ n u*M n u)
  have hK : renUniformSubpower K := by dsimp only [K]; ren_budget2
  let K' := fun n u=>(2:ℝ)^d*K n u
  have hK' : renUniformSubpower K' := by dsimp only [K']; ren_budget2
  let C₁ := fun n u=>x n u*C₀ n u*M n u*(16*(K' n u)^2)
  have hC₁ : renUniformSubpower C₁ := by dsimp only [C₁]; ren_budget2
  let ρ := fun n u=>1/(C₁ n u*(x n u)^2)
  have hρ : renUniformSubpower ρ := by dsimp only [ρ]; ren_budget2
  let D := fun n u=>renSliceDilationCost d (H n u)
  have hD : renUniformSubpower D := ren_subpower_dilation d H hH
  let C₂ := fun n u=>2*C₀ n u*x n u*(3:ℝ)^d*D n u/(ρ n u)^2
  have hC₂ : renUniformSubpower C₂ := by dsimp only [C₂]; ren_budget2
  let C₃ := fun n u=>D n u*((2:ℝ)^d*4096*(K' n u)^8)*((d:ℝ)+1)^d*x n u
  have hC₃ : renUniformSubpower C₃ := by dsimp only [C₃]; ren_budget2
  have hRuzsa : 0 < renSliceRuzsaCost d := by unfold renSliceRuzsaCost; positivity
  have hD0 : 0 < renSliceDilationCost d 0 := by unfold renSliceDilationCost; positivity
  have hD2 : 0 < renSliceDilationCost d 2 := by unfold renSliceDilationCost; positivity
  let C₄ := fun n u=>renSliceRuzsaCost d^8*(D n u)^3*renSliceDilationCost d 0^4*(C₃ n u)^9*(C₂ n u)^8
  have hC₄ : renUniformSubpower C₄ := by dsimp only [C₄]; ren_budget2
  let Clow := fun n u=>C₁ n u*x n u*(3:ℝ)^d*D n u
  have hClow : renUniformSubpower Clow := by dsimp only [Clow]; ren_budget2
  let H' := fun n u=>(H n u)^2
  have hH' : renUniformSubpower (fun n u=>(H' n u:ℝ)) := by dsimp only [H']; push_cast; ren_budget2
  let D' := fun n u=>renSliceDilationCost d (H' n u)
  have hD' : renUniformSubpower D' := ren_subpower_dilation d H' hH'
  let Cgood := fun n u=>1+(H n u:ℝ)^2+renSliceRuzsaCost d*(C₄ n u)^2*(Clow n u)^2+
    renSliceRuzsaCost d^3*D' n u*(C₄ n u)^4*(Clow n u)^4
  have hCgood : renUniformSubpower Cgood := by dsimp only [Cgood]; ren_budget2
  let Cmass := fun n u=>4*x n u/(ρ n u)^2
  have hCmass : renUniformSubpower Cmass := by dsimp only [Cmass]; ren_budget2
  let invLip := fun n u=>max 1 ((2*B n u)^3/(sep n u*sep n u))
  have hinvLip : renUniformSubpower invLip := by dsimp only [invLip]; ren_budget2
  let Cprofile := fun n u=>x n u*Cmass n u*(2*invLip n u)^τ
  have hCprofile : renUniformSubpower Cprofile := by dsimp only [Cprofile]; ren_budget2
  let Cplate := fun n u=>Pair n u*C₁ n u*(x n u)^5
  have hCplate : renUniformSubpower Cplate := by dsimp only [Cplate]; ren_budget2
  let Cbudget := fun n u=>renGeneratedIntervalBudget d j (Cgood n u)
  have hCbudget : renUniformSubpower Cbudget := ren_subpower_generated_budget d j hCgood
  let Cfinal := fun n u=>(3:ℝ)^d*(D n u)^2*renSliceRuzsaCost d^2*renSliceDilationCost d 2^2*(Cbudget n u)^2*C₄ n u
  have hCfinal : renUniformSubpower Cfinal := ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul (ren_subpower_mul (ren_subpower_mul
      (ren_subpower_const _ (by positivity)) (ren_subpower_pow hD 2)) (ren_subpower_const _ (by positivity)))
      (ren_subpower_const _ (by positivity))) (ren_subpower_pow hCbudget 2)) hC₄
  let Cinterval := fun n u=>4*B n u/(sep n u)^2
  have hCinterval : renUniformSubpower Cinterval := by dsimp only [Cinterval]; ren_budget2
  let Csep := fun n u=>2/sep n u
  have hCsep : renUniformSubpower Csep := by dsimp only [Csep]; ren_budget2
  intro i
  fin_cases i
  · exact hC₁
  · exact hCprofile
  · exact hCplate
  · exact hCfinal
  · exact hCinterval
  · exact hCsep
  · change renUniformSubpower (fun n u=>(H n u:ℝ)^2)
    simpa only [H',Nat.cast_pow] using hH'

/-- A single original loss exponent works for every fixed bounded
geometry, with only the depth threshold depending on its width. -/
theorem renIntermediateFinalCosts_absorb_fixed_width
    (d j : ℕ) (τ v cap : ℝ) (hd : 0 < d) (hτ : 0 < τ) (hv : 0 < v) (hcap : 0 < cap) :
    ∃ ε : ℝ,ε>0 ∧ ε ≤ τ/4 ∧ ε ≤ cap ∧ ∀ B : ℝ,1 ≤ B  →
      ∃ N : ℕ,∀ n≥N,
        let δ := renDepthRadius n
        let x := δ^(-ε)
        2 ≤ x ∧ ∀ i:Fin 7,renIntermediateFinalCostVector d j τ B x i ≤ δ^(-v) := by
  let f := fun (i:Fin 7) (_:ℕ) (x:Fin 2 → ℝ)=>renIntermediateFinalCostVector d j τ (x 0) (x 1) i
  obtain ⟨ε₀,hε₀,N,hN⟩ := ren_subpower_finite_family (Finset.univ:Finset (Fin 7)) f
    (fun i _=>renIntermediateFinalCosts_subpower_width_input d j τ hd hτ i) v hv
  let ε := min ε₀ (min (τ/4) cap)
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) hcap)
  obtain ⟨N',hN'⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero ε hε).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  refine ⟨ε,hε,(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro B hB
  obtain ⟨NB,hNB⟩ := renDepthRadius_eventually_neg_ge ε B hε
  refine ⟨max NB (max N N'),?_⟩
  intro n hn
  dsimp only
  have hδ := renDepthRadius_pos n
  have hδ1 : renDepthRadius n ≤ 1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  let x := renDepthRadius n^(-ε)
  have hx : 2 ≤ x := by
    unfold x
    rw [Real.rpow_neg hδ.le,←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ ε)).mpr (by linarith [hN' n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))])
  let z : Fin 2 → ℝ := ![B,x]
  have hz : ∀ i,1 ≤ z i ∧ z i ≤ renDepthRadius n^(-ε₀) := by
    intro i
    have H := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left ε₀ (min (τ/4) cap)))
    fin_cases i
    · change 1 ≤ B ∧ B ≤ renDepthRadius n^(-ε₀)
      exact ⟨hB,(hNB n ((le_max_left _ _).trans hn)).trans H⟩
    · change 1 ≤ x ∧ x ≤ renDepthRadius n^(-ε₀)
      exact ⟨by linarith,H⟩
  refine ⟨hx,?_⟩
  intro i
  exact (hN n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) z hz i (Finset.mem_univ _)).2

end
end Falconer
