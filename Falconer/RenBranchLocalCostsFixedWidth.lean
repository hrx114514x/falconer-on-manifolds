import Falconer.RenBranchLocalCosts

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators

/-- Local branch-chain prefactors pay arbitrary fixed geometry and
plate-width constants with a single exponent selected first. Those
constants enter as two further subpower inputs, so only the final
depth threshold depends on their values. -/
theorem renBranchLocal_subpower_prefactors_fixed_width
    (L d T : ℕ) (q η τ : ℝ) (hq : 0 ≤ q) (hη : 0 < η) (hτ : 0 < τ) :
    ∃ ε : ℝ,ε>0 ∧ ∀ A H₀ : ℝ,1 ≤ A → 1 ≤ H₀ → ∃ N : ℕ,∀ n≥N,∀ Kp Kt J : ℝ,
      1 ≤ Kp → 1 ≤ Kt → 1 ≤ J →
      Kp ≤ renDepthRadius n^(-ε) → Kt ≤ renDepthRadius n^(-ε) → J ≤ renDepthRadius n^(-ε) →
      Kp*(32*J^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T) ≤ renDepthRadius n^(-η*τ/4) ∧
      Kt*(H₀*J^4)^L ≤ renDepthRadius n^(-η*τ/4) ∧
      ((1+(n+1:ℕ)*2^q)*(4:ℝ)^q*A^q)*(Kp*(32*J^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T))*(Kt*(H₀*J^4)^L) ≤ renDepthRadius n^(-η*τ/4) := by
  let p := fun (n:ℕ) (x : Fin 5→ℝ)=>x 0*(32*(x 2)^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T)
  let t := fun (n:ℕ) (x : Fin 5→ℝ)=>x 1*(x 4*(x 2)^4)^L
  let w := fun (n:ℕ) (x : Fin 5→ℝ)=>((1+(n+1:ℕ)*2^q)*(4:ℝ)^q*(x 3)^q)*p n x*t n x
  have hp : renUniformSubpower p := ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul (ren_subpower_input 0) (ren_subpower_pow
      (ren_subpower_mul (ren_subpower_const 32 (by norm_num)) (ren_subpower_pow (ren_subpower_input 2) 7)) L))
      (ren_subpower_const _ (by positivity))) (ren_subpower_const _ (by positivity))
  have ht : renUniformSubpower t := ren_subpower_mul (ren_subpower_input 1) (ren_subpower_pow
    (ren_subpower_mul (ren_subpower_input 4) (ren_subpower_pow (ren_subpower_input 2) 4)) L)
  have hw : renUniformSubpower w := ren_subpower_mul (ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul
      (ren_subpower_add (ren_subpower_const 1 (by norm_num))
        (ren_subpower_mul (by simpa only [one_mul] using (ren_subpower_depth_add (ι:=Fin 5) 1 1 (by norm_num))) (ren_subpower_const _ (by positivity))))
      (ren_subpower_const _ (by positivity))) (ren_subpower_rpow (ren_subpower_input 3) q)) hp) ht
  obtain ⟨εp,hεp,Np,hpN⟩ := hp (η*τ/4) (by positivity)
  obtain ⟨εt,hεt,Nt,htN⟩ := ht (η*τ/4) (by positivity)
  obtain ⟨εw,hεw,Nw,hwN⟩ := hw (η*τ/4) (by positivity)
  let ε := min (min εp εt) εw
  have hε : 0 < ε := lt_min (lt_min hεp hεt) hεw
  refine ⟨ε,hε,?_⟩
  intro A H₀ hA hH
  obtain ⟨NA,hNA⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero ε hε).eventually
    (gt_mem_nhds (show 0 < 1/A by positivity)))
  obtain ⟨NH,hNH⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero ε hε).eventually
    (gt_mem_nhds (show 0 < 1/H₀ by positivity)))
  let N := max (max Np Nt) (max Nw (max NA NH))
  refine ⟨N,?_⟩
  intro n hn Kp Kt J hp0 ht0 hj hp1 ht1 hj1
  have hδ := renDepthRadius_pos n
  have hδ1 : renDepthRadius n ≤ 1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hA' : A ≤ renDepthRadius n^(-ε) := by
    rw [Real.rpow_neg hδ.le]
    have hh := hNA n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    rw [←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr (by
      have hh' := (lt_div_iff₀ (by linarith : 0 < A)).mp hh
      simpa [mul_comm] using hh'.le)
  have hH' : H₀ ≤ renDepthRadius n^(-ε) := by
    rw [Real.rpow_neg hδ.le]
    have hh := hNH n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    rw [←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr (by
      have hh' := (lt_div_iff₀ (by linarith : 0 < H₀)).mp hh
      simpa [mul_comm] using hh'.le)
  let x : Fin 5→ℝ := ![Kp,Kt,J,A,H₀]
  have hx : ∀ i,1 ≤ x i ∧ x i ≤ renDepthRadius n^(-ε) := by
    intro i
    fin_cases i
    · exact ⟨hp0,hp1⟩
    · exact ⟨ht0,ht1⟩
    · exact ⟨hj,hj1⟩
    · exact ⟨hA,hA'⟩
    · exact ⟨hH,hH'⟩
  have hX (a : ℝ) (ha : ε ≤ a) : ∀ i,1 ≤ x i ∧ x i ≤ renDepthRadius n^(-a) :=
    fun i=>⟨(hx i).1,(hx i).2.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg ha))⟩
  have hεp' : ε ≤ εp := (min_le_left _ _).trans (min_le_left _ _)
  have hεt' : ε ≤ εt := (min_le_left _ _).trans (min_le_right _ _)
  have hεw' : ε ≤ εw := min_le_right _ _
  have hNp : Np ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hNt : Nt ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hNw : Nw ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  rw [show -η*τ/4=-(η*τ/4) by ring]
  refine ⟨?_,?_,?_⟩
  · simpa [p,x] using (hpN n hNp x (hX εp hεp')).2
  · simpa [t,x] using (htN n hNt x (hX εt hεt')).2
  · simpa [p,t,w,x] using (hwN n hNw x (hX εw hεw')).2

end
end Falconer
