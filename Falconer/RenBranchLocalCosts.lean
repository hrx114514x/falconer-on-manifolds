import Falconer.RenUniformSubpower

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

theorem renDepthRadius_neg_rpow (n : ℕ) (x : ℝ) :
    renDepthRadius n^(-x)=(2:ℝ)^(x*(n:ℝ)) := by
  rw [renDepthRadius_rpow_exp,Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ))]
  congr 1
  ring

/-- A fixed number of original branch-chain selections and one exact
high-slope thinning lose at most the physical-scale exponent budget,
as long as the branch block depth is chosen before the final scale
and the retained interval has a positive depth fraction. -/
theorem renBranchLocal_explicit_exponent
    (T m ℓ L : ℕ) (η τ E : ℝ)
    (hT : 0<T) (hη : 0<η) (hτ : 0<τ)
    (hℓ : τ*(m:ℝ) ≤ ℓ) (hℓm : ℓ ≤ m)
    (hblock : (L:ℝ)+3 ≤ η*τ*(T:ℝ)/4) (hE : E ≤ η*(ℓ:ℝ)/4)
    (K : ℝ) (hK : K ≤ renDepthRadius (T*m)^(-η*τ/4)) :
    K*(2:ℝ)^(L*m+3*ℓ)*(2:ℝ)^(E*T) ≤ renDepthRadius (T*ℓ)^(-η) := by
  rw [show -η*τ/4=-(η*τ/4) by ring,renDepthRadius_neg_rpow] at hK
  rw [renDepthRadius_neg_rpow]
  calc
    _  ≤  (2:ℝ)^((η*τ/4)*((T*m:ℕ):ℝ))*(2:ℝ)^(L*m+3*ℓ)*(2:ℝ)^(E*T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) (Real.rpow_nonneg (by norm_num) _)
    _ = (2:ℝ)^((η*τ/4)*((T*m:ℕ):ℝ)+(L*m+3*ℓ:ℕ)+(E*T)) := by
      rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num : 0<(2:ℝ)),←Real.rpow_add (by norm_num : 0<(2:ℝ))]
    _  ≤  _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have h1' : (ℓ:ℝ) ≤ m := by exact_mod_cast hℓm
      have h2 := mul_le_mul_of_nonneg_right hblock (Nat.cast_nonneg (α:=ℝ) m)
      have h3 := mul_le_mul_of_nonneg_left hℓ (show 0 ≤ η*(T:ℝ)/4 by positivity)
      have h4 := mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (α:=ℝ) T)
      nlinarith only [h1',h2,h3,h4,show 0 ≤ η*(T:ℝ)*ℓ by positivity]

/-- All polynomial fixed losses, initial subpower profile costs and
initial logarithmic envelopes fit the global small prefactor budget. -/
theorem renBranchLocal_subpower_prefactors
    (L d T : ℕ) (q A H₀ : ℝ) (hq : 0 ≤ q) (hA : 0<A) (hH : 0<H₀)
    (η τ : ℝ) (hη : 0<η) (hτ : 0<τ) :
    ∃ ε : ℝ,ε>0 ∧ ∃ N : ℕ,∀ n≥N,∀ Kp Kt J : ℝ,
      1 ≤ Kp → 1 ≤ Kt → 1 ≤ J →
      Kp ≤ renDepthRadius n^(-ε) → Kt ≤ renDepthRadius n^(-ε) → J ≤ renDepthRadius n^(-ε) →
      Kp*(32*J^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T) ≤ renDepthRadius n^(-η*τ/4) ∧
      Kt*(H₀*J^4)^L ≤ renDepthRadius n^(-η*τ/4) ∧
      ((1+(n+1:ℕ)*2^q)*(4:ℝ)^q*A^q)*(Kp*(32*J^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T))*(Kt*(H₀*J^4)^L) ≤ renDepthRadius n^(-η*τ/4) := by
  let p := fun (n:ℕ) (x : Fin 3→ℝ)=>x 0*(32*(x 2)^7)^L*(4:ℝ)^d*(2:ℝ)^(d*T)
  let t := fun (n:ℕ) (x : Fin 3→ℝ)=>x 1*(H₀*(x 2)^4)^L
  let w := fun (n:ℕ) (x : Fin 3→ℝ)=>((1+(n+1:ℕ)*2^q)*(4:ℝ)^q*A^q)*p n x*t n x
  have hp : renUniformSubpower p := ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul (ren_subpower_input 0) (ren_subpower_pow
      (ren_subpower_mul (ren_subpower_const 32 (by norm_num)) (ren_subpower_pow (ren_subpower_input 2) 7)) L))
      (ren_subpower_const _ (by positivity))) (ren_subpower_const _ (by positivity))
  have ht : renUniformSubpower t := ren_subpower_mul (ren_subpower_input 1) (ren_subpower_pow
    (ren_subpower_mul (ren_subpower_const H₀ hH) (ren_subpower_pow (ren_subpower_input 2) 4)) L)
  have hw : renUniformSubpower w := ren_subpower_mul (ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul
      (ren_subpower_add (ren_subpower_const 1 (by norm_num))
        (ren_subpower_mul (by simpa only [one_mul] using (ren_subpower_depth_add (ι:=Fin 3) 1 1 (by norm_num))) (ren_subpower_const _ (by positivity))))
      (ren_subpower_const _ (by positivity))) (ren_subpower_const _ (Real.rpow_pos_of_pos hA _))) hp) ht
  obtain ⟨εp,hεp,Np,hpN⟩ := hp (η*τ/4) (by positivity)
  obtain ⟨εt,hεt,Nt,htN⟩ := ht (η*τ/4) (by positivity)
  obtain ⟨εw,hεw,Nw,hwN⟩ := hw (η*τ/4) (by positivity)
  let ε := min (min εp εt) εw
  let N := max (max Np Nt) Nw
  have hε : 0<ε := lt_min (lt_min hεp hεt) hεw
  refine ⟨ε,hε,N,?_⟩
  intro n hn Kp Kt J hp0 ht0 hj hp1 ht1 hj1
  let x : Fin 3→ℝ := ![Kp,Kt,J]
  have hx : ∀ i,1 ≤ x i ∧ x i ≤ renDepthRadius n^(-ε) := by
    intro i
    fin_cases i
    · exact ⟨hp0,hp1⟩
    · exact ⟨ht0,ht1⟩
    · exact ⟨hj,hj1⟩
  have hδ := renDepthRadius_pos n
  have hδ1 : renDepthRadius n ≤ 1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hX (a : ℝ) (ha : ε ≤ a) : ∀ i,1 ≤ x i ∧ x i ≤ renDepthRadius n^(-a) :=
    fun i=>⟨(hx i).1,(hx i).2.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg ha))⟩
  have hεp' : ε ≤ εp := (min_le_left _ _).trans (min_le_left _ _)
  have hεt' : ε ≤ εt := (min_le_left _ _).trans (min_le_right _ _)
  have hεw' : ε ≤ εw := min_le_right _ _
  have hNp : Np ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hNt : Nt ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hNw : Nw ≤ n := (le_max_right _ _).trans hn
  rw [show -η*τ/4=-(η*τ/4) by ring]
  refine ⟨?_,?_,?_⟩
  · simpa [p,x] using (hpN n hNp x (hX εp hεp')).2
  · simpa [t,x] using (htN n hNt x (hX εt hεt')).2
  · simpa [p,t,w,x] using (hwN n hNw x (hX εw hεw')).2

end
end Falconer
