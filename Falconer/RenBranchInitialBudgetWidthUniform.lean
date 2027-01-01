import Falconer.RenBranchInitialBudget
namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators Topology
/-- Polynomial logarithmic envelope and fixed initial fibre loss are
absorbed before paying uniform branch selection. For fixed T chosen
before resolution, all quantities are uniform in the actual input graph. -/
theorem renBranch_initial_numeric_budget_width_uniform
    (d T : ℕ) (hT : 0 < T) (eOrig eCost : ℝ)
    (heOrig : 0<eOrig) (heCost : 0<eCost)
    (hbit : (1:ℝ)/T ≤ eOrig/4)
    (hUniform : ((d*T+1:ℕ):ℝ) ≤ (2:ℝ)^(eOrig/4*(T:ℝ))) :
    ∃ ε:ℝ, 0<ε ∧ ∀ L Cj A₀ : ℝ, 1≤L → 1≤Cj → 1≤A₀ → ∃ N₀ : ℕ,∀ N ≥ N₀,∀ K Kt J : ℝ,
      1 ≤ K → 1 ≤ Kt → 1 ≤ J →
      K ≤ renDepthRadius N^(-ε) → Kt ≤ renDepthRadius N^(-ε) →
      J ≤ Cj*(N+1:ℕ) →
      let m := N/T
      let Kinit := 2*J^2*K*L*(((d*T+1)^m:ℕ):ℝ)
      let E := eOrig/2*((T*m:ℕ):ℝ)
      Kinit ≤ (2:ℝ)^E ∧
      (∀ i ≤ m, (E+(i:ℝ))/(T:ℝ) ≤ eOrig*(m:ℝ)) ∧
      (8*J^2*Kt*A₀) ≤ renDepthRadius (T*m)^(-eCost) ∧
      J ≤ renDepthRadius (T*m)^(-eCost) := by
  let Jf := fun (N:ℕ) (x:Fin 5→ℝ)=>x 3*(N+1:ℕ)
  let X := fun (N:ℕ) (x:Fin 5→ℝ)=>2*(Jf N x)^2*x 0*x 2
  let Y := fun (N:ℕ) (x:Fin 5→ℝ)=>8*(Jf N x)^2*x 1*x 4
  have hJf : renUniformSubpower Jf := ren_subpower_mul
    (ren_subpower_input 3)
    (by simpa only [one_mul] using ren_subpower_depth_add (ι:=Fin 5) 1 1 (by norm_num))
  have hX : renUniformSubpower X := ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul (ren_subpower_const 2 (by norm_num))
      (ren_subpower_pow hJf 2)) (ren_subpower_input 0)) (ren_subpower_input 2)
  have hY : renUniformSubpower Y := ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul (ren_subpower_const 8 (by norm_num))
      (ren_subpower_pow hJf 2)) (ren_subpower_input 1)) (ren_subpower_input 4)
  obtain ⟨εX,hεX,NX,HX⟩ := hX (eOrig/8) (by positivity)
  obtain ⟨εY,hεY,NY,HY⟩ := hY (eCost/2) (by positivity)
  obtain ⟨εJ,hεJ,NJ,HJ⟩ := hJf (eCost/2) (by positivity)
  let ε := min (min εX εY) εJ
  have hε : 0<ε := lt_min (lt_min hεX hεY) hεJ
  refine ⟨ε,hε,?_⟩
  intro L Cj A₀ hL hCj hA₀
  have hFixedPos : 0<max L (max Cj A₀) := (by linarith : 0<L).trans_le (le_max_left _ _)
  obtain ⟨NC',HC'⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero ε hε).eventually (gt_mem_nhds (inv_pos.mpr hFixedPos)))
  let N₀ := max NC' (max (2*T) (max (max NX NY) NJ))
  refine ⟨N₀,?_⟩
  intro N hN K Kt J hK hKt hJ hKbound htbound hJbound
  let m := N/T
  let E := eOrig/2*((T*m:ℕ):ℝ)
  have hnLarge : 2*T ≤ N := by dsimp [N₀] at hN; omega
  have hn := renBranch_complete_depth N T hT hnLarge
  have hn' : (N:ℝ) ≤ 2*((T*m:ℕ):ℝ) := by
    exact_mod_cast (by simpa [m,Nat.mul_assoc] using hn.2 : N≤2*(T*m))
  let x : Fin 5→ℝ := ![K,Kt,L,Cj,A₀]
  have hFixed : max L (max Cj A₀) ≤ renDepthRadius N^(-ε) := by
    rw [Real.rpow_neg (renDepthRadius_pos N).le]
    exact (le_inv_comm₀ hFixedPos (Real.rpow_pos_of_pos (renDepthRadius_pos N) ε)).mpr (HC' N (by dsimp [N₀] at hN; omega)).le
  have hx (a:ℝ) (ha:ε ≤ a) : ∀ i,1 ≤ x i ∧ x i ≤ renDepthRadius N^(-a) := by
    have H := Real.rpow_le_rpow_of_exponent_ge (renDepthRadius_pos N)
      (show renDepthRadius N ≤ 1 by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num))
      (neg_le_neg ha)
    intro i
    fin_cases i
    · exact ⟨hK,hKbound.trans H⟩
    · exact ⟨hKt,htbound.trans H⟩
    · exact ⟨hL,(le_max_left _ _).trans (hFixed.trans H)⟩
    · exact ⟨hCj,((le_max_left _ _).trans (le_max_right _ _)).trans (hFixed.trans H)⟩
    · exact ⟨hA₀,((le_max_right _ _).trans (le_max_right _ _)).trans (hFixed.trans H)⟩
  have hNX : NX ≤ N := by dsimp [N₀] at hN; omega
  have hNY : NY ≤ N := by dsimp [N₀] at hN; omega
  have hNJ : NJ ≤ N := by dsimp [N₀] at hN; omega
  have hXb := (HX N hNX x (hx εX ((min_le_left _ _).trans (min_le_left _ _)))).2
  have hYb := (HY N hNY x (hx εY ((min_le_left _ _).trans (min_le_right _ _)))).2
  have hJb := (HJ N hNJ x (hx εJ (min_le_right _ _))).2
  have hJf' : J ≤ Jf N x := hJbound
  have hXb' : 2*J^2*K*L ≤ renDepthRadius N^(-(eOrig/8)) := by
    apply le_trans _ hXb
    change 2*J^2*K*L ≤ 2*(Jf N x)^2*K*L
    gcongr
  have hYb' : 8*J^2*Kt*A₀ ≤ renDepthRadius N^(-(eCost/2)) := by
    apply le_trans _ hYb
    change 8*J^2*Kt*A₀ ≤ 8*(Jf N x)^2*Kt*A₀
    gcongr
  have hJb' : J ≤ renDepthRadius N^(-(eCost/2)) := hJbound.trans hJb
  have hXpow : 2*J^2*K*L ≤ (2:ℝ)^(eOrig/4*((T*m:ℕ):ℝ)) := by
    rw [renBranch_depth_negative_power] at hXb'
    apply hXb'.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have H := mul_le_mul_of_nonneg_left hn' (show 0≤eOrig/8 by positivity)
    linarith only [H]
  have hYpow : 8*J^2*Kt*A₀ ≤ renDepthRadius (T*m)^(-eCost) := by
    rw [renBranch_depth_negative_power] at hYb' ⊢
    apply hYb'.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have H := mul_le_mul_of_nonneg_left hn' (show 0≤eCost/2 by positivity)
    linarith only [H]
  have hJpow : J ≤ renDepthRadius (T*m)^(-eCost) := by
    rw [renBranch_depth_negative_power] at hJb' ⊢
    apply hJb'.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have H := mul_le_mul_of_nonneg_left hn' (show 0≤eCost/2 by positivity)
    linarith only [H]
  have hUnif : (((d*T+1)^m:ℕ):ℝ) ≤ (2:ℝ)^(eOrig/4*((T*m:ℕ):ℝ)) := by
    rw [Nat.cast_pow]
    calc
      _  ≤  ((2:ℝ)^(eOrig/4*(T:ℝ)))^m := pow_le_pow_left₀ (by positivity) hUniform m
      _ = _ := by rw [←Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]; congr 1; push_cast; ring
  have hKinit : 2*J^2*K*L*(((d*T+1)^m:ℕ):ℝ) ≤ (2:ℝ)^E := by
    calc
      _  ≤  (2:ℝ)^(eOrig/4*((T*m:ℕ):ℝ))*(2:ℝ)^(eOrig/4*((T*m:ℕ):ℝ)) :=
        mul_le_mul hXpow hUnif (by positivity) (by positivity)
      _ = _ := by rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]; unfold E; congr 1; ring
  refine ⟨hKinit,?_,hYpow,hJpow⟩
  intro i hi
  have hTR : 0<(T:ℝ) := by exact_mod_cast hT
  have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
  have hbit' := (div_le_iff₀ hTR).mp hbit
  apply (div_le_iff₀ hTR).mpr
  change eOrig/2*((T*m:ℕ):ℝ)+(i:ℝ)≤eOrig*(m:ℝ)*T
  push_cast
  nlinarith only [hi',mul_le_mul_of_nonneg_right hbit' (Nat.cast_nonneg (α:=ℝ) m)]

end
end Falconer
