import Falconer.RenBranchInitialBudget

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators Topology

/-- Exact all-scale absolute gain from original graph ratio gain.
The bounded omitted remainder (<T), original rank-one degree floor,
original tube count, and logarithmic chain factors are all paid in the
uniform small exponent. No independence of the actual graph factors
is assumed or needed by this arithmetic step. -/
theorem renBranch_final_absolute_gain_width_uniform
    (T L : ℕ) (hT : 0 < T) (q g : ℝ)
    (hq : 0 ≤ q) (hg : 0<g) :
    ∃ ε:ℝ, 0<ε ∧ ∀ A Cj:ℝ, 1≤A → 1≤Cj → ∃ N₀:ℕ, ∀ N ≥ N₀,∀ K J D S : ℝ,
      1 ≤ K → 1 ≤ J → 0<D → 0 ≤ S →
      K ≤ renDepthRadius N^(-ε) → J ≤ Cj*(N+1:ℕ) →
      (K*A^q)⁻¹ ≤ D*renDepthRadius N^q →
      (2:ℝ)^((q+g)*(T*(N/T):ℕ))  ≤  (512*J^4)^L*16*J^2*(S/D) →
      ((2:ℝ)^N)^(2*q+ε) ≤ S := by
  let Jf := fun (N:ℕ) (x:Fin 3→ℝ)=>x 1*(N+1:ℕ)
  let P := fun (N:ℕ) (x:Fin 3→ℝ)=>
      (512*(Jf N x)^4)^L*16*(Jf N x)^2*(2:ℝ)^((q+g)*(T:ℝ))*x 0*(x 2)^q
  have hJf : renUniformSubpower Jf := ren_subpower_mul
    (ren_subpower_input 1)
    (by simpa only [one_mul] using ren_subpower_depth_add (ι:=Fin 3) 1 1 (by norm_num))
  have hP : renUniformSubpower P := ren_subpower_mul
    (ren_subpower_mul (ren_subpower_mul (ren_subpower_mul
      (ren_subpower_mul (ren_subpower_pow (ren_subpower_mul
        (ren_subpower_const 512 (by norm_num)) (ren_subpower_pow hJf 4)) L)
        (ren_subpower_const 16 (by norm_num))) (ren_subpower_pow hJf 2))
        (ren_subpower_const _ (by positivity))) (ren_subpower_input 0))
      (ren_subpower_rpow (ren_subpower_input 2) q)
  obtain ⟨e,he,N₀,H⟩ := hP (g/2) (by positivity)
  let ε := min e (g/4)
  have hε : 0<ε := lt_min he (by positivity)
  refine ⟨ε,hε,?_⟩
  intro A Cj hA hCj
  have hFixedPos : 0<max A Cj := (by linarith : 0<A).trans_le (le_max_left _ _)
  obtain ⟨N₁,H₁⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero ε hε).eventually (gt_mem_nhds (inv_pos.mpr hFixedPos)))
  refine ⟨max N₀ N₁,?_⟩
  intro N hN K J D S hK hJ hD hS hKb hJb hfloor hratio
  let x : Fin 3→ℝ := ![K,Cj,A]
  have hδ : 0<renDepthRadius N := renDepthRadius_pos N
  have hδ1 : renDepthRadius N ≤ 1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hFixed : max A Cj ≤ renDepthRadius N^(-ε) := by
    rw [Real.rpow_neg (renDepthRadius_pos N).le]
    exact (le_inv_comm₀ hFixedPos (Real.rpow_pos_of_pos (renDepthRadius_pos N) ε)).mpr (H₁ N (by omega)).le
  have hx : ∀ i,1 ≤ x i ∧ x i ≤ renDepthRadius N^(-e) := by
    intro i
    have H' := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left e (g/4)))
    fin_cases i
    · exact ⟨hK,hKb.trans H'⟩
    · exact ⟨hCj,(le_max_right _ _).trans (hFixed.trans H')⟩
    · exact ⟨hA,(le_max_left _ _).trans (hFixed.trans H')⟩
  have Hloss := (H N (by omega) x hx).2
  let F := (512*J^4)^L*16*J^2
  let A₁ := (2:ℝ)^((q+g)*(T:ℝ))
  have hF : 0 ≤ F := by unfold F; positivity
  have hA₁ : 0<A₁ := by unfold A₁; positivity
  have hAq : 0<A^q := Real.rpow_pos_of_pos (by linarith) _
  have hLoss : F*A₁*K*A^q ≤ renDepthRadius N^(-(g/2)) := by
    apply le_trans _ Hloss
    unfold F A₁ P
    change (512*J^4)^L*16*J^2*(2:ℝ)^((q+g)*(T:ℝ))*K*A^q  ≤
      (512*(Jf N x)^4)^L*16*(Jf N x)^2*(2:ℝ)^((q+g)*(T:ℝ))*K*A^q
    have hJJ : J ≤ Jf N x := hJb
    gcongr
  let m := N/T
  have hn : N ≤ T*m+T := by
    unfold m
    have H := Nat.div_add_mod N T
    have Hr := Nat.mod_lt N hT
    omega
  have hnR : (N:ℝ) ≤ ((T*m:ℕ):ℝ)+T := by exact_mod_cast hn
  have hshift : (2:ℝ)^((q+g)*(N:ℝ))  ≤  A₁*(2:ℝ)^((q+g)*((T*m:ℕ):ℝ)) := by
    unfold A₁
    rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hnR (show 0 ≤ q+g by linarith)]
  have hR : (2:ℝ)^((q+g)*(N:ℝ))*D ≤ A₁*F*S := by
    have h := hshift.trans (mul_le_mul_of_nonneg_left hratio hA₁.le)
    have hh := mul_le_mul_of_nonneg_right h hD.le
    change (2:ℝ)^((q+g)*(N:ℝ))*D ≤ _
    calc
      _  ≤  _ := hh
      _ = _ := by unfold F; field_simp [hD.ne']; ring
  have hDegree : (2:ℝ)^(q*(N:ℝ)) ≤ K*A^q*D := by
    have hKA : 0<K*A^q := mul_pos (by linarith) hAq
    have H' := mul_le_mul_of_nonneg_left hfloor hKA.le
    rw [mul_inv_cancel₀ hKA.ne'] at H'
    have H'' : (renDepthRadius N^q)⁻¹ ≤ K*A^q*D := by
      rw [←one_div]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr
      simpa [mul_assoc] using H'
    rwa [←Real.rpow_neg hδ.le,renBranch_depth_negative_power] at H''
  have hTot : (2:ℝ)^((2*q+g)*(N:ℝ)) ≤ (F*A₁*K*A^q)*S := by
    calc
      _ = (2:ℝ)^((q+g)*(N:ℝ))*(2:ℝ)^(q*(N:ℝ)) := by
        rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]; congr 1; ring
      _  ≤  (2:ℝ)^((q+g)*(N:ℝ))*(K*A^q*D) :=
        mul_le_mul_of_nonneg_left hDegree (by positivity)
      _ = (K*A^q)*((2:ℝ)^((q+g)*(N:ℝ))*D) := by ring
      _  ≤  (K*A^q)*(A₁*F*S) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  have hTot' := hTot.trans (mul_le_mul_of_nonneg_right hLoss hS)
  rw [renBranch_depth_negative_power] at hTot'
  have hGain : (2:ℝ)^((2*q+g/2)*(N:ℝ)) ≤ S := by
    apply (le_of_mul_le_mul_left _ (show 0<(2:ℝ)^(g/2*(N:ℝ)) by positivity))
    rw [←Real.rpow_add (by norm_num : 0<(2:ℝ))]
    convert hTot' using 1
    congr 1
    ring
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  apply le_trans _ hGain
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hε' : ε ≤ g/2 := (min_le_right _ _).trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (α:=ℝ) N)]

end
end Falconer
