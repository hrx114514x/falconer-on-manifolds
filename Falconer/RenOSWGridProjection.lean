import Falconer.RenScalarCoverBridge

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators
open Classical

/-- Genuine equally spaced coefficient grid in [1/2,1]. -/
def renOSW_grid (M : ℕ) (j : Fin M) : ℝ :=
  1/2+(j.val:ℝ)/(2*(M:ℝ))

theorem renOSW_grid_mem (M : ℕ) (j : Fin M) :
    renOSW_grid M j∈Icc (1/2:ℝ) 1 := by
  unfold renOSW_grid
  have hM : 0<(M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hj : (j.val:ℝ)<M := by exact_mod_cast j.isLt
  refine ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (by positivity)),?_⟩
  have H : (j.val:ℝ)/(2*(M:ℝ))≤1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

theorem renOSW_grid_sep (M : ℕ) (hM : 0<M) :
    ∀ i j:Fin M, i≠j → 1/(2*(M:ℝ))≤|renOSW_grid M i-renOSW_grid M j| := by
  intro i j hij
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  have hval : i.val≠j.val := fun h=>hij (Fin.ext h)
  have hab : 1≤|(i.val:ℝ)-(j.val:ℝ)| := by
    rcases lt_or_gt_of_ne hval with h|h
    · have H : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
    · have H : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  unfold renOSW_grid
  rw [show ((1/2:ℝ)+(i.val:ℝ)/(2*(M:ℝ)))-(1/2+(j.val:ℝ)/(2*(M:ℝ)))=
    ((i.val:ℝ)-(j.val:ℝ))/(2*(M:ℝ)) by ring,abs_div,abs_of_pos (show 0<2*(M:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right hab (by positivity)

/-- A fixed affine event averaged over the true coefficient grid.
The rounding loss 5 is explicitly retained. -/
theorem renOSW_grid_affine_count (M : ℕ) (hM : 0<M) {δ u v : ℝ}
    (hδ : 0≤δ) (hv : v≠0) :
    (∑ j:Fin M, if |u+renOSW_grid M j*v|≤2*δ then (1:ℝ) else 0)≤
      8*(M:ℝ)*δ/|v|+5 := by
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  let s := 1/(2*(M:ℝ))
  let R := 2*δ/|v|
  have hs : 0<s := by dsimp [s]; positivity
  have hR : 0≤R := by dsimp [R]; positivity
  have hei (j:Fin M) : |u+renOSW_grid M j*v|≤2*δ ↔ |renOSW_grid M j-(-u/v)|≤R := by
    have he : u+renOSW_grid M j*v = v*(renOSW_grid M j-(-u/v)) := by field_simp [hv]; ring
    rw [he,abs_mul]
    unfold R
    rw [le_div_iff₀ (abs_pos.mpr hv),mul_comm]
  simp_rw [hei,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have H := renSeparated_ball_card_width (renOSW_grid M) hs
    (show 0≤R/s by positivity) (renOSW_grid_sep M hM) (-u/v)
  rw [div_mul_cancel₀ R hs.ne'] at H
  have H' : (((Finset.univ.filter fun j:Fin M=>|renOSW_grid M j-(-u/v)|≤R).card):ℝ)≤
      ((2*⌈R/s⌉+3).toNat:ℝ) := by exact_mod_cast H
  have hc : 0≤(⌈R/s⌉:ℤ) := Int.ceil_nonneg (by positivity)
  have hc2 : 0≤2*(⌈R/s⌉:ℤ)+3 := by omega
  have hcast : (((2*(⌈R/s⌉:ℤ)+3).toNat:ℕ):ℝ)=((2*(⌈R/s⌉:ℤ)+3:ℤ):ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hc2
  rw [hcast] at H'
  push_cast at H'
  have hc' := Int.ceil_lt_add_one (R/s)
  have H'' : 2*(⌈R/s⌉:ℝ)+3≤2*(R/s)+5 := by linarith
  apply H'.trans (H''.trans_eq ?_)
  unfold R s
  field_simp
  ring

/-- In a finite product of coefficient grids, one genuinely large
coordinate difference controls the complete collision count by
separating that coordinate and holding every other one fixed. -/
theorem renOSW_grid_projection_count (M n : ℕ) (hM : 0<M)
    (z : Fin (n+1)→ℝ) (i:Fin (n+1)) {δ : ℝ} (hδ : 0≤δ)
    (hi : z i≠0) :
    (∑ a:Fin (n+1)→Fin M,
      if |∑ j,renOSW_grid M (a j)*z j|≤2*δ then (1:ℝ) else 0)≤
      (M:ℝ)^n*(8*(M:ℝ)*δ/|z i|+5) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1)=>Fin M) i
  let F (a:Fin (n+1)→Fin M) :=
    if |∑ j,renOSW_grid M (a j)*z j|≤2*δ then (1:ℝ) else 0
  change (∑ a,F a)≤_
  have H := Fintype.sum_equiv e (fun p=>F (e p)) F (fun _=>rfl)
  rw [←H,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ ≤ ∑ b:Fin n→Fin M,(8*(M:ℝ)*δ/|z i|+5) := by
      apply Finset.sum_le_sum
      intro b hb
      let u := ∑ j:Fin n,renOSW_grid M (b j)*z (i.succAbove j)
      have he (a:Fin M) : F (e (a,b)) =
          if |u+renOSW_grid M a*z i|≤2*δ then (1:ℝ) else 0 := by
        unfold F
        rw [Fin.sum_univ_succAbove _ i]
        simp only [e,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
        rw [add_comm]
      simp_rw [he]
      exact renOSW_grid_affine_count M hM hδ hi
    _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul] <;> ring

end
end Falconer
