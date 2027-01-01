import Falconer.RenOSWDenseBall
import Falconer.RenOSWEliminate
import Falconer.RenScalarRefinedInterval

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators
set_option maxHeartbeats 500000

/-- From uniform positive entropy density to a rough interval cover.
The only analytic input is the high-dimensional-density Fourier
estimate at exponent 1, not any low-exponent sum-product theorem.
All affine normalizations are cleared inside generated arithmetic. -/
theorem renOSW_dense_generated_interval {lam C : ℝ} (hlam : 0 < lam) (hC : 0 ≤ C)
    (hFourier : ∀ C₀≥2,renRealProductFourierDecay 1 C₀) :
    ∃ J : ℕ, ∀ᶠ R : ℝ in atTop,
      ∀ (ι : Type) [Fintype ι] (y : ι → ℝ) (S : Set ℝ) (j : ℕ),
      0∈S  →  1∈S  →
      lam ≤ R⁻¹*(Fintype.card ι:ℝ)  →
      (∀p,y p∈renScalarGenerated S j)  →  (∀p,|y p| ≤ C)  →
      (∀p q,p≠q → R⁻¹ ≤ |y p-y q|)  →
      ∀ t : ℝ,|t| ≤ 1  →
      ∃ a∈renScalarGenerated S (j+J), |t-a| ≤ R^(-1/16:ℝ) := by
  obtain ⟨B,hB⟩ := exists_nat_ge C
  let D:=2*B+1
  let A:=D+B
  let C₀ := max 2 ((2*(D:ℝ)+2)/lam)
  have hD : 1 ≤ (D:ℝ) := by unfold D; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) B]
  have hD0 : 0 < (D:ℝ) := by linarith
  obtain ⟨k,m,hk,hm,r₀,ω,hr₀,hω,N₀,Hdense⟩ := renFiniteProduct_dense_interval
    (by norm_num : (0:ℝ) < 1) (le_max_left _ _) (hFourier C₀ (le_max_left _ _))
  obtain ⟨L,hL⟩ := exists_nat_ge r₀⁻¹
  have hL0 : 0 < (L:ℝ) := (inv_pos.mpr hr₀).trans_le hL
  let Q := (L:ℝ)*(D:ℝ)^k
  have hQ : 0 < Q := by positivity
  have hQL : (L:ℝ) ≤ Q := by
    unfold Q
    exact le_mul_of_one_le_right hL0.le (one_le_pow₀ hD)
  refine ⟨A+k+m+L+3,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*(N₀:ℝ)),
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/16)).eventually_ge_atTop (Q*(2:ℝ)^(1/4:ℝ)/ω)]
      with R hR hRN hRE
  intro ι _ y S j h₀ h₁ hmass hyg hyb hysep t ht
  have hR0 : 0 < R := by linarith
  let σ:=R⁻¹
  have hσ : 0 < σ := inv_pos.mpr hR0
  let N : ℕ:=⌈R/2⌉₊
  have hNlo : R/2 ≤ N := Nat.le_ceil _
  have hNhi : (N:ℝ) ≤ R := by
    have H:=Nat.ceil_lt_add_one (show 0 ≤ R/2 by positivity)
    linarith
  have hNp : 0 < (N:ℝ) := (by positivity : 0 < R/2).trans_le hNlo
  have hN : 0 < N := by exact_mod_cast hNp
  have hNN : N₀ ≤ N := by exact_mod_cast (show (N₀:ℝ) ≤ N by linarith)
  have hσN : σ ≤ (N:ℝ)⁻¹ := inv_anti₀ hNp hNhi
  let W := fun _ : ι=>(Fintype.card ι:ℝ)⁻¹
  let X := fun i=>(y i+(A:ℝ))/(D:ℝ)
  have hcard : 0 < (Fintype.card ι:ℝ) := by
    by_contra H
    have H' : (Fintype.card ι:ℝ)≤0 := le_of_not_gt H
    exact (not_le_of_gt hlam) (hmass.trans (mul_nonpos_of_nonneg_of_nonpos hσ.le H'))
  have hW : ∀i,0 ≤ W i := fun _=>by positivity
  have htW : ∑i,W i=1 := by simp [W,nsmul_eq_mul,hcard.ne']
  have hX : ∀i,1 ≤ X i ∧ X i ≤ 2 := by
    intro i
    obtain ⟨hl,hu⟩:=abs_le.mp (hyb i)
    unfold X
    constructor
    · apply (le_div_iff₀ hD0).mpr
      unfold A D
      push_cast
      linarith
    · apply (div_le_iff₀ hD0).mpr
      unfold A D
      push_cast
      linarith
  have hPair (r : ℝ) (hr : σ ≤ r) (_ : r ≤ 1) :
      renFinitePairMass W X r ≤ C₀*r^(1:ℝ) := by
    apply renFinitePairMass_of_balls W X hW htW
    intro c
    have H := renOSW_dense_ball y hσ hlam hD hr hmass hysep (c:=c) (A:=(A:ℝ))
    change renFiniteBallMass W X r c ≤ _
    rw [Real.rpow_one]
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hσ.le.trans hr))
  have ht' : |t/Q| ≤ r₀ := by
    rw [abs_div,abs_of_pos hQ,div_le_iff₀ hQ]
    have H := mul_le_mul_of_nonneg_right (hL.trans hQL) hr₀.le
    rw [inv_mul_cancel₀ hr₀.ne'] at H
    exact ht.trans (by simpa [mul_comm] using H)
  obtain ⟨f,g,Hfg⟩ := Hdense W X σ N hσ hN hNN hσN hX hW htW hPair (t/Q) ht'
  let F := fun i : ι=>y i+(A:ℝ)
  let P := (∑ i,∏ l,F (f i l))-(∑ i,∏ l,F (g i l))
  have he : (D:ℝ)^k*((∑ i,∏ l,X (f i l))-(∑ i,∏ l,X (g i l)))=P := by
    have hp (u : Fin m → Fin k → ι) : (D:ℝ)^k*(∑ i,∏ l,X (u i l))=(∑ i,∏ l,F (u i l)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold X F
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      field_simp
    rw [mul_sub,hp,hp]
  have hFg (i : ι) : F i∈renScalarGenerated S (j+A+1) := by
    exact Or.inr ⟨_,renScalarGenerated_mono_stage S (by omega) (hyg i),_,
      renScalarGenerated_mono_stage S (by omega) (renOSWGenerated_nat S h₀ h₁ A),Or.inl rfl⟩
  have hPg : P∈renScalarGenerated S (j+A+k+m+1) := by
    obtain ⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨m',rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hsum (u : Fin (m'+1) → Fin (k'+1) → ι) :
        (∑ i,∏ l,F (u i l))∈renScalarGenerated S (((j+A+1)+k')+m') :=
      renScalarGenerated_stage_sum S m' ((j+A+1)+k') _ (fun i=>
        renScalarGenerated_stage_prod S k' (j+A+1) _ (fun l=>hFg (u i l)))
    exact renScalarGenerated_mono_stage S (by omega)
      (show P∈renScalarGenerated S ((((j+A+1)+k')+m')+1) from Or.inr ⟨_,hsum f,_,hsum g,Or.inr (Or.inl rfl)⟩)
  have hLg : (L:ℝ)*P∈renScalarGenerated S (j+(A+k+m+L+3)) := by
    apply renScalarGenerated_mono_stage S (show j+A+k+m+L+2 ≤ j+(A+k+m+L+3) by omega)
    exact Or.inr ⟨_,renScalarGenerated_mono_stage S (by omega) (renOSWGenerated_nat S h₀ h₁ L),_,
      renScalarGenerated_mono_stage S (by omega) hPg,Or.inr (Or.inr rfl)⟩
  refine ⟨(L:ℝ)*P,hLg,?_⟩
  have hscaled : t-(L:ℝ)*P=Q*(t/Q-((∑ i,∏ l,X (f i l))-(∑ i,∏ l,X (g i l)))) := by
    calc
      _ = t-Q*((∑ i,∏ l,X (f i l))-(∑ i,∏ l,X (g i l))) := by unfold Q; rw [mul_assoc,he]
      _ = _ := by
        have H' : Q*(t/Q)=t := by field_simp
        linear_combination -H'
  rw [hscaled,abs_mul,abs_of_pos hQ]
  calc
    _  ≤  Q*((N:ℝ)^(-1/4:ℝ)/ω) := mul_le_mul_of_nonneg_left Hfg hQ.le
    _  ≤  Q*((R/2)^(-1/4:ℝ)/ω) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hNlo (by norm_num)) hω.le) hQ.le
    _ = (Q*(2:ℝ)^(1/4:ℝ)/ω)*R^(-1/4:ℝ) := by
      rw [Real.div_rpow hR0.le (by norm_num),show (-1/4:ℝ)=-(1/4) by norm_num,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp  <;> ring
    _  ≤  R^(3/16:ℝ)*R^(-1/4:ℝ) := mul_le_mul_of_nonneg_right hRE (by positivity)
    _ = _ := by rw [←Real.rpow_add hR0]; congr 1; norm_num

end
end Falconer
