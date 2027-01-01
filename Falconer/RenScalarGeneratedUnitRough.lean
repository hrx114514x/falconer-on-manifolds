import Falconer.RenScalarProductFourierDense
import Falconer.RenScalarRefinedInterval

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000

theorem renSliceScalarMass_subtype_shift (B : Finset ℝ) (w : ℝ→ℝ) (c r : ℝ) :
    (∑ i : ↥B, if |(i:ℝ)+1-c|≤r then w i else 0) =
      renSliceScalarMass B w (c-1) r := by
  unfold renSliceScalarMass
  rw [Finset.sum_filter]
  have H : (∑ i : ↥B, if |(i:ℝ)-(c-1)|≤r then w i else 0)=
      ∑ a∈B, if |a-(c-1)|≤r then w a else 0 :=
    (Finset.sum_subtype B (fun _=>Iff.rfl) (fun a : ℝ=>if |a-(c-1)|≤r then w a else 0)).symm
  rw [←H]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (i:ℝ)+1-c=(i:ℝ)-(c-1) by ring]

/-- The original finite law on [0,1] becomes the actual [1,2] law
by adding the available scalar 1. The checked Fourier-density theorem
then gives a fixed-stage genuine ring cover of a unit interval.
Only a fixed number of additions and multiplications is used. -/
theorem renRealGenerated_unit_rough {α : ℝ} (hα : 0 < α)
    (hFourier : renRealProductFourierDecay α (2*(2:ℝ)^α)) :
    ∃ j : ℕ, ∀ᶠ R : ℝ in atTop,
      ∀ (B : Finset ℝ) (w : ℝ→ℝ),
        0∈B → 1∈B → (∀ y∈B,0≤y ∧ y≤1) → (∀ y∈B,0≤w y) →
        (∑ y∈B,w y)=1 →
        (∀ c ρ, R⁻¹≤ρ → ρ≤1 → renSliceScalarMass B w c ρ≤2*(2*ρ)^α) →
        ∀ t : ℝ, |t|≤1 → ∃ a∈renScalarGenerated (B : Set ℝ) j, |t-a|≤R^(-1/16:ℝ) := by
  let C₀ := 2*(2:ℝ)^α
  have hC₀ : 2≤C₀ := by
    have H := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hα.le
    dsimp [C₀]
    linarith
  obtain ⟨k,m,hk,hm,r₀,ω,hr₀,hω,N₀,Hdense⟩ := renFiniteProduct_dense_interval hα hC₀ hFourier
  obtain ⟨L,hL⟩ := exists_nat_ge r₀⁻¹
  have hLpos : 0 < (L:ℝ) := (inv_pos.mpr hr₀).trans_le hL
  have hLnat : 0<L := by exact_mod_cast hLpos
  let E := (2:ℝ)^(1/4:ℝ)/ω
  refine ⟨k+m+L,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*(N₀:ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually_ge_atTop E,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).eventually_ge_atTop (L:ℝ)]
    with R hR hRN hRE hRL
  intro B w hzero hone hB hw ht hFrost t htarg
  have hR0 : 0<R := by linarith
  let σ:=R⁻¹
  let N : ℕ:=⌈R/2⌉₊
  have hNlo : R/2≤N := Nat.le_ceil _
  have hNhi : (N:ℝ)≤R := by
    have H:=Nat.ceil_lt_add_one (show 0≤R/2 by positivity)
    linarith
  have hNp : 0 < (N:ℝ) := (by positivity : 0<R/2).trans_le hNlo
  have hN : 0<N := by exact_mod_cast hNp
  have hNN : N₀≤N := by exact_mod_cast (show (N₀:ℝ)≤N by linarith)
  have hσ : 0<σ := inv_pos.mpr hR0
  have hσN : σ≤(N:ℝ)⁻¹ := inv_anti₀ hNp hNhi
  let W := fun i : ↥B=>w i
  let X := fun i : ↥B=>(i:ℝ)+1
  have hW : ∀i,0≤W i := fun i=>hw i i.property
  have hWt : ∑i,W i=1 := by
    rw [←Finset.sum_subtype B (fun _=>Iff.rfl)]
    exact ht
  have hX : ∀i,1≤X i ∧ X i≤2 := fun i=>by
    dsimp [X]
    constructor <;> linarith [(hB i i.property).1,(hB i i.property).2]
  have hPair (r : ℝ) (hr : σ≤r) (hr1 : r≤1) :
      renFinitePairMass W X r≤C₀*r^α := by
    apply renFinitePairMass_of_balls W X hW hWt
    intro c
    have H := hFrost (c-1) r hr hr1
    change (∑ i : ↥B, if |(i:ℝ)+1-c|≤r then w i else 0)≤C₀*r^α
    rw [renSliceScalarMass_subtype_shift]
    exact H.trans_eq (by unfold C₀; rw [Real.mul_rpow (by norm_num) (hσ.le.trans hr)]; ring)
  have hErr : (N:ℝ)^(-1/4:ℝ)/ω≤R^(-1/8:ℝ) := by
    calc
      _ ≤ (R/2)^(-1/4:ℝ)/ω := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) hNlo (by norm_num)) hω.le
      _ = E*R^(-1/4:ℝ) := by unfold E; rw [Real.div_rpow hR0.le (by norm_num),show (-1/4:ℝ)=-(1/4) by norm_num,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]; field_simp <;> ring
      _ ≤ R^(1/8:ℝ)*R^(-1/4:ℝ) := mul_le_mul_of_nonneg_right hRE (by positivity)
      _ = _ := by rw [←Real.rpow_add hR0]; congr 1; norm_num
  have ht' : |t/(L:ℝ)|≤r₀ := by
    rw [abs_div,abs_of_pos hLpos,div_le_iff₀ hLpos]
    have H := mul_le_mul_of_nonneg_right hL hr₀.le
    rw [inv_mul_cancel₀ hr₀.ne'] at H
    exact htarg.trans (by simpa [mul_comm] using H)
  obtain ⟨f,g,Hfg⟩ := Hdense W X σ N hσ hN hNN hσN hX hW hWt hPair (t/(L:ℝ)) ht'
  let a:= (∑ i,∏ j,X (f i j))-(∑ i,∏ j,X (g i j))
  have ha : a∈renScalarGenerated (B : Set ℝ) (k+m) := by
    have hentry (i : ↥B) : X i∈renScalarGenerated (B : Set ℝ) 1 :=
      Or.inr ⟨i,i.property,1,hone,Or.inl rfl⟩
    obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨m',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hsum (u : Fin (m'+1)→Fin (k'+1)→↥B) :
        (∑ i,∏ j,X (u i j))∈renScalarGenerated (B : Set ℝ) ((1+k')+m') :=
      renScalarGenerated_stage_sum (B : Set ℝ) m' (1+k') _ (fun i=>
        renScalarGenerated_stage_prod (B : Set ℝ) k' 1 _ (fun j=>hentry (u i j)))
    have hA : a∈renScalarGenerated (B : Set ℝ) (((1+k')+m')+1) :=
      Or.inr ⟨_,hsum f,_,hsum g,Or.inr (Or.inl rfl)⟩
    exact renScalarGenerated_mono_stage _ (by omega) hA
  have haerr : |t/(L:ℝ)-a|≤R^(-1/8:ℝ) := Hfg.trans hErr
  have hLa : (L:ℝ)*a∈renScalarGenerated (B : Set ℝ) (k+m+L) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLnat.ne'
    have H := renScalarGenerated_stage_sum (B : Set ℝ) l (k+m) (fun _=>a) (fun _=>ha)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    exact renScalarGenerated_mono_stage _ (by omega) H
  refine ⟨(L:ℝ)*a,hLa,?_⟩
  have heq : t-(L:ℝ)*a=(L:ℝ)*(t/(L:ℝ)-a) := by field_simp [hLpos.ne'] <;> ring
  rw [heq,abs_mul,abs_of_pos hLpos]
  calc
    _ ≤ (L:ℝ)*R^(-1/8:ℝ) := mul_le_mul_of_nonneg_left haerr hLpos.le
    _ ≤ R^(1/16:ℝ)*R^(-1/8:ℝ) := mul_le_mul_of_nonneg_right hRL (by positivity)
    _ = _ := by rw [←Real.rpow_add hR0]; congr 1; norm_num

end
end Falconer
