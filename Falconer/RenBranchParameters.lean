import Falconer.RenUniformSubpower

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators

/-- All finite structured graph parameters can be selected in the
correct order. In particular the branching block depth is chosen
after the number of structured contacts, but before the final
resolution; its uniformization loss is a prescribed small power.
The final scale then pays all bounded short intervals. -/
theorem renBranchParameters_exists
    (d : ℕ) (q t q₀ eHigh : ℝ) (hd : 0 < d) (hq : 0 ≤ q) (hqt : q₀<t)
    (heHigh : 0 < eHigh) :
    let g₀ := t-q₀
    let hFrac := g₀^2/(32*(d:ℝ)^2)
    ∃ eLow>0,∃ ηCost>0,∃ e>0,∃ η>0,∃ r mRef : ℕ,
      ∃ τ>0,∃ eOrig>0,∃ T : ℕ,
      q+(eHigh/2)*hFrac-(q+1)*eLow>q ∧
      2*ηCost ≤ eHigh ∧ ηCost ≤ eLow ∧
      1 ≤ r ∧ 1 ≤ mRef ∧ 0 < T ∧ Even T ∧
      (1+(d:ℝ))*e ≤ g₀/4 ∧ (d:ℝ) ≤ η*r ∧ (d:ℝ)^2/((mRef:ℝ)*η^2) ≤ e ∧
      32*(d:ℝ)*η/g₀ ≤ ηCost/4 ∧
      τ ≤ g₀/(8*(d:ℝ)*(r^mRef:ℕ)) ∧ ((2*r^mRef+2:ℕ):ℝ)*τ ≤ eLow ∧
      2*eOrig ≤ e ∧ 2*eOrig ≤ ηCost*τ/4 ∧
      ((2*r^mRef+2:ℕ):ℝ)+3 ≤ ηCost*τ*(T:ℝ)/4 ∧
      (1:ℝ)/T ≤ eOrig/4 ∧ ((d*T+1:ℕ):ℝ) ≤ (2:ℝ)^(eOrig/4*(T:ℝ)) := by
  dsimp only
  let g₀ := t-q₀
  let hFrac := g₀^2/(32*(d:ℝ)^2)
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hg : 0<g₀ := sub_pos.mpr hqt
  have hF : 0<hFrac := by unfold hFrac; positivity
  let eLow := eHigh*hFrac/(8*(q+1))
  have heLow : 0 < eLow := by unfold eLow; positivity
  let ηCost := min (eHigh/2) eLow
  have hηCost : 0<ηCost := lt_min (by positivity) heLow
  have hηHigh : 2*ηCost ≤ eHigh := by have h := min_le_left (eHigh/2) eLow; unfold ηCost; linarith
  have hηLow : ηCost ≤ eLow := min_le_right _ _
  let e := g₀/(4*(1+(d:ℝ)))
  have he : 0 < e := by unfold e; positivity
  have heSmall : (1+(d:ℝ))*e=g₀/4 := by unfold e; field_simp; ring
  let η := ηCost*g₀/(128*(d:ℝ))
  have hη : 0<η := by unfold η; positivity
  have hγ : 32*(d:ℝ)*η/g₀=ηCost/4 := by unfold η; field_simp [hd'.ne',hg.ne']; ring
  obtain ⟨r,hr⟩ := exists_nat_gt ((d:ℝ)/η+1)
  have hr1 : 1 ≤ r := by have h : (1:ℝ)<r := (lt_add_of_pos_left _ (by positivity : 0<(d:ℝ)/η)).trans hr; exact_mod_cast h.le
  have hres : (d:ℝ) ≤ η*r := by
    have h : (d:ℝ)/η ≤ r := (le_add_of_nonneg_right zero_le_one).trans hr.le
    exact ((div_le_iff₀ hη).mp h).trans_eq (by ring)
  obtain ⟨mRef,hmRef⟩ := exists_nat_gt ((d:ℝ)^2/(e*η^2)+1)
  have hmRef1 : 1 ≤ mRef := by have h : (1:ℝ)<mRef := (lt_add_of_pos_left _ (by positivity : 0<(d:ℝ)^2/(e*η^2))).trans hmRef; exact_mod_cast h.le
  have hmRef' : 0<(mRef:ℝ) := by exact_mod_cast (by omega : 0<mRef)
  have hbad : (d:ℝ)^2/((mRef:ℝ)*η^2) ≤ e := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h : (d:ℝ)^2/(e*η^2) ≤ mRef := (le_add_of_nonneg_right zero_le_one).trans hmRef.le
    exact ((div_le_iff₀ (by positivity)).mp h).trans_eq (by ring)
  let R := r^mRef
  have hR : 0<R := by unfold R; positivity
  let τ := min (g₀/(8*(d:ℝ)*(R:ℝ))) (eLow/((2*R+2:ℕ):ℝ))
  have hτ : 0<τ := lt_min (by positivity) (by positivity)
  have hτ₁ : τ ≤ g₀/(8*(d:ℝ)*(r^mRef:ℕ)) := min_le_left _ _
  have hτ₂ : ((2*r^mRef+2:ℕ):ℝ)*τ ≤ eLow := by
    have hh : τ ≤ eLow/((2*R+2:ℕ):ℝ) := min_le_right _ _
    change ((2*R+2:ℕ):ℝ)*τ ≤ eLow
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hh
  let eOrig := min (e/2) (ηCost*τ/8)
  have hOrig : 0 < eOrig := lt_min (by positivity) (by positivity)
  have hOrig₁ : 2*eOrig ≤ e := by have hh := min_le_left (e/2) (ηCost*τ/8); unfold eOrig; linarith
  have hOrig₂ : 2*eOrig ≤ ηCost*τ/4 := by have hh := min_le_right (e/2) (ηCost*τ/8); unfold eOrig; linarith
  obtain ⟨eSub,heSub,Nsub,hNsub⟩ := ren_subpower_depth_add (ι:=Unit) d 1 (by norm_num) (eOrig/4) (by positivity)
  obtain ⟨T₀,hT₀⟩ := exists_nat_gt (max (max ((((2*R+2:ℕ):ℝ)+3)/(ηCost*τ/4)) (4/eOrig)) ((Nsub:ℝ)+1))
  let T := 2*(T₀+1)
  have hT : 0 < T := by unfold T; positivity
  have hT₀' : (T₀:ℝ) ≤ T := by unfold T; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) T₀]
  have hblock : ((2*r^mRef+2:ℕ):ℝ)+3 ≤ ηCost*τ*(T:ℝ)/4 := by
    have hh : (((2*R+2:ℕ):ℝ)+3)/(ηCost*τ/4) ≤ T :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hT₀.le.trans hT₀')
    have hh' := (div_le_iff₀ (by positivity : 0<ηCost*τ/4)).mp hh
    change ((2*R+2:ℕ):ℝ)+3 ≤ ηCost*τ*(T:ℝ)/4
    linarith only [hh']
  have hbit : (1:ℝ)/T ≤ eOrig/4 := by
    have hh : 4/eOrig ≤ (T:ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans (hT₀.le.trans hT₀')
    have hh' := (div_le_iff₀ hOrig).mp hh
    apply (div_le_iff₀ (by exact_mod_cast hT)).mpr
    nlinarith only [hh']
  have hTsub : Nsub ≤ T := by
    have hh : (Nsub:ℝ) ≤ T := (le_add_of_nonneg_right zero_le_one).trans ((le_max_right _ _).trans (hT₀.le.trans hT₀'))
    exact_mod_cast hh
  have hlog := (hNsub T hTsub (fun _=>1) (fun _=>⟨le_rfl,by
    change (1:ℝ)≤renDepthRadius T^(-eSub)
    rw [Real.rpow_neg (renDepthRadius_pos T).le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos (renDepthRadius_pos T) _)).mpr (renDepthRadius_rpow_le_one T eSub heSub.le)⟩)).2
  have hpow : renDepthRadius T^(-(eOrig/4))=(2:ℝ)^(eOrig/4*(T:ℝ)) := by
    rw [renDepthRadius_rpow_exp,Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ))]
    congr 1
    ring
  rw [hpow] at hlog
  have hgain : q+(eHigh/2)*hFrac-(q+1)*eLow>q := by
    have heq : (q+1)*eLow=eHigh*hFrac/8 := by unfold eLow; field_simp [show q+1≠0 by positivity]; ring
    rw [heq]
    nlinarith only [mul_pos heHigh hF]
  exact ⟨eLow,heLow,ηCost,hηCost,e,he,η,hη,r,mRef,τ,hτ,eOrig,hOrig,T,hgain,hηHigh,hηLow,
    hr1,hmRef1,hT,⟨T₀+1,by unfold T; omega⟩,heSmall.le,hres,hbad,hγ.le,hτ₁,hτ₂,hOrig₁,hOrig₂,hblock,hbit,hlog⟩

end
end Falconer
