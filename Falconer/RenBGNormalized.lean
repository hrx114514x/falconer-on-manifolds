import Falconer.RenBGDensity
import Falconer.RenLiFromHe

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators Pointwise Topology
open Classical

/-- From a separated finite set with large global cardinal, the actual
maximizing-density subfamily has macroscopic span. No local
nonconcentration premise is imposed. -/
theorem renBG_density_span_lower (P B : Finset ℝ) {s κ : ℝ}
    (hs : 0<s) (hs1 : s<1) (hκ : 0<κ) (hκ1 : κ≤1/2)
    (hP : ∀ x∈P,|x|≤1)
    (hsep : ∀ x∈P,∀ y∈P,x≠y→s≤|x-y|)
    (hcount : s^(-κ)≤(P.card:ℝ))
    (hsmall : 7*(2:ℝ)^(κ/4)≤s^(-(κ/8)))
    (hBP : B⊆P) (hBn : B.Nonempty)
    (hmax : ∀ C⊆P, renBGDensity s (κ/4) C≤renBGDensity s (κ/4) B) :
    s^(1-κ/2)≤renBGSpan B := by
  let α := κ/4
  have hα : 0<α := by dsimp [α]; positivity
  have hα1 : α<1 := by dsimp [α]; linarith
  let D := max (renBGSpan B) s
  have hD : 0<D := hs.trans_le (le_max_right _ _)
  have hDs : s≤D := le_max_right _ _
  have hpack := renBG_span_packing B hs hBn
    (fun x hx y hy hne=>hsep _ (hBP hx) _ (hBP hy) hne)
  have hpack' : (B.card:ℝ)≤7*D/s := by
    have hDdiv : 1≤D/s := (le_div_iff₀ hs).mpr (by simpa using hDs)
    have H : renBGSpan B/s≤D/s := div_le_div_of_nonneg_right (le_max_left _ _) hs.le
    rw [mul_div_assoc] at hpack ⊢
    linarith only [hpack,H,hDdiv]
  have hspanP : renBGSpan P≤2 := by
    convert renBGSpan_interval_le P (l:= -1) (u:=1) (by norm_num)
      (fun x hx=>abs_le.mp (hP x hx)) using 1 <;> norm_num
  have hPmax : max (renBGSpan P) s≤2 := max_le hspanP (by linarith)
  have hpow : (max (renBGSpan P) s)^α≤(2:ℝ)^α :=
    Real.rpow_le_rpow (hs.le.trans (le_max_right _ _)) hPmax hα.le
  have hHP := hmax P (subset_refl _)
  change (P.card:ℝ)/(max (renBGSpan P) s)^α≤(B.card:ℝ)/D^α at hHP
  have H : s^(-κ)/(2:ℝ)^α≤7*D^(1-α)/s := by
    calc
      _ ≤ (P.card:ℝ)/(2:ℝ)^α := div_le_div_of_nonneg_right hcount (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (hs.trans_le (le_max_right _ _)) _) hpow
      _ ≤ _ := hHP
      _ ≤ (7*D/s)/D^α := div_le_div_of_nonneg_right hpack' (by positivity)
      _ = _ := by rw [Real.rpow_sub hD,Real.rpow_one]; ring
  have H' : s^(1-κ) ≤ 7*(2:ℝ)^α*D^(1-α) := by
    have ha2 := Real.rpow_pos_of_pos (by norm_num : 0<(2:ℝ)) α
    have H1 := (div_le_iff₀ ha2).mp H
    have H2 := mul_le_mul_of_nonneg_right H1 hs.le
    rw [show s^(-κ)*s=s^(1-κ) by rw [show 1-κ=(-κ)+1 by ring,Real.rpow_add hs,Real.rpow_one]] at H2
    convert H2 using 1
    field_simp
    ring
  have H'' : s^(1-κ+κ/8)≤D^(1-α) := by
    have H2 := H'.trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hD.le _))
    have H3 := mul_le_mul_of_nonneg_right H2 (Real.rpow_nonneg hs.le (κ/8))
    rw [←Real.rpow_add hs] at H3
    have he : s^(-(κ/8))*D^(1-α)*s^(κ/8)=D^(1-α) := by
      rw [mul_comm (s^(-(κ/8))) _,mul_assoc,←Real.rpow_add hs,
        show -(κ/8)+κ/8=0 by ring,Real.rpow_zero,mul_one]
    rw [he] at H3
    exact H3
  have hexp : 1-κ+κ/8≤(1-κ/2)*(1-α) := by
    dsimp [α]
    nlinarith [sq_nonneg κ]
  have htest : (s^(1-κ/2))^(1-α)≤D^(1-α) := by
    rw [←Real.rpow_mul hs.le]
    exact (Real.rpow_le_rpow_of_exponent_ge hs hs1.le hexp).trans H''
  have hDlow : s^(1-κ/2)≤D := by
    apply le_of_not_gt
    intro hn
    exact (not_lt_of_ge htest) (Real.rpow_lt_rpow hD.le hn (by linarith))
  have hstrict : s<s^(1-κ/2) := by
    calc
      s = s^(1:ℝ) := (Real.rpow_one s).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_gt hs hs1 (by linarith)
  have hDgt : s<D := hstrict.trans_le hDlow
  have hspan : D=renBGSpan B := max_eq_left (le_of_not_gt fun H=>by have he : D=s := max_eq_right H.le; linarith)
  exact hDlow.trans_eq hspan

/-- Actual unit-normalized uniform mass on the maximizing finite
subfamily, with Frostman exponent κ/4. Endpoint and diameter are
original sample differences. -/
theorem renBG_density_normalized (P : Finset ℝ) {s κ : ℝ}
    (hs : 0<s) (hs1 : s<1) (hκ : 0<κ) (hκ1 : κ≤1/2)
    (hP : ∀ x∈P,|x|≤1)
    (hsep : ∀ x∈P,∀ y∈P,x≠y→s≤|x-y|)
    (hcount : s^(-κ)≤(P.card:ℝ))
    (hsmall : 7*(2:ℝ)^(κ/4)≤s^(-(κ/8))) :
    ∃ B:Finset ℝ, ∃ u D:ℝ, B⊆P ∧ u∈B ∧ u+D∈B ∧
    s^(1-κ/2)≤D ∧ D≤2 ∧
    (let B' := B.image (fun x=> (x-u)/D)
     let w' := fun _ : ℝ => 1/(B.card:ℝ)
     (∀ y∈B',0≤y ∧ y≤1) ∧ (∀ y∈B',0≤w' y) ∧
     (∑ y∈B',w' y)=1 ∧
     ∀ c ρ, s/D≤ρ → ρ≤1 → renSliceScalarMass B' w' c ρ≤(2*ρ)^(κ/4)) := by
  have hPpos : 0<(P.card:ℝ) := (Real.rpow_pos_of_pos hs _).trans_le hcount
  have hPn : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPpos)
  obtain ⟨B,hBP,hBn,hmax⟩ := renBG_density_max P hs (α:=κ/4) hPn
  let u := B.min' hBn
  let D := renBGSpan B
  have hDlow := renBG_density_span_lower P B hs hs1 hκ hκ1 hP hsep hcount hsmall hBP hBn hmax
  have hD : 0<D := (Real.rpow_pos_of_pos hs _).trans_le hDlow
  have hsD : s≤D := by
    apply le_trans _ hDlow
    calc
      s = s^(1:ℝ) := (Real.rpow_one s).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by linarith)
  have hD2 : D≤2 := by
    convert renBGSpan_interval_le B (l:= -1) (u:=1) (by norm_num)
      (fun x hx=>abs_le.mp (hP x (hBP hx))) using 1 <;> norm_num
  have hDeq : D=B.max' hBn-u := by simp [D,renBGSpan,hBn,u]
  have hu : u∈B := B.min'_mem hBn
  have huv : u+D∈B := by rw [hDeq,add_sub_cancel]; exact B.max'_mem hBn
  let w : ℝ→ℝ := fun _=>1
  let m : ℝ := B.card
  have hm : 0 < m := by unfold m; exact_mod_cast Finset.card_pos.mpr hBn
  obtain ⟨hw',ht',hmass⟩ := renSliceScalar_pushforward B w hD hm (by intro x hx; norm_num)
    (by simp [w,m])
  refine ⟨B,u,D,hBP,hu,huv,hDlow,hD2,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨div_nonneg (sub_nonneg.mpr (B.min'_le _ hx)) hD.le,?_⟩
    apply (div_le_one hD).mpr
    rw [hDeq]
    exact sub_le_sub_right (B.le_max' _ hx) _
  · exact hw'
  · exact ht'
  · intro c ρ hρ hρ1
    have hρs : s≤D*ρ := by rw [mul_comm]; exact (div_le_iff₀ hD).mp hρ
    have hloc := renBG_density_local_count P B hs (show 0≤κ/4 by positivity) hBP hmax hsD
      (u+D*c) (D*ρ) hρs
    rw [hmass]
    have hmass_eq : renSliceScalarMass B (fun x=>w x/m) (u+D*c) (D*ρ) =
        ((renLiLocal B (u+D*c) (D*ρ)).card:ℝ)/m := by
      unfold renLiLocal renSliceScalarMass
      simp [w,nsmul_eq_mul,div_eq_mul_inv]
    rw [hmass_eq]
    apply (div_le_iff₀ hm).mpr
    convert hloc using 1
    rw [show 2*(D*ρ)/D=2*ρ by field_simp <;> ring]
    ring

end
end Falconer
