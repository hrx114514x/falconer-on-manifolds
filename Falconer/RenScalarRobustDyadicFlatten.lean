import Falconer.RenScalarRobustProjectionContradiction
import Falconer.RenScalarRobustBudget
import Falconer.RenScalarLiDyadicAsymptotic

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000
universe u v

/-- Robust projection route: uniform actual separated-law flattening.
All numerical losses are polynomial and absorbed by one small
exponent chosen independently of support bounds or atom counts.
The only deep hypothesis is the independent rank-one theorem. -/
theorem renRobustCollision_separated_dyadic_flatten {κ β : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hHe : ∀ α∈Icc (κ/2) (2-β),renHePlanarRobust.{v} α κ) :
    ∃ ζ : ℝ,0 < ζ ∧ ∀ {B Bx F₀ : ℝ},1 ≤ B  →  0 ≤ Bx  →  0 < F₀  →
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (ω : Type v) [Fintype ι] [Fintype ω],
      ∀ (w x : ι → ℝ) (u y : ω → ℝ),
      (∀i,0 ≤ w i)  →  (∑i,w i=1)  →  (∀j,0 ≤ u j)  →  (∑j,u j ≤ 1)  →
      (∀j,|y j| ≤ B)  →  (∀i,|x i| ≤ Bx)  →
      (let h:=renDyadicWeightFloor n
       (∀i j,i≠j → h ≤ |x i-x j|)  →
       (∀r≥h,∀c,renFiniteBallMass w x r c ≤ F₀*h^(-ζ)*r^κ)  →
       (∀r≥h,∀c,renFiniteBallMass u y r c ≤ F₀*h^(-ζ)*r^κ)  →
       h^(1-β) ≤ renCollisionMass w x h 0  →
       (∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0)  <
         h^ζ*renCollisionMass w x h 0) := by
  obtain ⟨ε,hε,δ₀,hδ₀,Hproj⟩ := renHePlanarRobust_uniform
    (αmin:=κ/2) (αmax:=2-β) (by positivity) (by linarith) (by linarith) hHe
  let a := min (ε/100) (min (β/100) (κ/100))
  let ζ := min (a/16) (a*κ/64)
  let q := 3*ζ/κ
  have ha : 0 < a := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have haε : a ≤ ε/100 := min_le_left _ _
  have haβ : a ≤ β/100 := (min_le_right _ _).trans (min_le_left _ _)
  have haκ : a ≤ κ/100 := (min_le_right _ _).trans (min_le_right _ _)
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  have hζa : ζ ≤ a/16 := min_le_left _ _
  have hζκ : ζ ≤ a*κ/64 := min_le_right _ _
  have hq : 0 < q := by positivity
  have hqa : q ≤ 3*a/64 := by
    dsimp [q]
    apply (div_le_iff₀ hκ).mpr
    nlinarith only [hζκ]
  have hqκ : q*κ=3*ζ := by dsimp [q]; field_simp
  have hq1 : q ≤ 1 := by linarith
  refine ⟨ζ,hζ,?_⟩
  intro B Bx F₀ hB hBx hF₀
  let S:=1+2*Bx
  let Cc:=2*Bx+2
  let Cp:=20*7*22^2*F₀^2*(4*S)^(κ/2)
  let Cu : ℝ :=500*7*22^2
  have hS : 0 < S := by positivity
  have hS1 : 1 ≤ S := by unfold S; linarith
  have hRS : 2*Bx ≤ S := by unfold S; linarith
  have hCc : 0 < Cc := by positivity
  have hCp : 0 < Cp := by positivity
  filter_upwards [
    renLiDyadic_power_eventually (δ₀⁻¹) 1 0 (by norm_num),
    renLiDyadic_power_eventually 2 (-ζ) (-a) (by linarith),
    renLiDyadic_index_eventually ha,
    renLiDyadic_power_eventually (10*F₀) (2*ζ) ζ (by linarith),
    renLiDyadic_power_eventually Cp (2*κ-2*ζ-11*a) (κ/2) (by linarith),
    renLiDyadic_power_eventually Cu (-2+2*β-11*a) (-(2-β)) (by linarith),
    renLiDyadic_power_eventually (308*F₀*(4*S)^κ) (-(ζ+6*a)) (-ε) (by linarith),
    renLiDyadic_power_eventually (110*F₀*(renPlanarSchubertCost B+4*S)^κ) (-(ζ+5*a)) (-ε) (by linarith),
    renLiDyadic_power_eventually 59136 (-6*a) (-ε) (by linarith),
    renLiDyadic_power_eventually (22*Cc^2) 4 (1-β+5*a) (by linarith)
    ] with n hd hηR hJ hnear hLower hUpper hPoint hDirection hGraph htail
  intro ι ω _ _ w x u y hw ht hu hut hy hx
  let h:=renDyadicWeightFloor n
  change (∀i j,i≠j → h ≤ |x i-x j|) →
    (∀r≥h,∀c,renFiniteBallMass w x r c ≤ F₀*h^(-ζ)*r^κ) →
    (∀r≥h,∀c,renFiniteBallMass u y r c ≤ F₀*h^(-ζ)*r^κ) →
    h^(1-β) ≤ renCollisionMass w x h 0  →  _
  intro hsep hFx hFa hE
  by_contra! Hbad
  let E:=renCollisionMass w x h 0
  let η:=h^ζ
  let b:=h^q
  let R:=h^(-a)
  let F:=F₀*h^(-ζ)
  let ηl:=η/2
  let J:=3*n
  let lam:=renLiCollisionLambda ηl J
  let D:=renLiCollisionD b
  let Dg : ℝ := ((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)
  let δ:=h/(4*S)
  have hh := renDyadicWeightFloor_pos n
  have hh1 := renLiDyadic_floor_le_one n
  have hδ : 0 < δ := by positivity
  have hδh : δ ≤ h := (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hS1)])
  have hδ1 : δ < 1 := by
    unfold δ
    apply (div_lt_one (by positivity)).2
    linarith
  have hδ₀' : h ≤ δ₀ := by
    have H' : δ₀⁻¹*h < 1 := by simpa using hd
    have H'' := mul_lt_mul_of_pos_left H' hδ₀
    rw [←mul_assoc,mul_inv_cancel₀ hδ₀.ne',one_mul,mul_one] at H''
    exact H''.le
  have hEpos : 0 < E := (Real.rpow_pos_of_pos hh _).trans_le hE
  have hη : 0 < η := Real.rpow_pos_of_pos hh _
  have hη1 : η ≤ 1 := Real.rpow_le_one hh.le hh1 hζ.le
  have hηl : 0 < ηl := by positivity
  have hηl1 : ηl ≤ 1 := by unfold ηl; linarith
  have hb : 0 < b := Real.rpow_pos_of_pos hh _
  have hb1 : b ≤ 1 := Real.rpow_le_one hh.le hh1 hq.le
  have hbh : h ≤ b := by dsimp [b]; simpa using Real.rpow_le_rpow_of_exponent_ge hh hh1 hq1
  have hR : 1 ≤ R := by
    unfold R
    rw [Real.rpow_neg hh.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hh _)).2 (Real.rpow_le_one hh.le hh1 ha.le)
  have hFR : 0 < F := by positivity
  have hηlR : ηl⁻¹ ≤ R := by
    unfold ηl η
    rw [inv_div,div_eq_mul_inv,←Real.rpow_neg hh.le]
    exact hηR.le
  have hbR : b⁻¹ ≤ R := by
    unfold b R
    rw [←Real.rpow_neg hh.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  have hJR : (J+1:ℝ) ≤ R := by exact_mod_cast hJ
  obtain ⟨hlamR,hDR,hDgR⟩ := renRobustBudget_inverse J hηl hb hR hηlR hbR hJR
  have hlam : 0 < lam := renLiCollisionLambda_pos hηl J
  have hD : 0 < D := renLiCollisionD_pos hb
  have hDg : 0 < Dg := by
    unfold Dg
    have H := Int.ceil_nonneg (show 0 ≤ 2*(2/b+2) by positivity)
    exact_mod_cast (show 0 < (2*⌈2*(2/b+2)⌉+3).toNat by omega)
  have hnear' : renFiniteBallMass u y b 0 ≤ η/10 := by
    apply (hFa b hbh 0).trans
    have H' : F₀*h^(-ζ)*b^κ=F₀*h^(2*ζ) := by
      unfold b
      rw [←Real.rpow_mul hh.le,hqκ,mul_assoc,←Real.rpow_add hh]
      congr 2
      ring
    rw [H',le_div_iff₀ (by norm_num)]
    unfold η
    linarith only [hnear.le]
  obtain ⟨hTn,hbig⟩ := renAffineMultiplier_remove_nearzero w x u y hw ht hu hh hη hEpos hnear' Hbad
  let T := Finset.univ.filter (fun j=>¬ |y j| ≤ b)
  let u' := fun j : ↥T=>u j
  let y' := fun j : ↥T=>y j
  have hu' : ∀j,0 ≤ u' j := fun j=>hu j
  have hut' : ∑j,u' j ≤ 1 := by
    rw [←Finset.sum_subtype T (fun _=>Iff.rfl)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun j _ _=>hu j)).trans hut
  have hy' (j : ↥T) : b ≤ |y' j| ∧ |y' j| ≤ B := ⟨(lt_of_not_ge (mem_filter.mp j.property).2).le,hy j⟩
  have Hbad' : ηl*E ≤ ∑j,u' j*renCollisionMass (renPairWeight w) (renPairAffine x (y' j)) h 0 := by
    rw [←renAffineMultiplier_restrict w x u y hu T h]
    exact hbig
  have hFa' : ∀r≥h,∀c,renFiniteBallMass u' y' r c ≤ F*r^κ := fun r hr c=>
    (renFiniteBallMass_restrict_le u y hu T r c).trans (hFa r hr c)
  have hRP (m : ℕ) : R^m=h^(-a*(m:ℝ)) := by unfold R; rw [Real.rpow_mul_natCast hh.le]
  have hδpow (p : ℝ) (hp : 0 ≤ p) : h^(-p) ≤ δ^(-p) :=
    Real.rpow_le_rpow_of_nonpos hδ hδh (by linarith)
  have hLower' : δ^(-(κ/2)) ≤ (lam/(2*D*F*h^κ))*(lam/(10*F*h^κ)) := by
    let L := (lam/(2*D*F*h^κ))*(lam/(10*F*h^κ))
    have hL : 0 < L := by positivity
    have Hinv : L⁻¹ ≤ 20*7*22^2*F₀^2*h^(2*κ-2*ζ-11*a) := by
      have he : L⁻¹=20*D*F^2*(h^κ)^2*lam⁻¹^2 := by
        unfold L
        field_simp [hlam.ne'] <;> ring
      rw [he]
      calc
        _  ≤  20*(7*R)*F^2*(h^κ)^2*(22*R^5)^2 := by gcongr
        _ = _ := by
          have hF2 : F^2 = F₀^2*h^(-ζ*2) := by
            unfold F
            rw [mul_pow, ← Real.rpow_mul_natCast hh.le]
            push_cast
            rfl
          have hk2 : (h^κ)^2 = h^(κ*2) := by
            rw [← Real.rpow_mul_natCast hh.le]
            norm_num <;> rfl
          have H : R*(R^5)^2=R^11 := by ring
          have H' : h^(-ζ*2)*h^(κ*2)*h^(-a*11)=h^(2*κ-2*ζ-11*a) := by
            rw [←Real.rpow_add hh,←Real.rpow_add hh]; congr 1; ring
          rw [hF2,hk2]
          calc
            _ = (20*7*22^2*F₀^2)*((h^(-ζ*2)*h^(κ*2))*(R*(R^5)^2)) := by ring
            _ = _ := by rw [H,hRP]; norm_num only [Nat.cast_ofNat]; rw [H']
    have Hsmall : L⁻¹ ≤ δ^(κ/2) := by
      apply Hinv.trans
      unfold δ
      rw [Real.div_rpow hh.le (by positivity),le_div_iff₀ (by positivity)]
      unfold Cp at hLower
      linarith only [hLower.le]
    have H' := inv_anti₀ (inv_pos.mpr hL) Hsmall
    rw [inv_inv,←Real.rpow_neg hδ.le] at H'
    exact H'
  have hUpper' : (50/(lam*E))*(10*D/(lam*E)) ≤ δ^(-(2-β)) := by
    have hEi : E⁻¹ ≤ h^(-1+β) := by
      apply (inv_anti₀ (Real.rpow_pos_of_pos hh _) hE).trans_eq
      rw [←Real.rpow_neg hh.le]; congr 1; ring
    have he : (50/(lam*E))*(10*D/(lam*E))=500*D*lam⁻¹^2*E⁻¹^2 := by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]; ring
    rw [he]
    calc
      _  ≤  500*(7*R)*(22*R^5)^2*(h^(-1+β))^2 := by gcongr
      _ = Cu*h^(-2+2*β-11*a) := by
        have H : R*(R^5)^2=R^11 := by ring
        have he2 : (h^(-1+β))^2=h^((-1+β)*2) := by rw [←Real.rpow_mul_natCast hh.le]; norm_num <;> rfl
        rw [he2]
        calc
          _ = Cu*(R*(R^5)^2)*h^((-1+β)*2) := by unfold Cu; ring
          _ = _ := by rw [H,hRP,mul_assoc,←Real.rpow_add hh]; norm_num only [Nat.cast_ofNat]; congr 2 <;> ring
      _  ≤  h^(-(2-β)) := hUpper.le
      _  ≤  _ := hδpow _ (by linarith)
  have hPoint' : (2*D/lam)*F*(4*S)^κ ≤ δ^(-ε) := by
    rw [div_eq_mul_inv]
    calc
      _  ≤  (2*(7*R))*(22*R^5)*F*(4*S)^κ := by gcongr
      _ = (308*F₀*(4*S)^κ)*h^(-(ζ+6*a)) := by
        unfold F
        have H : R*R^5=R^6 := by ring
        calc
          _ = (308*F₀*(4*S)^κ)*(R*R^5)*h^(-ζ) := by ring
          _ = _ := by rw [H,hRP,mul_assoc,←Real.rpow_add hh]; norm_num only [Nat.cast_ofNat]; congr 2 <;> ring
      _  ≤  h^(-ε) := hPoint.le
      _  ≤  _ := hδpow _ hε.le
  have hCostNonneg : 0 ≤ (renPlanarSchubertCost B+4*S)^κ := Real.rpow_nonneg (by unfold renPlanarSchubertCost; positivity) _
  have hDirection' : (5/lam)*F*(renPlanarSchubertCost B+4*S)^κ ≤ δ^(-ε) := by
    rw [div_eq_mul_inv]
    calc
      _  ≤  (5*(22*R^5))*F*(renPlanarSchubertCost B+4*S)^κ := by gcongr
      _ = (110*F₀*(renPlanarSchubertCost B+4*S)^κ)*h^(-(ζ+5*a)) := by
        unfold F
        rw [hRP]
        calc
          _ = (110*F₀*(renPlanarSchubertCost B+4*S)^κ)*(h^(-a*5)*h^(-ζ)) := by ring
          _ = _ := by rw [←Real.rpow_add hh]; congr 2 <;> ring
      _  ≤  h^(-ε) := hDirection.le
      _  ≤  _ := hδpow _ hε.le
  have hGraph' : 128*Dg/lam < δ^(-ε) := by
    rw [div_eq_mul_inv]
    calc
      _  ≤ 128*(21*R)*(22*R^5) := by gcongr
      _ = 59136*h^(-6*a) := by
        calc
          _ = 59136*R^6 := by ring
          _ = _ := by rw [hRP]; norm_num only [Nat.cast_ofNat]; congr 2 <;> ring
      _  <  h^(-ε) := hGraph
      _  ≤  _ := hδpow _ hε.le
  have hcard : (Fintype.card ι:ℝ) ≤ Cc/h := by
    have H := renCoefficientBins_card (Finset.univ : Finset ι) x hBx hh (fun i _=>hx i)
    rw [Finset.card_image_of_injective _ (renFloor_injective_of_separated x hh hsep),Finset.card_univ] at H
    apply H.trans
    rw [show Cc=2*Bx+2 by rfl,add_div]
    exact add_le_add_left ((le_div_iff₀ hh).mpr (by linarith)) _
  have hTail' : ((Fintype.card ι:ℝ)*renDyadicWeightFloor J)^2 < lam*E := by
    have hf : renDyadicWeightFloor J=h^3 := renLiDyadic_floor_pow n 3
    rw [hf]
    have H' : (Fintype.card ι:ℝ)*h^3 ≤ Cc*h^2 := by
      calc
        _  ≤  (Cc/h)*h^3 := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by field_simp <;> ring
    have H'' := pow_le_pow_left₀ (by positivity : 0 ≤ (Fintype.card ι:ℝ)*h^3) H' 2
    have HE : (lam*E)⁻¹ ≤ 22*h^(-1+β-5*a) := by
      have hEi : E⁻¹ ≤ h^(-1+β) := by
        apply (inv_anti₀ (Real.rpow_pos_of_pos hh _) hE).trans_eq
        rw [←Real.rpow_neg hh.le]; congr 1; ring
      rw [mul_inv_rev]
      calc
        _  ≤  h^(-1+β)*(22*R^5) := by gcongr
        _ = _ := by
          rw [hRP]
          norm_num only [Nat.cast_ofNat]
          calc
            _ = 22*(h^(-1+β)*h^(-a*5)) := by ring
            _ = _ := by rw [←Real.rpow_add hh]; congr 2 <;> ring
    have H''' : Cc^2*h^4 < lam*E := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (lam*E)⁻¹ by positivity)
      rw [mul_inv_cancel₀ (mul_pos hlam hEpos).ne']
      calc
        _  ≤  Cc^2*h^4*(22*h^(-1+β-5*a)) := mul_le_mul_of_nonneg_left HE (by positivity)
        _  <  1 := by
          have Ht := mul_lt_mul_of_pos_right htail (Real.rpow_pos_of_pos hh (-1+β-5*a))
          have Hright : h^(1-β+5*a)*h^(-1+β-5*a)=1 := by
            rw [←Real.rpow_add hh]
            rw [show 1-β+5*a+(-1+β-5*a)=0 by ring,Real.rpow_zero]
          change 22*Cc^2*h^(4:ℝ)*h^(-1+β-5*a) < h^(1-β+5*a)*h^(-1+β-5*a) at Ht
          rw [Hright] at Ht
          have Hpow : h^(4:ℝ)=h^(4:ℕ) := by norm_num [←Real.rpow_natCast]
          rw [Hpow] at Ht
          convert Ht using 1 <;> ring
    exact H''.trans_lt (by convert H''' using 1  <;> ring)
  exact renRobustCollision_contradiction w x u' y' hw ht hu' hut' J hh hηl hηl1 hb hb1 hB hS hRS hκ hFR hε
    hy' hx hsep hFx hFa' hEpos hTail' Hbad' hLower' hUpper' hPoint' hDirection' hGraph'
    (Hproj δ hδ (hδh.trans hδ₀') hδ1)

end
end Falconer
