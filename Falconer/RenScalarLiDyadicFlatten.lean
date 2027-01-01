import Falconer.RenScalarLiOriginal
import Falconer.RenScalarLiPolynomialBudget
import Falconer.RenScalarLiDyadicAsymptotic
namespace Falconer
noncomputable section
open Finset Set Filter
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 3000000


/-- Dyadic averaged collision flattening at a uniform sharp exponent,
for the actual weighted original finitely supported probabilities.
Only the independently stated real Li sum-product theorem is a deep input. -/
theorem renLiCollision_dyadic_flatten {κ β : ℝ}
    (hκ : 0<κ) (hβ : 0<β) (hβ1 : β<1)
    (hLi : renRealLiSumProduct κ (β/2)) :
    ∃ ζ : ℝ,0<ζ ∧ ∀ {B Bx F₀ : ℝ}, 1≤B → 0≤Bx → 0<F₀ →
      ∀ᶠ n : ℕ in atTop, ∀ (ι ω : Type*) [Fintype ι] [Fintype ω],
      ∀ (w x : ι→ℝ) (u y : ω→ℝ),
      (∀i,0≤w i) → (∑i,w i=1) → (∀j,0≤u j) → (∑j,u j≤1) →
      (∀j,|y j|≤B) → (∀i,|x i|≤Bx) →
      (let h:=renDyadicWeightFloor n
       (∀r≥h,∀c,renFiniteBallMass w x r c≤F₀*h^(-ζ)*r^κ) →
       (∀r≥h,∀c,renFiniteBallMass u y r c≤F₀*h^(-ζ)*r^κ) →
       h^(1-β)≤renCollisionMass w x h 0 →
       (∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) <
         h^ζ*renCollisionMass w x h 0) := by
  obtain ⟨r₀,hr₀,hr₀1,ε,hε,δ₀,hδ₀,Hli⟩ := hLi
  let a := min (ε/10000) (β/20)
  let ζ := min (a/16) (a*κ/64)
  let q := 3*ζ/κ
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have haε : a≤ε/10000 := min_le_left _ _
  have haβ : a≤β/20 := min_le_right _ _
  have hζ : 0<ζ := lt_min (by positivity) (by positivity)
  have hζa : ζ≤a/16 := min_le_left _ _
  have hζκ : ζ≤a*κ/64 := min_le_right _ _
  have hq : 0<q := by positivity
  have hqa : q≤3*a/64 := by
    dsimp [q]
    apply (div_le_iff₀ hκ).mpr
    nlinarith only [hζκ]
  have hqκ : q*κ=3*ζ := by dsimp [q]; field_simp
  have hq1 : q≤1 := by linarith
  refine ⟨ζ,hζ,?_⟩
  intro B Bx F₀ hB hBx hF₀
  let Dc : ℝ := ((2*⌈2+B⌉+3).toNat:ℝ)
  let Cη := 14*Dc*(4*B/r₀+2)
  let Cc := 2*Bx+2
  have hDc : 1≤Dc := by
    dsimp [Dc]
    have H' := Int.ceil_nonneg (show 0≤2+B by linarith)
    exact_mod_cast (show 1≤(2*⌈2+B⌉+3).toNat by omega)
  have hCη : 0<Cη := by positivity
  have hCc : 0<Cc := by positivity
  have hρcost : 0<renLiRhoCost := by unfold renLiRhoCost; positivity
  filter_upwards [
    renLiDyadic_power_eventually (δ₀⁻¹) 1 0 (by norm_num),
    renLiDyadic_power_eventually (Bx+1) 0 (-ε) (by linarith),
    renLiDyadic_power_eventually (B+2) (-q) (-a) (by linarith),
    renLiDyadic_power_eventually Cη (-(ζ+q)) (-a) (by linarith),
    renLiDyadic_index_eventually ha,
    renLiDyadic_power_eventually (70*Dc*F₀) (2*ζ) ζ (by linarith),
    renLiDyadic_power_eventually (308*renLiRhoCost*F₀*2^κ) (ε-ζ) (18*a) (by linarith),
    renLiDyadic_power_eventually (220*renLiRhoCost^4*F₀*2^κ*B^κ) (ε-ζ) (53*a) (by linarith),
    renLiDyadic_power_eventually (2*renLiKCost) (-4152*a) (-ε) (by linarith),
    renLiDyadic_power_eventually (242*Cc^2) 4 (1-β+5*a) (by linarith),
    renLiDyadic_power_eventually 12100 (-1+β-5*a) (-(1-β/2)-ε) (by linarith)
    ] with n hd hsupp hH hloc hJ hnear hFx hFa hKs htail hsize
  intro ι ω _ _ w x u y hw ht hu hut hy hx
  let h:=renDyadicWeightFloor n
  change (∀r≥h,∀c,renFiniteBallMass w x r c≤F₀*h^(-ζ)*r^κ) →
       (∀r≥h,∀c,renFiniteBallMass u y r c≤F₀*h^(-ζ)*r^κ) →
       h^(1-β)≤renCollisionMass w x h 0 → _
  intro hFrostX hFrostA hE
  let η:=h^ζ
  let b:=h^q
  let R:=h^(-a)
  let F:=F₀*h^(-ζ)
  let H:ℕ:=⌈B+b⁻¹⌉₊
  let J:=3*n
  let ηl:=renLiLocalizedEta η B b r₀
  let K:=renLiKCost*R^4152
  have hh : 0<h := renDyadicWeightFloor_pos n
  have hh1 : h≤1 := renLiDyadic_floor_le_one n
  have hη : 0<η := Real.rpow_pos_of_pos hh _
  have hη1 : η≤1 := Real.rpow_le_one hh.le hh1 hζ.le
  have hb : 0<b := Real.rpow_pos_of_pos hh _
  have hb1 : b≤1 := Real.rpow_le_one hh.le hh1 hq.le
  have hbh : h≤b := by
    dsimp [b]
    simpa using Real.rpow_le_rpow_of_exponent_ge hh hh1 hq1
  have hF : 0<F := by positivity
  have hR : 1≤R := by
    dsimp [R]
    rw [Real.rpow_neg hh.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hh _)).2 (Real.rpow_le_one hh.le hh1 ha.le)
  have hηl : 0<ηl := by unfold ηl renLiLocalizedEta renLiCompressedEta; positivity
  have hbi : b⁻¹=h^(-q) := (Real.rpow_neg hh.le _).symm
  have hηi : η⁻¹=h^(-ζ) := (Real.rpow_neg hh.le _).symm
  have hbR : b⁻¹≤R := by
    rw [hbi]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
  have hHR : (H:ℝ)≤R := by
    have Hc := Nat.ceil_lt_add_one (show 0≤B+b⁻¹ by positivity)
    have hbi1 : 1≤b⁻¹ := (one_le_inv₀ hb).2 hb1
    calc
      _ ≤ B+b⁻¹+1 := Hc.le
      _ ≤ (B+2)*b⁻¹ := by nlinarith [mul_nonneg (show 0≤B by linarith) (sub_nonneg.mpr hbi1)]
      _ ≤ R := by rw [hbi]; exact hH.le
  have hyH (j : ω) : |y j|≤B ∧ |y j|≤H ∧ (b≤|y j|→|(y j)⁻¹|≤H) := by
    have HH := Nat.le_ceil (B+b⁻¹)
    refine ⟨hy j,(hy j).trans (by linarith [inv_pos.mpr hb]),?_⟩
    intro hyb
    rw [abs_inv]
    exact (inv_anti₀ hb hyb).trans (by linarith)
  have hηlR : ηl⁻¹≤R := by
    have hbi1 : 1≤b⁻¹ := (one_le_inv₀ hb).2 hb1
    have H' : ηl⁻¹≤Cη*η⁻¹*b⁻¹ := by
      unfold ηl renLiLocalizedEta renLiCompressedEta Cη Dc
      rw [inv_div,div_eq_mul_inv,inv_div]
      have H'' : 4*B/(b*r₀)+2≤(4*B/r₀+2)*b⁻¹ := by
        rw [div_eq_mul_inv,mul_inv_rev]
        rw [div_eq_mul_inv]
        nlinarith only [hbi1]
      calc
        _ ≤ 2*((4*B/r₀+2)*b⁻¹)*(7*Dc/η) := by
          dsimp [Dc]
          gcongr
        _ = _ := by ring
    calc
      _ ≤ Cη*η⁻¹*b⁻¹ := H'
      _ = Cη*h^(-(ζ+q)) := by rw [hηi,hbi,mul_assoc,←Real.rpow_add hh]; congr 2; ring
      _ ≤ R := hloc.le
  have hJR : (J+1:ℝ)≤R := by exact_mod_cast hJ
  have hBud := renLiPolynomialBudget H J hηl hb hb1 hR hηlR hbR hJR hHR
  obtain ⟨hBxBud,hBaBud,hK,hDbl,hRat⟩ := hBud
  have hδ : h≤δ₀ := by
    have H' : δ₀⁻¹*h<1 := by simpa using hd
    have H'' := mul_lt_mul_of_pos_left H' hδ₀
    rw [←mul_assoc,mul_inv_cancel₀ hδ₀.ne',one_mul,mul_one] at H''
    exact H''.le
  have hBx' : Bx+h≤h^(-ε) := (add_le_add_left hh1 Bx).trans (by simpa using hsupp.le)
  have hnear' : renFiniteBallMass u y b 0≤renLiCompressedEta η B/10 := by
    apply (hFrostA b hbh 0).trans
    have H' : F*b^κ=F₀*h^(2*ζ) := by
      unfold F b
      rw [←Real.rpow_mul hh.le,hqκ,mul_assoc,←Real.rpow_add hh]
      congr 2
      ring
    rw [show F₀*h^(-ζ)*b^κ=F*b^κ by rfl,H']
    unfold renLiCompressedEta η
    change F₀*h^(2*ζ)≤h^ζ/(7*Dc)/10
    rw [div_div,le_div_iff₀ (by positivity)]
    linarith only [hnear.le]
  have hRP (m : ℕ) : R^m=h^(-a*(m:ℝ)) := by
    unfold R
    rw [Real.rpow_mul_natCast hh.le]
  have hFrostXbudget : h^ε*(F*2^κ) ≤1/(308*renLiRhoCost*R^18) := by
    rw [le_div_iff₀ (by positivity),hRP]
    unfold F
    calc
      _ = (308*renLiRhoCost*F₀*2^κ)*h^(ε-ζ)*h^(-a*18) := by
        rw [sub_eq_add_neg,Real.rpow_add hh]
        ring
      _ ≤ h^(18*a)*h^(-a*18) := mul_le_mul_of_nonneg_right hFx.le (by positivity)
      _ = 1 := by rw [←Real.rpow_add hh]; convert Real.rpow_zero h using 2; ring
  have hFrostAbudget : h^ε*(F*2^κ)*B^κ≤1/(220*renLiRhoCost^4*R^53) := by
    rw [le_div_iff₀ (by positivity),hRP]
    unfold F
    calc
      _ = (220*renLiRhoCost^4*F₀*2^κ*B^κ)*h^(ε-ζ)*h^(-a*53) := by
        rw [sub_eq_add_neg,Real.rpow_add hh]
        ring
      _ ≤ h^(53*a)*h^(-a*53) := mul_le_mul_of_nonneg_right hFa.le (by positivity)
      _ = 1 := by rw [←Real.rpow_add hh]; convert Real.rpow_zero h using 2; ring
  have hKsmall : 2*K<h^(-ε) := by
    unfold K
    rw [hRP]
    have he : -a*(4152:ℝ) = -4152*a := by ring
    push_cast
    rw [he,←mul_assoc]
    exact hKs
  let P:=renScalarCells x h
  let W:=fun k : ↥P=>renScalarCellWeight w x h k
  let z:=fun k : ↥P=>h*((k:ℤ):ℝ)
  let E:=renCollisionMass W z h 0
  have hEreal : 0<renCollisionMass w x h 0 := (Real.rpow_pos_of_pos hh _).trans_le hE
  have hE' : h^(1-β)/11≤E := by
    have H' := (renScalarCellCompression_self_compare w x hw hh).1
    change renCollisionMass w x h 0≤11*E at H'
    linarith
  have hEpos : 0<E := (by positivity : 0<h^(1-β)/11).trans_le hE'
  let lam := renLiCollisionLambda ηl J
  have hlam : 0<lam := renLiCollisionLambda_pos hηl J
  have hlamR : lam⁻¹≤22*R^5 := by
    unfold lam renLiCollisionLambda
    rw [inv_div,div_eq_mul_inv]
    have HJ := pow_le_pow_left₀ (show 0≤(J+1:ℝ) by positivity) hJR 4
    exact (mul_le_mul (mul_le_mul_of_nonneg_left HJ (by norm_num)) hηlR
      (inv_nonneg.mpr hηl.le) (by positivity)).trans_eq (by ring)
  have hEbound : (lam*E)⁻¹≤242*h^(-1+β-5*a) := by
    rw [mul_inv_rev]
    have H' : E⁻¹≤11*h^(-1+β) := by
      apply (inv_anti₀ (by positivity : 0<h^(1-β)/11) hE').trans_eq
      rw [inv_div,div_eq_mul_inv,←Real.rpow_neg hh.le]
      congr 2
      ring
    calc
      _ ≤ (11*h^(-1+β))*(22*R^5) := by gcongr
      _ = _ := by rw [hRP,←mul_assoc, mul_comm (11*h^(-1+β)) 22]; ring_nf; rw [←Real.rpow_add hh]; congr 2; ring
  have hsize' : 50/(lam*E)≤h^(-(1-β/2)-ε) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ 50*(242*h^(-1+β-5*a)) := mul_le_mul_of_nonneg_left hEbound (by norm_num)
      _ ≤ _ := by convert hsize.le using 1 <;> ring
  have hP : (P.card:ℝ)≤Cc/h := by
    have H' := renCoefficientBins_card (Finset.univ : Finset ι) x hBx hh (fun i _=>hx i)
    change (P.card:ℝ)≤2*Bx/h+2 at H'
    apply H'.trans
    rw [show Cc=2*Bx+2 by rfl,add_div]
    exact add_le_add_left ((le_div_iff₀ hh).mpr (by linarith)) _
  have htail' : ((P.card:ℝ)*renDyadicWeightFloor J)^2<lam*E := by
    have hf : renDyadicWeightFloor J=h^3 := renLiDyadic_floor_pow n 3
    rw [hf]
    have H' : (P.card:ℝ)*h^3≤Cc*h^2 := by
      calc
        _ ≤ (Cc/h)*h^3 := mul_le_mul_of_nonneg_right hP (by positivity)
        _ = _ := by field_simp; ring
    have H'' := pow_le_pow_left₀ (by positivity : 0≤(P.card:ℝ)*h^3) H' 2
    have H''' : Cc^2*h^4<lam*E := by
      apply (lt_of_mul_lt_mul_right _ (show 0≤(lam*E)⁻¹ by positivity))
      rw [mul_inv_cancel₀ (mul_pos hlam hEpos).ne']
      calc
        _ ≤ Cc^2*h^4*(242*h^(-1+β-5*a)) := mul_le_mul_of_nonneg_left hEbound (by positivity)
        _ < 1 := by
          have Ht := mul_lt_mul_of_pos_right htail (Real.rpow_pos_of_pos hh (-1+β-5*a))
          rw [←Real.rpow_add hh] at Ht
          have he : 1-β+5*a+(-1+β-5*a)=0 := by ring
          rw [he,Real.rpow_zero] at Ht
          have Hpow : h^(4:ℝ)=h^(4:ℕ) := by norm_num [←Real.rpow_natCast]
          change 242*Cc^2*h^(4:ℝ)*h^(-1+β-5*a)<1 at Ht
          rw [Hpow] at Ht
          convert Ht using 1 <;> ring
    exact H''.trans_lt (by convert H''' using 1 <;> ring)
  have hGrowth := (renLiCollision_growth_budget_scale H hηl hb hEpos J).2 ⟨hDbl,hRat⟩
  exact renLiCollision_original_flatten w x u y hw ht hu hut J hh hη hη1 hb hb1 hB hr₀ hr₀1
    hκ hF hK H hyH hx hBx' hFrostX hFrostA hEreal hnear' htail'
    (hFrostXbudget.trans hBxBud) (hFrostAbudget.trans hBaBud) hsize'
    hGrowth.1 hGrowth.2 (Hli h hh hδ) hKsmall

end
end Falconer
