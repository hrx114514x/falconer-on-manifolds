import Falconer.RenGraphBranchActualStep

set_option maxHeartbeats 1500000

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators

structure RenBranchGraphState (d : ℕ) where
  lo : ℕ
  hi : ℕ
  parent : Fin d→ℤ
  P : Finset (Fin d→ℤ)
  S : Finset (RenGraphNetTube d)
  F : (Fin d→ℤ)→Finset (RenGraphNetTube d)
  D : ℕ
  B : ℝ
  C : ℝ
  Kp : ℝ
  Kt : ℝ

namespace RenBranchGraphState
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

def ratio (X : RenBranchGraphState d) : ℝ := (X.S.card:ℝ)/X.D

def pointLoss (X : RenBranchGraphState d) (J : ℝ) (m : ℕ) : ℝ :=
  X.Kp*(32*J^7*(2:ℝ)^m)

def logBound (X : RenBranchGraphState d) (J : ℝ) : Prop :=
    1 ≤ J ∧ ((Nat.log 2 X.P.card+1:ℕ):ℝ) ≤ J ∧
      ((Nat.log 2 X.S.card+1:ℕ):ℝ) ≤ J ∧
      ((Nat.log 2 (X.P.card*X.S.card)+1:ℕ):ℝ) ≤ J

def Valid (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ)
    (X : RenBranchGraphState d) : Prop :=
  let δ := renDepthRadius (T*(X.hi-X.lo))
  X.lo ≤ X.hi ∧ X.hi ≤ m ∧
  0 ≤ X.B ∧ 0 ≤ X.C ∧ 1 ≤ X.Kp ∧ 1 ≤ X.Kt ∧
  renGraphNiceGeometry basis δ X.B X.C 0 X.P X.S X.F X.D ∧
  X.P ⊆ renBranchNormalizedDescendants G T X.lo X.hi X.parent ∧
  ((renBranchNormalizedDescendants G T X.lo X.hi X.parent).card:ℝ) ≤ X.Kp*X.P.card ∧
  renGraphPlateProfile basis δ X.C X.P X.F X.D 1 X.Kt q ∧
  renGraphPlateProfile basis δ X.C X.P X.F X.D rank X.Kt κ

theorem ratio_nonneg (X : RenBranchGraphState d) : 0 ≤ X.ratio := by unfold ratio; positivity

theorem ratio_ge_one (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (X : RenBranchGraphState d)
    (h : X.Valid basis G T m rank q κ) : 1 ≤ X.ratio := by
  obtain ⟨_,_,_,_,_,_,hG,_,_,_,_⟩ := h
  obtain ⟨p,hp⟩ := hG.1
  have hD : 0<(X.D:ℝ) := by exact_mod_cast hG.2.1
  unfold ratio
  apply (le_div_iff₀ hD).mpr
  rw [one_mul,←(hG.2.2.2.2 p hp).2.1]
  exact_mod_cast Finset.card_le_card (hG.2.2.2.2 p hp).1

theorem logBound_sub (X Y : RenBranchGraphState d) (J : ℝ)
    (hJ : X.logBound J) (hP : Y.P.card ≤ X.P.card) (hS : Y.S.card ≤ X.S.card) : Y.logBound J := by
  obtain ⟨hJ,hP',hS',hPS'⟩ := hJ
  have ha : ((Nat.log 2 Y.P.card+1:ℕ):ℝ) ≤ ((Nat.log 2 X.P.card+1:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hP) 1
  have hb : ((Nat.log 2 Y.S.card+1:ℕ):ℝ) ≤ ((Nat.log 2 X.S.card+1:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hS) 1
  have hc : ((Nat.log 2 (Y.P.card*Y.S.card)+1:ℕ):ℝ) ≤ ((Nat.log 2 (X.P.card*X.S.card)+1:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul hP hS)) 1
  exact ⟨hJ,ha.trans hP',hb.trans hS',hc.trans hPS'⟩

/-- Split an actual valid branch graph into two actual valid states,
paying the exact original graph ratio at a bounded logarithmic loss. -/
theorem split_actual
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ z∈G.image (renBranchAddr T (n+1)),
      2^(br n) ≤ (renBranchDescendants G T n (n+1) z).card ∧
      (renBranchDescendants G T n (n+1) z).card ≤ 2^(br n+1))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m rank q κ)
    (J : ℝ) (hJ : X.logBound J)
    (cut : ℕ) (hlo : X.lo ≤ cut) (hhi : cut ≤ X.hi) :
    ∃ Y Z : RenBranchGraphState d,
      Y.Valid basis G T m rank q κ ∧ Z.Valid basis G T m rank q κ ∧
      Y.lo=cut ∧ Y.hi=X.hi ∧ Z.lo=X.lo ∧ Z.hi=cut ∧
      Y.parent=X.parent ∧ Z.parent∈renBranchDescendants G T cut X.hi X.parent ∧
      Y.logBound J ∧ Z.logBound J ∧
      Y.Kp ≤ X.pointLoss J m ∧ Z.Kp ≤ X.pointLoss J m ∧
      Y.B ≤ X.B+d ∧ Y.C=X.C+X.B+5 ∧ Z.B=d ∧ Z.C=X.C+2 ∧
      Y.Kt ≤ 8*J^2*X.Kt*max ((1+2*(d:ℝ)*(X.C+1)+4*d+4*((d:ℝ)*(3*X.B+X.C))*d)^q)
        ((1+2*(d:ℝ)*(X.C+1)+4*d+4*((d:ℝ)*(3*X.B+X.C))*d)^κ) ∧
      Z.Kt ≤ 64*J^4*X.Kt*max ((1+(d:ℝ)*(5+X.C)+(2*(d:ℝ)*(X.B+1)+(d:ℝ)*(3*X.B+X.C)+1)*(1+2*d)+d+2*d*(X.C+1))^q)
        ((1+(d:ℝ)*(5+X.C)+(2*(d:ℝ)*(X.B+1)+(d:ℝ)*(3*X.B+X.C)+1)*(1+2*d)+d+2*d*(X.C+1))^κ) ∧
      Y.ratio*Z.ratio ≤ (512*J^4)*X.ratio := by
  obtain ⟨hXB,hXm,hB,hC,hKp,hKt,hGeom,hsub,hSize,hPlateq,hPlateκ⟩ := hX
  let N := T*(X.hi-X.lo)
  let n := T*(X.hi-cut)
  let Δ := renDepthRadius n
  let Jp := ((Nat.log 2 X.P.card+1:ℕ):ℝ)
  let J₀ := ((Nat.log 2 X.S.card+1:ℕ):ℝ)
  let J₁ := ((Nat.log 2 (X.P.card*X.S.card)+1:ℕ):ℝ)
  let A₀ : ℝ := 1+2*(d:ℝ)*(X.C+1)+4*d+4*((d:ℝ)*(3*X.B+X.C))*d
  let A₁ : ℝ := 1+(d:ℝ)*(5+X.C)+(2*(d:ℝ)*(X.B+1)+(d:ℝ)*(3*X.B+X.C)+1)*(1+2*d)+d+2*d*(X.C+1)
  let Kc := X.Kp*Jp*(2:ℝ)^(cut-X.lo)*J₀^2
  let Kz := 2*X.Kp*Jp*(2:ℝ)^(cut-X.lo)*(16*J₀^5*J₁)
  obtain ⟨Pc,Sc,Fc,Dc,z,Pz,Sz,Fz,Dz,hGc,hGz,hPcsub,hPcsize,hz,hPzsub,hPzsize,hSc,hSz,hPc,hPz,hProduct,hPlate⟩ :=
    renGraphBranch_actual_step basis G T m X.lo cut X.hi hlo hhi hXm br hbr X.parent X.B X.C X.Kp hB hC hKp
      X.P X.S X.F X.D hGeom hsub hSize
  let Cq := 8*J₀*J₁*X.Kt*max (A₀^q) (A₀^κ)
  let Zq := 64*J₀^3*J₁*X.Kt*max (A₁^q) (A₁^κ)
  let Y : RenBranchGraphState d := ⟨cut,X.hi,X.parent,Pc,Sc,Fc,Dc,X.B+d*Δ,X.C+X.B+5,Kc,Cq⟩
  let Z : RenBranchGraphState d := ⟨X.lo,cut,z,Pz,Sz,Fz,Dz,d,X.C+2,Kz,Zq⟩
  obtain ⟨hJ1,hJp',hJ₀',hJ₁'⟩ := hJ
  have hJp : 1 ≤ Jp := by unfold Jp; exact_mod_cast (show 1 ≤ Nat.log 2 X.P.card+1 by omega)
  have hJ₀ : 1 ≤ J₀ := by unfold J₀; exact_mod_cast (show 1 ≤ Nat.log 2 X.S.card+1 by omega)
  have hJ₁ : 1 ≤ J₁ := by unfold J₁; exact_mod_cast (show 1 ≤ Nat.log 2 (X.P.card*X.S.card)+1 by omega)
  have hA₀ : 1 ≤ A₀ := by unfold A₀; nlinarith [show 0 ≤ 2*(d:ℝ)*(X.C+1)+4*d+4*((d:ℝ)*(3*X.B+X.C))*d by positivity]
  have hA₁ : 1 ≤ A₁ := by unfold A₁; nlinarith [show 0 ≤ (d:ℝ)*(5+X.C)+(2*(d:ℝ)*(X.B+1)+(d:ℝ)*(3*X.B+X.C)+1)*(1+2*d)+d+2*d*(X.C+1) by positivity]
  have hpow1 : 1 ≤ (2:ℝ)^(cut-X.lo) := one_le_pow₀ (by norm_num)
  have hKc : 1 ≤ Kc := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKp hJp) hpow1) (one_le_pow₀ hJ₀)
  have hKz : 1 ≤ Kz := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hKp) hJp) hpow1) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ₀)) hJ₁)
  have hCq : 1 ≤ Cq := by
    unfold Cq
    have h1 : 1 ≤ max (A₀^q) (A₀^κ) := (Real.one_le_rpow hA₀ hq).trans (le_max_left _ _)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hJ₀) hJ₁) hKt) h1
  have hZq : 1 ≤ Zq := by
    unfold Zq
    have h1 : 1 ≤ max (A₁^q) (A₁^κ) := (Real.one_le_rpow hA₁ hq).trans (le_max_left _ _)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ₀)) hJ₁) hKt) h1
  have hPQ := hPlate 1 q X.Kt hq hKt hPlateq
  have hPκ := hPlate rank κ X.Kt hκ hKt hPlateκ
  have hYvalid : Y.Valid basis G T m rank q κ := by
    refine ⟨hhi,hXm,by change 0 ≤ X.B+d*Δ; exact add_nonneg hB (mul_nonneg (Nat.cast_nonneg d) (renDepthRadius_pos n).le),by change 0 ≤ X.C+X.B+5; positivity,hKc,hCq,hGc,hPcsub,hPcsize,?_,?_⟩
    · intro p hp u W hW r hr hr1
      apply (hPQ.1 p hp u W hW r hr hr1).trans
      change _ ≤ Cq*Dc*r^q
      unfold Cq
      gcongr
      · exact Real.rpow_nonneg ((renDepthRadius_pos n).le.trans hr) _
      · exact le_max_left _ _
    · intro p hp u W hW r hr hr1
      apply (hPκ.1 p hp u W hW r hr hr1).trans
      change _ ≤ Cq*Dc*r^κ
      unfold Cq
      gcongr
      · exact Real.rpow_nonneg ((renDepthRadius_pos n).le.trans hr) _
      · exact le_max_right _ _
  have hZvalid : Z.Valid basis G T m rank q κ := by
    refine ⟨hlo,hhi.trans hXm,by positivity,by positivity,hKz,hZq,hGz,hPzsub,hPzsize,?_,?_⟩
    · intro p hp u W hW r hr hr1
      apply (hPQ.2 p hp u W hW r hr hr1).trans
      change _ ≤ Zq*Dz*r^q
      unfold Zq
      gcongr
      · exact Real.rpow_nonneg ((renDepthRadius_pos _).le.trans hr) _
      · exact le_max_left _ _
    · intro p hp u W hW r hr hr1
      apply (hPκ.2 p hp u W hW r hr hr1).trans
      change _ ≤ Zq*Dz*r^κ
      unfold Zq
      gcongr
      · exact Real.rpow_nonneg ((renDepthRadius_pos _).le.trans hr) _
      · exact le_max_right _ _
  have hYlog : Y.logBound J := logBound_sub X Y J ⟨hJ1,hJp',hJ₀',hJ₁'⟩ hPc hSc
  have hZlog : Z.logBound J := logBound_sub X Z J ⟨hJ1,hJp',hJ₀',hJ₁'⟩ hPz hSz
  have hΔ1 : Δ ≤ 1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hKc' : Y.Kp ≤ X.pointLoss J m := by
    change Kc ≤ _
    unfold Kc pointLoss
    have hpow : (2:ℝ)^(cut-X.lo) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    have hh : J₀ ≤ J := hJ₀'
    have hh' : Jp ≤ J := hJp'
    calc
      _  ≤  X.Kp*J*2^m*J^2 := by gcongr
      _ = X.Kp*J^3*2^m := by ring
      _  ≤  X.Kp*(32*J^7*2^m) := by
        have hp := pow_le_pow_right₀ hJ1 (show 3 ≤ 7 by norm_num)
        have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ X.Kp*2^m by positivity)
        have hh' := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 32 by norm_num) (show 0 ≤ X.Kp*J^7*2^m by positivity)
        nlinarith only [hh,hh']
  have hKz' : Z.Kp ≤ X.pointLoss J m := by
    change Kz ≤ _
    unfold Kz pointLoss
    have hpow : (2:ℝ)^(cut-X.lo) ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _  ≤  2*X.Kp*J*2^m*(16*J^5*J) := by gcongr
      _ = _ := by ring
  have hD : 0<(X.D:ℝ) := by exact_mod_cast hGeom.2.1
  have hDc : 0<(Dc:ℝ) := by exact_mod_cast hGc.2.1
  have hDz : 0<(Dz:ℝ) := by exact_mod_cast hGz.2.1
  have hratio : Y.ratio*Z.ratio ≤ 512*J^4*X.ratio := by
    change (Sc.card:ℝ)/Dc*((Sz.card:ℝ)/Dz) ≤ 512*J^4*((X.S.card:ℝ)/X.D)
    apply (le_of_mul_le_mul_right _ (mul_pos (mul_pos hDc hDz) hD))
    calc
      _ = (Sc.card:ℝ)*Sz.card*X.D := by field_simp [hDc.ne',hDz.ne']; ring
      _  ≤  512*J₀^3*J₁*X.S.card*Dc*Dz := hProduct
      _  ≤  512*J^3*J*X.S.card*Dc*Dz := by gcongr
      _ = _ := by field_simp [hD.ne']; ring
  have hYKt : Y.Kt ≤ 8*J^2*X.Kt*max (A₀^q) (A₀^κ) := by
    change Cq ≤ _
    unfold Cq
    rw [pow_two]
    have hh : 8*J₀*J₁ ≤ 8*(J*J) := by
      calc
        8*J₀*J₁ ≤ 8*J*J := mul_le_mul (mul_le_mul_of_nonneg_left hJ₀' (by norm_num)) hJ₁' (by linarith) (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ X.Kt)) ((Real.rpow_nonneg (by linarith : 0 ≤ A₀) _).trans (le_max_left _ _))
  have hZKt : Z.Kt ≤ 64*J^4*X.Kt*max (A₁^q) (A₁^κ) := by
    change Zq ≤ _
    unfold Zq
    rw [show J^4=J^3*J by ring]
    have hh : 64*J₀^3*J₁ ≤ 64*(J^3*J) := by
      calc
        64*J₀^3*J₁ ≤ 64*J^3*J := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hJ₀' 3) (by norm_num)) hJ₁' (by linarith) (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ X.Kt)) ((Real.rpow_nonneg (by linarith : 0 ≤ A₁) _).trans (le_max_left _ _))
  exact ⟨Y,Z,hYvalid,hZvalid,rfl,rfl,rfl,rfl,rfl,hz,hYlog,hZlog,hKc',hKz',
    by change X.B+d*Δ ≤ X.B+d; nlinarith [mul_le_mul_of_nonneg_left hΔ1 (Nat.cast_nonneg d)],rfl,rfl,rfl,hYKt,hZKt,hratio⟩

end RenBranchGraphState
end
end Falconer
