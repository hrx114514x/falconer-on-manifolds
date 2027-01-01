import Falconer.RenBranchGraphState

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}

namespace RenBranchGraphState

/-- Descending cut labels of one actual original branch interval. -/
def cutsValid (lo hi : ℕ) : List ℕ→Prop
  | [] => hi=lo
  | c::cs => lo ≤ c ∧ c ≤ hi ∧ cutsValid lo c cs

def cutIntervals (hi : ℕ) : List ℕ→List (ℕ×ℕ)
  | [] => []
  | c::cs => (c,hi)::cutIntervals c cs

/-- Uniform envelope for rank plate costs of the bounded geometry
along the actual chain. The constants may be absorbed after the
number of structured cuts is fixed. -/
def plateEnvelope (d : ℕ) (Bmax Cmax J q κ H : ℝ) : Prop :=
  ∀ B C : ℝ,0 ≤ B → B ≤ Bmax → 0 ≤ C → C ≤ Cmax →
    let A₀ : ℝ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
    let A₁ : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
    8*J^2*max (A₀^q) (A₀^κ) ≤ H ∧ 64*J^4*max (A₁^q) (A₁^κ) ≤ H

set_option maxHeartbeats 2500000 in
/-- Exact finite original graph chain. Every local graph is a true
subset of its corresponding original normalized branch subtree, and
all local ratio gains multiply into a single global degree ratio.
All width, point retention, local rank plate and logarithmic costs are
tracked uniformly over every original stage. -/
theorem chain_actual
    (basis : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ z∈G.image (renBranchAddr T (n+1)),
      2^(br n) ≤ (renBranchDescendants G T n (n+1) z).card ∧
      (renBranchDescendants G T n (n+1) z).card ≤ 2^(br n+1))
    (J Bmax Cmax H : ℝ) (hBmax : (d:ℝ) ≤ Bmax) (hH : 1 ≤ H)
    (hEnvelope : plateEnvelope d Bmax Cmax J q κ H) :
    ∀ (cuts : List ℕ) (X : RenBranchGraphState d),
      X.Valid basis G T m rank q κ → X.logBound J →
      cutsValid X.lo X.hi cuts → X.B ≤ Bmax → X.C+2*(cuts.length:ℝ) ≤ Cmax →
      ∃ xs : List (RenBranchGraphState d),
        xs.map (fun Y=>(Y.lo,Y.hi))=cutIntervals X.hi cuts ∧
        (∀ Y∈xs,Y.Valid basis G T m rank q κ ∧ Y.logBound J ∧
          Y.Kp ≤ X.Kp*(32*J^7*(2:ℝ)^m)^cuts.length ∧ Y.Kt ≤ X.Kt*H^cuts.length ∧
          Y.B ≤ Bmax+d ∧ Y.C ≤ Cmax+Bmax+5) ∧
        ((xs.map ratio).prod:ℝ) ≤ (512*J^4)^cuts.length*X.ratio := by
  intro cuts
  induction cuts with
  | nil =>
      intro X hX hJ hCuts hXB hXC
      exact ⟨[],rfl,by simp,by simpa using ratio_ge_one basis G T m rank q κ X hX⟩
  | cons c cs ih =>
      intro X hX hJ hCuts hXB hXC
      obtain ⟨hlo,hhi,hcs⟩ := hCuts
      obtain ⟨Y,Z,hY,hZ,hYlo,hYhi,hZlo,hZhi,hYpar,hZpar,hYJ,hZJ,hYKp,hZKp,hYB,hYC,hZB,hZC,hYKt,hZKt,hRatio⟩ :=
        split_actual basis G T m rank q κ hq hκ br hbr X hX J hJ c hlo hhi
      have hJ1 : 1 ≤ J := hJ.1
      obtain ⟨_,_,hXB0,hXC0,hXKp,hXKt,_,_,_,_,_⟩ := hX
      have hXC' : X.C ≤ Cmax := by linarith [show 0 ≤ (cs.length:ℝ) by positivity]
      obtain ⟨hCY,hCZ⟩ := hEnvelope X.B X.C hXB0 hXB hXC0 hXC'
      have hYKt' : Y.Kt ≤ X.Kt*H := by
        apply hYKt.trans _
        have hh := mul_le_mul_of_nonneg_right hCY (by linarith : 0 ≤ X.Kt)
        convert hh using 1 <;> ring
      have hZKt' : Z.Kt ≤ X.Kt*H := by
        apply hZKt.trans _
        have hh := mul_le_mul_of_nonneg_right hCZ (by linarith : 0 ≤ X.Kt)
        convert hh using 1 <;> ring
      have hZB' : Z.B ≤ Bmax := by rwa [hZB]
      have hZC' : Z.C+2*(cs.length:ℝ) ≤ Cmax := by
        rw [hZC]
        simp only [List.length_cons,Nat.cast_succ] at hXC
        linarith
      have hCuts' : cutsValid Z.lo Z.hi cs := by rwa [hZlo,hZhi]
      obtain ⟨ys,hyMap,hyValid,hyRatio⟩ := ih Z hZ hZJ hCuts' hZB' hZC'
      let A := 32*J^7*(2:ℝ)^m
      let R := 512*J^4
      have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ1)) (one_le_pow₀ (by norm_num))
      have hR : 0 ≤ R := by unfold R; positivity
      have hAp : 0 ≤ A^(cs.length) := by positivity
      have hHp : 0 ≤ H^(cs.length) := by positivity
      have hYB' : Y.B ≤ Bmax+d := hYB.trans (add_le_add_right hXB _)
      have hYC' : Y.C ≤ Cmax+Bmax+5 := by rw [hYC]; linarith
      refine ⟨Y::ys,?_,?_,?_⟩
      · simp only [List.map_cons,cutIntervals,hYlo,hYhi,hyMap,hZhi]
      · intro W hW
        rcases List.mem_cons.mp hW with hWY|hW
        · subst W
          refine ⟨hY,hYJ,?_,?_,hYB',hYC'⟩
          · change Y.Kp ≤ X.Kp*A^(cs.length+1)
            exact hYKp.trans (mul_le_mul_of_nonneg_left (by rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hA) (by linarith : 0 ≤ A)) (by linarith))
          · exact hYKt'.trans (mul_le_mul_of_nonneg_left (by rw [List.length_cons,pow_succ]; simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hH) (by linarith : 0 ≤ H)) (by linarith))
        · obtain ⟨hWv,hWj,hWp,hWt,hWB,hWC⟩ := hyValid W hW
          refine ⟨hWv,hWj,?_,?_,hWB,hWC⟩
          · change W.Kp ≤ X.Kp*A^(cs.length+1)
            exact hWp.trans ((mul_le_mul_of_nonneg_right hZKp hAp).trans_eq (by unfold pointLoss; change X.Kp*A*A^cs.length=_; rw [pow_succ]; ring))
          · exact hWt.trans ((mul_le_mul_of_nonneg_right hZKt' hHp).trans_eq (by rw [List.length_cons,pow_succ]; ring))
      · simp only [List.map_cons,List.prod_cons,List.length_cons]
        change Y.ratio*List.prod (ys.map ratio) ≤ R^(cs.length+1)*X.ratio
        calc
          _  ≤  Y.ratio*(R^cs.length*Z.ratio) := mul_le_mul_of_nonneg_left hyRatio Y.ratio_nonneg
          _ = R^cs.length*(Y.ratio*Z.ratio) := by ring
          _  ≤  R^cs.length*(R*X.ratio) := mul_le_mul_of_nonneg_left hRatio (pow_nonneg hR _)
          _ = _ := by rw [pow_succ]; ring

end RenBranchGraphState
end
end Falconer
