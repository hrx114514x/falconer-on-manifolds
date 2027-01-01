import Falconer.RenBranchGraphChain

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
namespace RenBranchGraphState

def cutFrom (c : ℕ→ℕ) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n=>c (i+1))

theorem cutFrom_valid (c : ℕ→ℕ) (n l : ℕ)
    (hmono : ∀ i < n,c (i+1) ≤ c i) (hend : c n=l) :
    cutsValid l (c 0) (cutFrom c n) := by
  induction n generalizing c with
  | zero => simpa [cutFrom,cutsValid] using hend
  | succ n ih =>
    have hTail : cutsValid l (c 1) (cutFrom (fun j=>c (j+1)) n) :=
      ih (fun j=>c (j+1)) (fun i hi=>hmono (i+1) (by omega)) (by simpa [Nat.succ_eq_add_one] using hend)
    have Hstart (cs : List ℕ) (hi : ℕ) (hv : cutsValid l hi cs) : l ≤ hi := by
      cases cs with
      | nil => exact hv.symm.le
      | cons _ _ => exact hv.1.trans hv.2.1
    have hle : l ≤ c 1 := Hstart _ _ hTail
    unfold cutFrom
    rw [List.ofFn_succ]
    change l ≤ c 1 ∧ c 1 ≤ c 0 ∧ cutsValid l (c 1) (cutFrom (fun j=>c (j+1)) n)
    exact ⟨hle,hmono 0 (by omega),hTail⟩

theorem cutFrom_intervals (c : ℕ→ℕ) (n : ℕ) :
    cutIntervals (c 0) (cutFrom c n)=List.ofFn (fun i : Fin n=>(c (i+1),c i)) := by
  induction n generalizing c with
  | zero => simp [cutFrom,cutIntervals]
  | succ n ih =>
    unfold cutFrom
    rw [List.ofFn_succ,List.ofFn_succ]
    change (c 1,c 0)::cutIntervals (c 1) (cutFrom (fun j=>c (j+1)) n)=_
    have H := ih (fun j=>c (j+1))
    change cutIntervals (c 1) (cutFrom (fun j=>c (j+1)) n)=_ at H
    rw [H]
    congr 1

/-- Actual graph chain as a finite indexed family, so original
structured interval labels and high/low/bad depths can be used without
changing the actual original subgraphs or their ratio product. -/
theorem indexed_chain_actual
    (basis : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (G : Finset (Fin d→ℤ)) (T m rank : ℕ) (q κ : ℝ) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (br : ℕ→ℕ)
    (hbr : ∀ i < m,∀ z∈G.image (renBranchAddr T (i+1)),
      2^(br i) ≤ (renBranchDescendants G T i (i+1) z).card ∧
      (renBranchDescendants G T i (i+1) z).card ≤ 2^(br i+1))
    (J Bmax Cmax H : ℝ) (hBmax : (d:ℝ) ≤ Bmax) (hH : 1 ≤ H)
    (hEnvelope : plateEnvelope d Bmax Cmax J q κ H)
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m rank q κ) (hJ : X.logBound J)
    (c : ℕ→ℕ) (n : ℕ) (hstart : c 0=X.hi) (hend : c n=X.lo)
    (hmono : ∀ i < n,c (i+1) ≤ c i) (hXB : X.B ≤ Bmax) (hXC : X.C+2*(n:ℝ) ≤ Cmax) :
    ∃ Y : Fin n→RenBranchGraphState d,
      (∀ i,(Y i).lo=c (i+1) ∧ (Y i).hi=c i) ∧
      (∀ i,(Y i).Valid basis G T m rank q κ ∧ (Y i).logBound J ∧
        (Y i).Kp ≤ X.Kp*(32*J^7*(2:ℝ)^m)^n ∧ (Y i).Kt ≤ X.Kt*H^n ∧
        (Y i).B ≤ Bmax+d ∧ (Y i).C ≤ Cmax+Bmax+5) ∧
      (∏ i : Fin n,(Y i).ratio) ≤ (512*J^4)^n*X.ratio := by
  have hc := cutFrom_valid c n X.lo hmono hend
  rw [hstart] at hc
  obtain ⟨xs,hMap,hV,hRatio⟩ := chain_actual basis G T m rank q κ hq hκ br hbr
    J Bmax Cmax H hBmax hH hEnvelope (cutFrom c n) X hX hJ hc hXB (by simpa [cutFrom] using hXC)
  rw [←hstart,cutFrom_intervals] at hMap
  have hlen : xs.length=n := by
    have hh := congrArg List.length hMap
    simpa using hh
  let Y : Fin n→RenBranchGraphState d := fun i=>xs[i.val]'(by omega)
  have hY (i : Fin n) : (Y i).lo=c (i+1) ∧ (Y i).hi=c i := by
    have hh := congrArg (fun l : List (ℕ×ℕ)=>l[i.val]?) hMap
    simp [Y,hlen,getElem?_pos, i.isLt] at hh
    exact hh
  have hYlist : List.ofFn Y=xs := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp [Y]
  refine ⟨Y,hY,?_,?_⟩
  · intro i
    have hi : Y i∈xs := List.getElem_mem _
    simpa [cutFrom] using hV (Y i) hi
  · rw [←hYlist] at hRatio
    simpa [List.map_ofFn,cutFrom,List.prod_ofFn,Function.comp_def] using hRatio

end RenBranchGraphState
end
end Falconer
