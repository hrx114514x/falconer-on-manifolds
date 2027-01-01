import Falconer.RenBranchGraphIndexedChain
import Falconer.RenBranchStructuredDepth
import Falconer.RenBranchGraphHighAny
import Falconer.RenBranchGraphWeakStage
import Falconer.RenBranchLocalCosts

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
namespace RenBranchGraphState

/-- Numeric local costs sufficient for every actual stage, including
the larger cost of exact high-slope weighted thinning. -/
def stageCost (X : RenBranchGraphState d) (T : ℕ) (q Ehigh Elow eHigh eLow : ℝ) : Prop :=
  let ℓ := X.hi-X.lo
  let N := T*ℓ
  let n := N/2
  X.Kp*(2:ℝ)^ℓ*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^((Ehigh+((ℓ:ℕ):ℝ)/T)*T+(d:ℝ)*T)) ≤ renDepthRadius n^(-eHigh) ∧
  (2:ℝ)^(T*d+ℓ)*(2:ℝ)^((Ehigh+((ℓ:ℕ):ℝ)/T)*T) ≤ renDepthRadius n^(-eHigh) ∧
  X.Kt ≤ renDepthRadius n^(-eHigh) ∧
  (1+(N+1:ℕ)*2^q)*(X.Kp*((4:ℝ)^d*(2:ℝ)^ℓ*(2:ℝ)^(Elow*T+q*T))*4^q)*
    (X.Kt*(renGraphPairPlateCost d X.B X.C)^q) ≤ renDepthRadius N^(-eLow)

set_option maxHeartbeats 2000000 in
/-- Actual original structured multiscale gain: all true local graph
factors from the same original selected chain multiply, and the
positive fraction of high contacts creates strict gain. Only explicit
smallness of finite numeric costs remains in the premises; no
multiscale or scalar incidence principle is assumed beyond the proved
uniform regular gain family. -/
theorem structured_gain
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m k : ℕ) (hT : 0 < T) (hTeven : Even T) (hd : 1 < d)
    (q κ : ℝ) (hq : 0 ≤ q) (hqD : q < (d-1:ℕ)) (hκ : 0 ≤ κ)
    (br : ℕ→ℕ)
    (hbr : ∀ i < m,∀ z∈G.image (renBranchAddr T (i+1)),
      2^(br i) ≤ (renBranchDescendants G T i (i+1) z).card ∧
      (renBranchDescendants G T i (i+1) z).card ≤ 2^(br i+1))
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m (k+1) q κ)
    (hXlo : X.lo=0) (hXhi : X.hi=m)
    (J Bmax Cmax Hc : ℝ) (hBmax : (d:ℝ) ≤ Bmax) (hHc : 1 ≤ Hc)
    (hEnvelope : plateEnvelope d Bmax Cmax J q κ Hc) (hJ : X.logBound J)
    (N' n : ℕ) (a b : ℕ→ℕ) (hN' : N' ≤ m) (ha : a n=N')
    (horder : ∀ i < n,a i < b i ∧ b i ≤ N' ∧ b i ≤ a (i+1))
    (hgapOrder : ∀ i ≤ n,(if i=0 then 0 else b (i-1)) ≤ a i)
    (hXB : X.B ≤ Bmax) (hXC : X.C+2*((2*n+2:ℕ):ℝ) ≤ Cmax)
    (τ hFrac eHigh eLow γhigh Elow L : ℝ) (N₀ : ℕ) (hτ : 0 < τ) (hFrac0 : 0 ≤ hFrac)
    (heHigh : 0 < eHigh) (heLow : 0 < eLow) (hγhigh : 0 ≤ γhigh) (hElow : 0 ≤ Elow)
    (hL : 0 ≤ L) (hLD : L ≤ (d:ℝ)-1)
    (HReg : ∀ s∈Icc L ((d:ℝ)-1),
      renGraphRegularRelative basis k (Bmax+d) (Cmax+Bmax+5) q s κ eHigh N₀)
    (hLongDepth : ∀ ℓ : ℕ,τ*(m:ℝ) ≤ ℓ → N₀ ≤ T*ℓ/2)
    (hHigh : ∀ i < n,τ*(m:ℝ) ≤ (b i:ℝ)-a i ∧
      L ≤ (renBranchForwardPath br m T (b i)-renBranchForwardPath br m T (a i))/((b i:ℝ)-a i) ∧
      (renBranchForwardPath br m T (b i)-renBranchForwardPath br m T (a i))/((b i:ℝ)-a i) ≤ d ∧
      ∀ j,a i ≤ j → j ≤ b i →
        |renBranchForwardPath br m T j-renBranchForwardPath br m T (a i)-
          ((renBranchForwardPath br m T (b i)-renBranchForwardPath br m T (a i))/((b i:ℝ)-a i))*((j:ℝ)-a i)| ≤ γhigh*((b i:ℝ)-a i))
    (hGap : ∀ i ≤ n,let c := if i=0 then 0 else b (i-1)
      ∀ j,c ≤ j → j ≤ a i → renBranchForwardPath br m T c+q*((j:ℝ)-c)-Elow ≤ renBranchForwardPath br m T j)
    (hHighDepth : hFrac*(m:ℝ) ≤ ∑ i∈Finset.range n,((b i:ℝ)-a i))
    (hTail : ((m-N':ℕ):ℝ) < τ*(m:ℝ))
    (hBad : ((2*n+2:ℕ):ℝ)*τ ≤ eLow)
    (hCost : ∀ Y : RenBranchGraphState d,
      Y.Valid basis G T m (k+1) q κ → Y.logBound J →
      Y.Kp ≤ X.Kp*(32*J^7*(2:ℝ)^m)^(2*n+2) → Y.Kt ≤ X.Kt*Hc^(2*n+2) →
      Y.B ≤ Bmax+d → Y.C ≤ Cmax+Bmax+5 →
      τ*(m:ℝ) ≤ (Y.hi:ℝ)-Y.lo → stageCost Y T q (γhigh*((Y.hi-Y.lo:ℕ):ℝ)) Elow eHigh eLow) :
    (2:ℝ)^((q+(eHigh/2)*hFrac-(q+1)*eLow)*(T*m:ℕ)) ≤ (512*J^4)^(2*n+2)*X.ratio := by
  let p := renStructuredForwardEndpoint m n a b
  let c := fun j=>m-p j
  let l := fun i:ℕ=>(p (i+1):ℝ)-p i
  let M := 2*n+2
  let I := Finset.range M
  let Hi := (Finset.range n).image (fun i=>2*i+1)
  let Bad := I.filter (fun i=>l i < τ*(m:ℝ))
  have hcuts := renStructuredCut_monotone m N' n a b hN' ha horder hgapOrder
  change c 0=m ∧ c M=0 ∧ ∀ j < M,c (j+1) ≤ c j at hcuts
  obtain ⟨Y,hYlabel,hYvalid,hYratio⟩ := indexed_chain_actual basis G T m (k+1) q κ hq hκ
    br hbr J Bmax Cmax Hc hBmax hHc hEnvelope X hX hJ c M
    (hcuts.1.trans hXhi.symm) (hcuts.2.1.trans hXlo.symm) hcuts.2.2 hXB hXC
  obtain ⟨hl0,hlSum,hlHigh⟩ := renStructured_interval_depth_sum m N' n a b hN' ha horder hgapOrder
  obtain ⟨hHi,hBadSub,hDisj,hBadDepth⟩ := renStructured_short_bad_depth m N' n a b hN' ha horder hgapOrder τ hτ.le (fun i hi=>(hHigh i hi).1)
  let R := fun i : ℕ=>if hi:i < M then (Y ⟨i,hi⟩).ratio else 1
  have hRprod : (∏ i∈I,R i)=(∏ i : Fin M,(Y i).ratio) := by
    unfold I
    rw [←Fin.prod_univ_eq_prod_range R M]
    apply Finset.prod_congr rfl
    intro i _
    unfold R
    rw [dif_pos i.isLt]
  have hpmono := renStructuredForwardEndpoint_monotone m N' n a b hN' ha horder hgapOrder
  have hpbound (j : ℕ) (hj : j ≤ M) : p j ≤ m := by
    have hh : ∀ z : ℕ,j ≤ z → z ≤ M → p j ≤ p z := by
      intro z hz
      induction z,hz using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ z hz ih => intro hz'; exact (ih (by omega)).trans (hpmono z (by omega))
    simpa [p,M,renStructuredForwardEndpoint_final] using hh M hj le_rfl
  have hlabels (i : Fin M) :
      m-(Y i).hi=p i ∧ m-(Y i).lo=p (i+1) ∧
      (((Y i).hi-(Y i).lo:ℕ):ℝ)=l i := by
    obtain ⟨hlo,hhi⟩ := hYlabel i
    have h1 := hpbound i.val i.isLt.le
    have h2 := hpbound (i.val+1) (by omega)
    have h3 := hpmono i.val i.isLt
    refine ⟨by rw [hhi]; unfold c; omega,by rw [hlo]; unfold c; omega,?_⟩
    rw [hlo,hhi]
    unfold c l
    have he : m-p i- (m-p (i+1))=p (i+1)-p i := by omega
    rw [he,Nat.cast_sub h3]
  have hLong (i : Fin M) (hi : i.val ∉ Bad) : τ*(m:ℝ) ≤ (Y i).hi-(Y i).lo := by
    have hh : ¬l i < τ*(m:ℝ) := fun h=>hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,h⟩)
    rw [←(hlabels i).2.2,Nat.cast_sub (hYvalid i).1.1] at hh
    exact le_of_not_gt hh
  have hBadOne (i : ℕ) (hi : i∈Bad) : 1 ≤ R i := by
    have hi' := Finset.mem_range.mp (hBadSub hi)
    rw [show R i=(Y ⟨i,hi'⟩).ratio by unfold R; rw [dif_pos hi']]
    exact ratio_ge_one basis G T m (k+1) q κ _ (hYvalid _).1
  have hRHi (i : ℕ) (hi : i∈Hi) : (2:ℝ)^((q+eHigh/2)*((T:ℝ)*l i)) ≤ R i := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp hj
    have hiM : 2*j+1 < M := by unfold M; omega
    let u : Fin M := ⟨2*j+1,hiM⟩
    let Z := Y u
    let s := (renBranchForwardPath br m T (b j)-renBranchForwardPath br m T (a j))/((b j:ℝ)-a j)
    obtain ⟨hLongj,hsL,hsD,hsLin⟩ := hHigh j hj'
    have hLabel := hlabels u
    have hEndpoints := renStructuredForwardEndpoint_high m n a b j hj'
    change m-Z.hi=p (2*j+1) ∧ m-Z.lo=p (2*j+1+1) ∧ _ at hLabel
    unfold p at hLabel
    rw [show 2*j+1+1=2*j+2 by omega,hEndpoints.1,hEndpoints.2] at hLabel
    obtain ⟨hZv,hZJ,hZp,hZt,hZB,hZC⟩ := hYvalid u
    have hlongZ : τ*(m:ℝ) ≤ (Z.hi:ℝ)-Z.lo := by
      rw [←Nat.cast_sub hZv.1,hLabel.2.2]
      change τ*(m:ℝ) ≤ (p (2*j+1+1):ℝ)-p (2*j+1)
      unfold p
      rw [show 2*j+1+1=2*j+2 by omega,hEndpoints.1,hEndpoints.2]
      exact hLongj
    obtain ⟨hKp,hKr,hKt,_⟩ := hCost Z hZv hZJ hZp hZt hZB hZC hlongZ
    have hlinZ (i) (hi1 : m-Z.hi ≤ i) (hi2 : i ≤ m-Z.lo) :
      |renBranchForwardPath br m T i-renBranchForwardPath br m T (m-Z.hi)-s*((i:ℝ)-(m-Z.hi:ℕ))| ≤ γhigh*((Z.hi-Z.lo:ℕ):ℝ) := by
      rw [hLabel.1] at hi1 ⊢
      rw [hLabel.2.1] at hi2
      rw [hLabel.2.2]
      change _ ≤ γhigh*((p (2*j+1+1):ℝ)-p (2*j+1))
      unfold p
      rw [show 2*j+1+1=2*j+2 by omega,hEndpoints.1,hEndpoints.2]
      exact hsLin i hi1 hi2
    have hn : T*(Z.hi-Z.lo)=2*(T*(Z.hi-Z.lo)/2) := by
      obtain ⟨t,ht⟩ := hTeven
      have he : T=2*t := by omega
      rw [he,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hGain := regular_gain_any_high_slope basis G T m k hT hd q κ br hbr Z hZv s (γhigh*((Z.hi-Z.lo:ℕ):ℝ))
      (hL.trans hsL) hsD (by positivity) hlinZ _ N₀ hn (hLongDepth _ (by rw [Nat.cast_sub hZv.1]; exact hlongZ)) _ _ eHigh hZB hZC
      (HReg (min s ((d:ℝ)-1)) ⟨le_min hsL hLD,min_le_right _ _⟩) hKp hKr hKt
    rw [show R (2*j+1)=Z.ratio by unfold R Z u; rw [dif_pos hiM]]
    apply le_of_lt
    convert hGain using 1
    rw [show -2*q-eHigh=-(2*q+eHigh) by ring,renDepthRadius_neg_rpow]
    congr 1
    have hh : (2:ℝ)*((T*(Z.hi-Z.lo)/2:ℕ):ℝ)=(T:ℝ)*((Z.hi-Z.lo:ℕ):ℝ) := by exact_mod_cast hn.symm
    rw [hLabel.2.2] at hh
    change (2:ℝ)*((T*(Z.hi-Z.lo)/2:ℕ):ℝ)=(T:ℝ)*l (2*j+1) at hh
    rw [←hh]
    ring
  have hRLow (i : ℕ) (hi : i∈I) (hiH : i ∉ Hi) (hiB : i ∉ Bad) :
      (2:ℝ)^((q-eLow)*((T:ℝ)*l i)) ≤ R i := by
    have hiM := Finset.mem_range.mp hi
    let u : Fin M := ⟨i,hiM⟩
    let Z := Y u
    have hiTail : i≠2*n+1 := by
      intro he; subst i
      have hEnd := renStructuredForwardEndpoint_tail m N' n a b ha
      apply hiB
      apply Finset.mem_filter.mpr
      refine ⟨hi,?_⟩
      change (p (2*n+1+1):ℝ)-p (2*n+1) < τ*(m:ℝ)
      unfold p
      rw [show 2*n+1+1=2*n+2 by omega,hEnd.1,hEnd.2,←Nat.cast_sub hN']
      exact hTail
    have hiEven : i%2=0 := by
      by_cases he : i%2=0
      · exact he
      · exfalso
        let j := i/2
        have hj : j < n := by unfold j; unfold M at hiM; omega
        apply hiH
        exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,by unfold j; omega⟩
    let j := i/2
    have hj : j ≤ n := by unfold j M at *; omega
    have hei : i=2*j := by unfold j; omega
    have hEnd := renStructuredForwardEndpoint_gap m n a b j hj
    have hLabel := hlabels u
    change m-Z.hi=p i ∧ m-Z.lo=p (i+1) ∧ _ at hLabel
    unfold p at hLabel
    rw [hei,hEnd.1,hEnd.2] at hLabel
    obtain ⟨hZv,hZJ,hZp,hZt,hZB,hZC⟩ := hYvalid u
    obtain ⟨_,_,_,hCostZ⟩ := hCost Z hZv hZJ hZp hZt hZB hZC (hLong u hiB)
    have hGain := weak_gain_of_forward basis G T m (k+1) q κ hT hq hqD br hbr Z hZv Elow eLow hElow
      (by
        intro x hx1 hx2
        rw [hLabel.1] at hx1 ⊢
        rw [hLabel.2.1] at hx2
        exact hGap j hj x hx1 hx2) hCostZ
    rw [show R i=Z.ratio by simp [R,hiM,Z,u]]
    rw [renDepthRadius_neg_rpow] at hGain
    have hℓZ : ((Z.hi-Z.lo:ℕ):ℝ)=l i := hLabel.2.2
    rw [Nat.cast_mul,hℓZ] at hGain
    exact hGain
  have hDepth : ∑ i∈I,(T:ℝ)*l i=(T*m:ℕ) := by
    rw [←Finset.mul_sum,hlSum,Nat.cast_mul]
  have hHighDepth' : hFrac*((T*m:ℕ):ℝ) ≤ ∑ i∈Hi,(T:ℝ)*l i := by
    rw [←Finset.mul_sum,hlHigh,Nat.cast_mul]
    convert mul_le_mul_of_nonneg_left hHighDepth (Nat.cast_nonneg (α:=ℝ) T) using 1  <;> ring
  have hBadDepth' : ∑ i∈Bad,(T:ℝ)*l i ≤ eLow*((T*m:ℕ):ℝ) := by
    rw [←Finset.mul_sum,Nat.cast_mul]
    have hh := hBadDepth.trans (mul_le_mul_of_nonneg_right hBad (Nat.cast_nonneg m))
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg T)).trans_eq (by ring)
  have hGain := renMultiscale_multiply_gain I Hi Bad (fun i=>(T:ℝ)*l i) R
    ((T*m:ℕ):ℝ) q (eHigh/2) eLow hFrac hq (by positivity) heLow.le (Nat.cast_nonneg _) hHi hBadSub hDisj
    (fun i hi=>mul_nonneg (Nat.cast_nonneg T) (hl0 i (Finset.mem_range.mp hi))) hDepth hBadDepth' hHighDepth' hBadOne hRHi hRLow
  rw [hRprod] at hGain
  exact hGain.trans hYratio

end RenBranchGraphState
end
end Falconer
