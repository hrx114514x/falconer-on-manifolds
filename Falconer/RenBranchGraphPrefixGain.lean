import Falconer.RenBranchGraphStructuredGain
import Falconer.RenBranchStructuredArbitrary

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)
namespace RenBranchGraphState

set_option maxHeartbeats 1000000 in
/-- The exact structured branch decomposition is applied to the same
original forward branch path. All high contacts and complement gaps,
including the bounded remaining terminal depth, satisfy the actual
graph-chain gain theorem. -/
theorem structured_gain_from_prefix
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m k : ℕ) (hT : 0 < T) (hEven : Even T) (hd : 1 < d)
    (q κ t q₀ : ℝ) (hq : 0 ≤ q) (hqD : q < (d-1:ℕ)) (hκ : 0 ≤ κ) (hqq₀ : q ≤ q₀) (hqt : q₀ < t)
    (br : ℕ→ℕ)
    (hbr : ∀ i < m,∀ z∈G.image (renBranchAddr T (i+1)),
      2^(br i) ≤ (renBranchDescendants G T i (i+1) z).card ∧
      (renBranchDescendants G T i (i+1) z).card ≤ 2^(br i+1))
    (hbrD : ∀ i < m,br i ≤ d*T)
    (X : RenBranchGraphState d) (hX : X.Valid basis G T m (k+1) q κ)
    (hXlo : X.lo=0) (hXhi : X.hi=m)
    (J Bmax Cmax Hc : ℝ) (hBmax : (d:ℝ) ≤ Bmax) (hHc : 1 ≤ Hc)
    (hEnvelope : plateEnvelope d Bmax Cmax J q κ Hc) (hJ : X.logBound J)
    (hXB : X.B ≤ Bmax)
    (r mRef : ℕ) (hr : 0 < r) (hmRef : 0 < mRef)
    (e eOrig η τ eHigh eLow L : ℝ)
    (he : 0 ≤ e) (heOrig : 0 ≤ eOrig) (heOrig' : 2*eOrig ≤ e) (hη : 0 < η)
    (hτ : 0 < τ) (heHigh : 0 < eHigh) (heLow : 0 < eLow)
    (hL : 0 ≤ L) (hLD : L ≤ (d:ℝ)-1) (hLhigh : L ≤ q₀+(t-q₀)/4)
    (hres : (d:ℝ) ≤ η*r) (hbad : (d:ℝ)^2/((mRef:ℝ)*η^2) ≤ e)
    (hSmallE : (1+(d:ℝ))*e ≤ (t-q₀)/4)
    (hLarge : 2*r^mRef ≤ m)
    (hlong : 2*(d:ℝ) < (t-q₀)/2*((m/r^mRef:ℕ):ℝ))
    (hminLength : τ*(m:ℝ) ≤ (t-q₀)/2*((m/r^mRef:ℕ):ℝ)/(2*(d:ℝ)))
    (hTail : (r^mRef:ℝ) ≤ τ*(m:ℝ))
    (hBad : ((2*r^mRef+2:ℕ):ℝ)*τ ≤ eLow)
    (hXC : X.C+2*((2*r^mRef+2:ℕ):ℝ) ≤ Cmax)
    (N₀ : ℕ)
    (HReg : ∀ s∈Icc L ((d:ℝ)-1),
      renGraphRegularRelative basis k (Bmax+d) (Cmax+Bmax+5) q s κ eHigh N₀)
    (hLongDepth : ∀ ℓ : ℕ,τ*(m:ℝ) ≤ ℓ → N₀ ≤ T*ℓ/2)
    (hPrefix : ∀ i ≤ m,t*(i:ℝ)-eOrig*(m:ℝ) ≤ renBranchForwardPath br m T i)
    (hCost : ∀ n ≤ 2*r^mRef+2,∀ Y : RenBranchGraphState d,
      Y.Valid basis G T m (k+1) q κ → Y.logBound J →
      Y.Kp ≤ X.Kp*(32*J^7*(2:ℝ)^m)^n → Y.Kt ≤ X.Kt*Hc^n →
      Y.B ≤ Bmax+d → Y.C ≤ Cmax+Bmax+5 →
      τ*(m:ℝ) ≤ (Y.hi:ℝ)-Y.lo →
      stageCost Y T q ((32*(d:ℝ)*η/(t-q₀))*((Y.hi-Y.lo:ℕ):ℝ)) (2*eOrig*m) eHigh eLow) :
    (2:ℝ)^((q+(eHigh/2)*((t-q₀)^2/(32*(d:ℝ)^2))-(q+1)*eLow)*(T*m:ℕ)) ≤
      (512*J^4)^(2*r^mRef+2)*X.ratio := by
  let f := renBranchForwardPath br m T
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hq₀ : 0 ≤ q₀ := hq.trans hqq₀
  have hLip := renBranchForwardPath_Lip (d:=d) br m T hT hbrD
  obtain ⟨N',hN',hrem,hhalf,n,hn,a,b,ha,hord,hHigh,hHighSum,hGap,hSum⟩ :=
    renBranchStructured_arbitrary_depth f d q₀ t e eOrig η m r mRef hd0 hq₀ hqt he hη heOrig heOrig'
      hr hmRef hLarge hres hbad hlong (renBranchForwardPath_zero _ _ _) hLip hPrefix
  have hGaps (i) (hi : i ≤ n) := (hGap i hi).1
  have hHigh' (i) (hi : i < n) := hHigh i hi
  have hFrac : ((t-q₀)^2/(32*(d:ℝ)^2))*(m:ℝ) ≤ ∑ i∈Finset.range n,((b i:ℝ)-a i) := by
    apply le_trans _ hHighSum
    have h1 : (t-q₀)/4 ≤ (t-q₀)/2-(1+(d:ℝ))*e := by linarith
    have hg : 0 < t-q₀ := sub_pos.mpr hqt
    have h2 : (t-q₀)^2/(16*(d:ℝ)^2) ≤ ((t-q₀)/(4*(d:ℝ)))*(((t-q₀)/2-(1+(d:ℝ))*e)/(d:ℝ)) := by
      calc
        _ = ((t-q₀)/(4*(d:ℝ)))*(((t-q₀)/4)/(d:ℝ)) := by field_simp [hd0.ne']; ring
        _  ≤  _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hd0.le) (by positivity)
    calc
      _ = ((t-q₀)^2/(16*(d:ℝ)^2))*((m:ℝ)/2) := by ring
      _  ≤  ((t-q₀)^2/(16*(d:ℝ)^2))*(N':ℝ) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _  ≤  _ := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  have hBad' : ((2*n+2:ℕ):ℝ)*τ ≤ eLow :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*n+2 ≤ 2*r^mRef+2 by omega)) hτ.le).trans hBad
  have hXC' : X.C+2*((2*n+2:ℕ):ℝ) ≤ Cmax :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast (show 2*n+2 ≤ 2*r^mRef+2 by omega)) (by norm_num)) _).trans hXC
  have hTail' : ((m-N':ℕ):ℝ) < τ*(m:ℝ) :=
    (by exact_mod_cast hrem : ((m-N':ℕ):ℝ) < (r^mRef:ℕ)).trans_le (by simpa only [Nat.cast_pow] using hTail)
  have hHighFinal (i) (hi : i < n) :
      τ*(m:ℝ) ≤ (b i:ℝ)-a i ∧
      L ≤ (f (b i)-f (a i))/((b i:ℝ)-a i) ∧
      (f (b i)-f (a i))/((b i:ℝ)-a i) ≤ d ∧
      ∀ j,a i ≤ j → j ≤ b i →
        |f j-f (a i)-((f (b i)-f (a i))/((b i:ℝ)-a i))*((j:ℝ)-a i)| ≤
          (32*(d:ℝ)*η/(t-q₀))*((b i:ℝ)-a i) := by
    obtain ⟨hmin,hs,hlin⟩ := hHigh i hi
    have hab := (hord i hi).1
    have hb := (hord i hi).2.1.trans hN'
    have hden : 0 < (b i:ℝ)-a i := sub_pos.mpr (by exact_mod_cast hab)
    exact ⟨hminLength.trans hmin,hLhigh.trans hs,
      (div_le_iff₀ hden).mpr (hLip (a i) (b i) hab.le).2,hlin⟩
  have hGapFinal (i) (hi : i ≤ n) : let c := if i=0 then 0 else b (i-1)
      ∀ j,c ≤ j → j ≤ a i → f c+q*((j:ℝ)-c)-2*eOrig*m ≤ f j := by
    dsimp only
    intro j h1 h2
    have hh := (hGap i hi).2 j h1 h2
    have hnon : 0 ≤ (j:ℝ)-(if i=0 then 0 else b (i-1):ℕ) := sub_nonneg.mpr (by exact_mod_cast h1)
    have hqmul := mul_le_mul_of_nonneg_right hqq₀ hnon
    have hEmul := mul_le_mul_of_nonneg_left (show (N':ℝ) ≤ m by exact_mod_cast hN') (show 0 ≤ 2*eOrig by positivity)
    linarith only [hh,hqmul,hEmul]
  have hgain := structured_gain basis G T m k hT hEven hd q κ hq hqD hκ br hbr X hX hXlo hXhi
    J Bmax Cmax Hc hBmax hHc hEnvelope hJ N' n a b hN' ha hord hGaps hXB hXC'
    τ ((t-q₀)^2/(32*(d:ℝ)^2)) eHigh eLow (32*(d:ℝ)*η/(t-q₀)) (2*eOrig*m) L N₀ hτ (by positivity)
    heHigh heLow (div_nonneg (by positivity) (sub_nonneg.mpr hqt.le)) (by positivity) hL hLD HReg hLongDepth hHighFinal hGapFinal hFrac hTail' hBad'
    (hCost (2*n+2) (by omega))
  have hJ1 : 1 ≤ J := hJ.1
  exact hgain.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by nlinarith [show 1 ≤ J^4 from one_le_pow₀ hJ1]) (by omega)) X.ratio_nonneg)

end RenBranchGraphState
end
end Falconer
