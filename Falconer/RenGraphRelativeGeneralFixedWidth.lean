import Falconer.RenBranchGraphPrefixGain
import Falconer.RenBranchGraphStageCost
import Falconer.RenBranchGraphPlateEnvelope
import Falconer.RenBranchParameters
import Falconer.RenBranchLargeMThreshold
import Falconer.RenBranchInitialState
import Falconer.RenBranchInitialBudgetWidthUniform
import Falconer.RenBranchLocalCostsFixedWidth

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2000000 in
/-- The full actual general multiscale *relative* Ren dual gain,
uniform over original depth and origins. The only remaining abstract
input is the uniform-over-fixed-geometry regular gain exponent,
which is separated to avoid a circular choice of chain widths.
All actual original points, tube tags, degrees, rank plate profiles,
uniform branching, high thinning, structured contacts and costs are
already proved in the preceding modules. -/
theorem renGraph_relative_general_fixed_width_from_uniform
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (k : ℕ) (hk : k+2 ≤ d)
    (q t κ : ℝ) (hq : 0 < q) (hqk : q < (k:ℝ)+1)
    (ht : max q (k:ℝ) < t) (htd : t ≤ d) (hκ : 0 < κ)
    (HUniform :
      let q₀ := max q (k:ℝ)
      let L := min (q₀+(t-q₀)/4) ((d:ℝ)-1)
      ∃ eHigh : ℝ, eHigh>0 ∧ ∀ B' C' : ℝ,0 ≤ B' → 0 ≤ C' →
        ∃ N₀ : ℕ,∀ s∈Icc L ((d:ℝ)-1),
          renGraphRegularRelative basis k B' C' q s κ eHigh N₀) :
    ∃ ε : ℝ, ε>0 ∧ ∃ g : ℝ, g>0 ∧ ∃ T Lc : ℕ,0 < T ∧ ∀ B C Cj : ℝ,0 ≤ B → 0 ≤ C → 1 ≤ Cj → ∃ N₀ : ℕ,∀ N≥N₀,
      ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (S : Finset (RenGraphNetTube d))
        (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ) (K Kt J : ℝ),
      1 ≤ K → 1 ≤ Kt → K ≤ renDepthRadius N^(-ε) → Kt ≤ renDepthRadius N^(-ε) →
      J ≤ Cj*(N+1:ℕ) →
      renGraphNiceGeometry basis (renDepthRadius N) B C o P S F D →
      renGraphPointProfile basis (renDepthRadius N) o P K t →
      renGraphPlateProfile basis (renDepthRadius N) C P F D 1 Kt q →
      renGraphPlateProfile basis (renDepthRadius N) C P F D (k+1) Kt κ →
      (⟨0,N,0,P,S,F,D,B,C,1,Kt⟩ : RenBranchGraphState d).logBound J →
      (2:ℝ)^((q+g)*(T*(N/T):ℕ)) ≤ (512*J^4)^Lc*(16*J^2)*((S.card:ℝ)/D) := by
  have hd : 0 < d := by omega
  have hd2 : 1 < d := by omega
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hqd : q < (d-1:ℕ) := hqk.trans_le (by
    have h : (k+1:ℕ) ≤ d-1 := by omega
    exact_mod_cast h)
  have hqd' : q < (d:ℝ)-1 := by
    rwa [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one] at hqd
  let q₀ := max q (k:ℝ)
  let g₀ := t-q₀
  let L := min (q₀+g₀/4) ((d:ℝ)-1)
  have hq₀ : q ≤ q₀ := le_max_left _ _
  have hg₀ : 0 < g₀ := sub_pos.mpr ht
  have hL : 0 ≤ L := le_min (by unfold q₀; positivity) (by linarith only [show (2:ℝ) ≤ d by exact_mod_cast (by omega : 2 ≤ d)])
  have hLD : L ≤ (d:ℝ)-1 := min_le_right _ _
  have hLhigh : L ≤ q₀+g₀/4 := min_le_left _ _
  obtain ⟨eHigh,heHigh,HReg⟩ := HUniform
  obtain ⟨eLow,heLow,ηCost,hηCost,e,he,η,hη,r,mRef,τ,hτ,eOrig,heOrig,T,
    hGain,hηHigh,hηLow,hr,hmRef,hT,hEven,hSmallE,hres,hbad,hγ,hτBound,hBad,hOrig1,hOrig2,hBlock,hBit,hUniform⟩ :=
    renBranchParameters_exists d q t q₀ eHigh hd hq.le ht heHigh
  let g := (eHigh/2)*(g₀^2/(32*(d:ℝ)^2))-(q+1)*eLow
  have hg : 0 < g := by unfold g g₀; linarith only [hGain]
  let R := r^mRef
  let Lc := 2*R+2
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨eCost,heCost,hCostAll⟩ := renBranchLocal_subpower_prefactors_fixed_width Lc d T q ηCost τ hq.le hηCost hτ
  obtain ⟨ε,hε,hInitialAll⟩ := renBranch_initial_numeric_budget_width_uniform d T hT eOrig eCost heOrig heCost hBit hUniform
  refine ⟨ε,hε,g,hg,T,Lc,hT,?_⟩
  intro B C Cj hB hC hCj
  let Bmax := (d:ℝ)
  let Cmax := C+2+2*(Lc:ℝ)
  let B' := Bmax+d
  let C' := Cmax+Bmax+5
  have hCmax : 0 ≤ Cmax := by unfold Cmax; positivity
  have hB' : 0 ≤ B' := by unfold B' Bmax; positivity
  have hC' : 0 ≤ C' := by unfold C'; positivity
  obtain ⟨Nreg,hReg⟩ := HReg B' C' hB' hC'
  obtain ⟨mLarge,hLarge⟩ := renBranch_large_m_threshold d R T Nreg hd hR hT hg₀ hτ
    (by simpa only [R,Nat.cast_pow] using hτBound)
  let A₀ : ℝ := 1+2*(d:ℝ)*(Cmax+1)+4*d+4*((d:ℝ)*(3*Bmax+Cmax))*d
  let A₁ : ℝ := 1+(d:ℝ)*(5+Cmax)+(2*(d:ℝ)*(Bmax+1)+(d:ℝ)*(3*Bmax+Cmax)+1)*(1+2*d)+d+2*d*(Cmax+1)
  let H₀ := 64*max (max (A₀^q) (A₀^κ)) (max (A₁^q) (A₁^κ))
  have hH₀ : 1 ≤ H₀ := (RenBranchGraphState.plateEnvelope_explicit d Bmax Cmax 1 q κ (by unfold Bmax; positivity) hCmax le_rfl hq.le hκ.le).1
  let A := renGraphPairPlateCost d B' C'
  have hA : 1 ≤ A := by
    unfold A renGraphPairPlateCost
    linarith only [show 0 ≤ 2*(d:ℝ)*(2*C'+1) by positivity, show 0 ≤ 8*(1+B')*(d:ℝ)*C' by positivity]
  obtain ⟨Ncost,hCost⟩ := hCostAll A H₀ hA hH₀
  let Lf := (renBranchInitialFibreLoss d T B:ℝ)
  let Ainit : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  let AI := max (Ainit^q) (Ainit^κ)
  have hLf : 1 ≤ Lf := by
    unfold Lf
    exact_mod_cast (show 1 ≤ renBranchInitialFibreLoss d T B by have := renBranchInitialFibreLoss_pos d T hB; omega)
  have hAinit : 1 ≤ Ainit := by
    unfold Ainit
    linarith only [show 0 ≤ (d:ℝ)*(5+C) by positivity,show 0 ≤ (2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d) by positivity,show 0 ≤ (d:ℝ) by positivity,show 0 ≤ 2*(d:ℝ)*(C+1) by positivity]
  have hAI : 1 ≤ AI := (Real.one_le_rpow hAinit hq.le).trans (le_max_left _ _)
  obtain ⟨Ninit,hInitial⟩ := hInitialAll Lf Cj AI hLf hCj hAI
  let N₀ := max Ninit (T*(max mLarge Ncost+1))
  refine ⟨N₀,?_⟩
  intro N hN o P S F D K Kt J hK hKt hKb hKtb hJb hGeom hpoint hPq hPκ hLog
  let m := N/T
  have hNinit : Ninit ≤ N := (le_max_left _ _).trans hN
  have hm : max mLarge Ncost+1 ≤ m := (Nat.le_div_iff_mul_le hT).mpr (by simpa [Nat.mul_comm] using (le_max_right _ _).trans hN)
  have hm0 : max mLarge Ncost ≤ m := (Nat.le_succ _).trans hm
  have hmL : mLarge ≤ m := (le_max_left _ _).trans hm0
  have hmC : Ncost ≤ T*m := by
    have hh : Ncost ≤ m := (le_max_right _ _).trans hm0
    exact hh.trans (Nat.le_mul_of_pos_left m hT)
  have hJ1 : 1 ≤ J := hLog.1
  obtain ⟨hKi,hErr,hKti,hJi⟩ := hInitial N hNinit K Kt J hK hKt hJ1 hKb hKtb hJb
  obtain ⟨G,br,X,hGn,hXlo,hXhi,hXpar,hXP,hXB,hXC,hXKp,hXKt,hXV,hXJ,hXRatio,_,_,hbrAll,_,hPrefix⟩ :=
    renBranch_initial_state basis N T (k+1) hT o P S F D B C K Kt t q κ J hB hC hK hKt
      (hq.le.trans (hq₀.trans ht.le)) hq.le hκ.le hGeom hpoint hPq hPκ hLog
  have hbr (i) (hi : i < m) := (hbrAll i hi).2
  have hbrD (i) (hi : i < m) := (hbrAll i hi).1
  have hPref (i) (hi : i ≤ m) :
      t*(i:ℝ)-eOrig*(m:ℝ) ≤ renBranchForwardPath br m T i := by
    have hh := hPrefix (eOrig/2*((T*m:ℕ):ℝ)) hKi i hi
    linarith only [hh,hErr i hi]
  let Hc := H₀*J^4
  obtain ⟨_,hHc,hEnv⟩ := RenBranchGraphState.plateEnvelope_explicit d Bmax Cmax J q κ
    (by unfold Bmax; positivity) hCmax hJ1 hq.le hκ.le
  have hXKt1 : 1 ≤ X.Kt := hXV.2.2.2.2.2.1
  have hXKp1 : 1 ≤ X.Kp := by rw [hXKp]
  have hXKtb : X.Kt ≤ renDepthRadius (T*m)^(-eCost) := by rw [hXKt]; exact hKti
  have hXKpb : X.Kp ≤ renDepthRadius (T*m)^(-eCost) := by
    rw [hXKp,renDepthRadius_neg_rpow]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨hp,ht',hw⟩ := hCost (T*m) hmC X.Kp X.Kt J hXKp1 hXKt1 hJ1 hXKpb hXKtb hJi
  obtain ⟨hLarge1,hLong,hMin,hTail,hDepth⟩ := hLarge m hmL
  have hCC : X.C+2*((2*r^mRef+2:ℕ):ℝ) ≤ Cmax := by rw [hXC]
  have hYY : ∀ n ≤ 2*r^mRef+2,∀ Y : RenBranchGraphState d,
      Y.Valid basis G T m (k+1) q κ → Y.logBound J →
      Y.Kp ≤ X.Kp*(32*J^7*(2:ℝ)^m)^n → Y.Kt ≤ X.Kt*Hc^n →
      Y.B ≤ Bmax+d → Y.C ≤ Cmax+Bmax+5 →
      τ*(m:ℝ) ≤ (Y.hi:ℝ)-Y.lo →
      Y.stageCost T q ((32*(d:ℝ)*η/(t-q₀))*((Y.hi-Y.lo:ℕ):ℝ)) (2*eOrig*m) eHigh eLow := by
    intro n hn Y hY hYJ hYp hYt hYB hYC hLongY
    have hYp' : Y.Kp ≤ X.Kp*(32*J^7*(2:ℝ)^m)^Lc := hYp.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ1)) (one_le_pow₀ (by norm_num))) hn) (zero_le_one.trans hXKp1))
    have hYt' : Y.Kt ≤ X.Kt*Hc^Lc := hYt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hHc hn) (zero_le_one.trans hXKt1))
    obtain ⟨hylo,hyhi,hyB,hyC,hyKp,hyKt,_,_,_,_,_⟩ := hY
    exact RenBranchGraphState.stageCost_of_prefactors T m k Lc q eHigh eLow ηCost τ (32*(d:ℝ)*η/(t-q₀)) (2*eOrig*m)
      hT hEven hq.le (hqd'.le.trans (sub_le_self _ zero_le_one)) hηCost hτ (div_nonneg (by positivity) (sub_nonneg.mpr ht.le)) (by positivity) hηHigh hηLow hγ
      hBlock (by convert mul_le_mul_of_nonneg_right hOrig2 (Nat.cast_nonneg (α:=ℝ) m) using 1 <;> ring)
      Y hylo hyhi hyB hyC hyKp hyKt hLongY B' C' X.Kp X.Kt J H₀ hYB hYC hXKp1 hXKt1 hJ1 hH₀ hYp' hYt' hp ht' hw
  have hGain' := RenBranchGraphState.structured_gain_from_prefix basis G T m k hT hEven hd2 q κ t q₀ hq.le hqd hκ.le hq₀ ht
    br hbr hbrD X hXV hXlo hXhi J Bmax Cmax Hc le_rfl hHc hEnv hXJ (by rw [hXB])
    r mRef (by omega) (by omega) e eOrig η τ eHigh eLow L he.le heOrig.le hOrig1 hη hτ heHigh heLow hL hLD hLhigh
    hres hbad hSmallE hLarge1 hLong hMin (by simpa only [R,Nat.cast_pow] using hTail) hBad hCC Nreg hReg hDepth hPref hYY
  have heq : q+g=q+(eHigh/2)*((t-q₀)^2/(32*(d:ℝ)^2))-(q+1)*eLow := by unfold g g₀; ring
  rw [heq]
  exact hGain'.trans ((mul_le_mul_of_nonneg_left hXRatio (by positivity : 0 ≤ (512*J^4)^Lc)).trans_eq (by ring))

end
end Falconer
