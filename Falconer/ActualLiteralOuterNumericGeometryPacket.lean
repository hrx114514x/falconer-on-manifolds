import Falconer.ActualLiteralOuterMaskScale
import Falconer.ActualBDyadicGeometryPacket
import Falconer.ActualBModelScalePacket
import Falconer.ActualBDegreeProfilePacket
open Set
namespace Falconer
noncomputable section
/-- Both outer classes share the same rounded actual cut depth
and B geometry. This is the literal a=g₁=g₂=0, p=c, v=N
specialization, retaining the extra descriptor length and actual
full test width (i+1). -/
theorem actualLiteralOuter_geometry_packet
    (N s c i n:ℕ) (hN:0<N) (hc:4*c≤N) (hs:20*s≤N)
    {base Bdiam MB ctest aperture Aw Ccap Jtest:ℝ}
    (hbase:0<base) (hB:0≤Bdiam) (hMB:0≤MB) (hctest:0<ctest)
    (hap:0<aperture) (hap₁:aperture≤1) (hAw:1≤Aw) (hCcap:0≤Ccap)
    (hcapAw:Ccap≤Aw) (hdiamAw:3*Bdiam≤Aw) (hJ:0<Jtest) (hi:((i+2:ℕ):ℝ)≤Jtest)
    (hsmall:4*ctest*(MB*Bdiam)*Jtest≤((2:ℝ)^s)^450)
    (hpay:16*MB*Bdiam*((n+1:ℕ)+1)≤((2:ℝ)^s)^20)
    (hpayW:2+MB*Bdiam≤((2:ℝ)^s)^470) :
    let R := (2:ℝ)^N
    let σ := (s:ℝ)/N
    let Z := (2:ℝ)^s
    let P := (2:ℝ)^c
    let X := (2:ℝ)^(N-c)
    let Y := (2:ℝ)^c
    let L := (2:ℝ)^((N-c+1)/2)
    let τ := Z^30/P
    let δ := rejectionCapRadius Z Y aperture
    let W := Aw*(1+rejectionSymbolBudget Z L+δ⁻¹+Y/Z^30)
    Z^10≤X ∧ 0<Y ∧ Y≤X*Z^2 ∧ 0≤L ∧ L≤X*Z^2 ∧ R*τ=X*Z^30 ∧
    0<τ ∧ 0<δ ∧ δ≤1 ∧ 1≤W ∧ rejectionSymbolBudget Z L≤W ∧ Ccap*δ⁻¹≤W ∧
    4*ctest*(MB*Bdiam)*R^(50*σ)≤R^(500*σ)/Jtest ∧
    MB*(4*(Bdiam/P)+Bdiam*δ+Bdiam*δ)≤τ/2 ∧
    MB*(2*(Bdiam/P)+Bdiam*δ)≤τ/(2*((n+1:ℕ)+1)) ∧
    2*(Bdiam/P)+Bdiam≤W*τ ∧
    τ+τ+MB*Bdiam*δ≤directionTestWidth R σ Jtest (i+2:ℕ) c ∧
    ∃ k:ℕ,(base/P)⁻¹*(4*(2*τ))≤(k:ℝ) ∧
      ((2*k+1:ℕ):ℝ)^(n+2)≤(16/base+3)^(n+2)*Z^(30*(n+2)) := by
  dsimp only
  obtain ⟨hcN,hLL,hL',hX,hY,hL,_⟩ := actualLiteralOuter_lengths N c s hc hs
  have H := actualB_dyadic_geometry_packet (R:=(2:ℝ)^N) (σ:=(s:ℝ)/N)
    (one_le_pow₀ (by norm_num)) (by positivity) s n 0 c N 0 0 ((N-c+1)/2) (i+1)
    (actualDyadicSlack_eq N s hN) le_rfl le_rfl (Nat.zero_le c) (Nat.zero_le c) hcN hX
    (by simpa only [Nat.sub_zero] using hY) hL hbase hB hMB hctest hap hap₁ hAw hCcap hcapAw hdiamAw hJ hi
    (Wmask:=rejectionSymbolBudget ((2:ℝ)^s) ((2:ℝ)^((N-c+1)/2))) le_rfl hsmall hpay hpayW
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,_,hk⟩ := H
  simp only [Nat.sub_zero,pow_zero,div_one] at *
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,hk⟩

/-- Both distinct original profile row and column threshold degrees
at the full outer [0,c] test. The common lattice radius is the
one actually produced by the outer geometry packet. -/
theorem actualLiteralOuter_degree_both
    (A₁ A₂:ℕ→ℝ) (d s c loss k:ℕ)
    {R σ base:ℝ} (hR:1≤R) (hσ:0≤σ) (hZpow:R^σ=(2:ℝ)^s) (hs:0<s)
    (hbase:0<base) (hC:(16/base+3)^d≤R^σ)
    (hk:((2*k+1:ℕ):ℝ)^d≤(16/base+3)^d*(R^σ)^(30*d)) :
    ((actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A₁ p g p) 0 c*(2*k+1)^d:ℕ):ℝ)≤
      R^(profileIntervalCost A₁ c 0 c+σ*((32*d+loss+2:ℕ):ℝ)) ∧
    ((actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A₂ p g p) 0 c*(2*k+1)^d:ℕ):ℝ)≤
      R^(profileIntervalCost A₂ c 0 c+σ*((32*d+loss+2:ℕ):ℝ)) := by
  have H₁ := actualB_degree_profile_packet A₁ d s 0 0 c loss k hR hσ hZpow hs le_rfl (Nat.zero_le c)
    (by omega) hbase hC hk
  have H₂ := actualB_degree_profile_packet A₂ d s 0 0 c loss k hR hσ hZpow hs le_rfl (Nat.zero_le c)
    (by omega) hbase hC hk
  rw [show 32*d=2*d+30*d by omega]
  exact ⟨by simpa only [Nat.sub_self,mul_zero,pow_zero,one_mul] using H₁,
    by simpa only [Nat.sub_self,mul_zero,pow_zero,one_mul] using H₂⟩
/-- Pay the two actual A/B remainder costs after exact nonunit P
cancellation, using one fixed slack and the actual model-mass loss. -/
theorem actualLiteralOuter_residual_numeric
    (d J:ℕ) {R P σ err Kmass Aw aperture Cres TA TB TAp TBp:ℝ}
    (hR:1≤R) (hP:0<P) (hK:0≤Kmass) (hK':Kmass≤R^(2*err))
    (hCres:0≤Cres) (hAw:0≤Aw) (hap:0<aperture)
    (hBfixed:P^d*(4*Aw*(aperture⁻¹+5))^J≤R^σ)
    (hAfixed:2*P^d*Cres≤R^σ)
    (hTA:TAp+σ≤TA) (hTB:TBp+4*err+σ≤TB) :
    P^d*(Kmass^2*((4*Aw*(aperture⁻¹+5))^J*R^(-TB)))≤R^(-TBp) ∧
    2*P^d*(Cres*R^(-TA))≤R^(-TAp) := by
  have hRp:0<R := zero_lt_one.trans_le hR
  constructor
  · calc
      _=Kmass^2*(P^d*(4*Aw*(aperture⁻¹+5))^J)*R^(-TB) := by ring
      _≤(R^(2*err))^2*R^σ*R^(-TB) := by gcongr
      _=R^(4*err+σ-TB) := by
        rw [←Real.rpow_mul_natCast hRp.le,←Real.rpow_add hRp,←Real.rpow_add hRp]
        congr 1
        push_cast
        ring
      _≤_ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  · calc
      _=(2*P^d*Cres)*R^(-TA) := by ring
      _≤R^σ*R^(-TA) := mul_le_mul_of_nonneg_right hAfixed (by positivity)
      _=R^(σ-TA) := by rw [←Real.rpow_add hRp]; rfl
      _≤_ := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end
end Falconer
