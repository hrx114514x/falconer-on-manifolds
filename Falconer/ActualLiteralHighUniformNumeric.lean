import Falconer.ActualLiteralNamedPolyAbsorb
import Falconer.ActualBModelScalePacket
open Set
open scoped BigOperators
namespace Falconer
noncomputable section
set_option maxHeartbeats 600000

/-- Fix the stationary inverse and B integration orders before the
actual chart/coefficient constants are selected. Any effective rounded
σ between σ₀ and 2σ₀ and profile error at most σ is covered. -/
theorem actualLiteral_high_orders_fixed (n:ℕ) (σ₀ target:ℝ) (hσ₀:0<σ₀) (htarget:0≤target) :
    ∃ J j:ℕ,0<J ∧ ∀ σ err:ℝ, σ₀≤σ→σ≤2*σ₀→0≤err→err≤σ→
      let TA := target+4*σ₀
      let TB := target+4*σ₀
      let TlossB := target+14*σ₀
      ((3*(n+2)+1:ℕ):ℝ)+TlossB≤(26*σ)*(J:ℝ) ∧
      TB+4*err+σ≤TlossB ∧ target+2*σ≤TA ∧ target+2*σ≤TB ∧
      2*(n+3:ℕ)+2+4*err+TA≤32*σ*(j+1:ℕ) := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 ((((3*(n+2)+1:ℕ):ℝ)+target+14*σ₀)/(26*σ₀)))
  obtain ⟨j,hj⟩ := exists_nat_gt ((2*(n+3:ℕ)+2+target+12*σ₀)/(32*σ₀):ℝ)
  have hJp : 0<J := by
    have hh : (1:ℝ) < J := lt_of_le_of_lt (le_max_left _ _) hJ
    exact_mod_cast (show (0:ℝ)<J by linarith)
  refine ⟨J,j,hJp,?_⟩
  intro σ err hσ hσ' herr herrσ
  have HJ := (div_lt_iff₀ (by positivity : 0<26*σ₀)).mp ((le_max_right _ _).trans_lt hJ)
  have Hj := (div_lt_iff₀ (by positivity : 0<32*σ₀)).mp hj
  have hJσ := mul_le_mul_of_nonneg_right hσ (show 0≤(J:ℝ) by positivity)
  have hjσ := mul_le_mul_of_nonneg_right hσ (show 0≤((j+1:ℕ):ℝ) by positivity)
  dsimp only
  push_cast at Hj hjσ ⊢
  refine ⟨?_,by linarith,by linarith,by linarith,?_⟩
  · push_cast at HJ
    nlinarith
  · nlinarith [show 0≤σ₀ by positivity]

/-- All fixed actual high-envelope coefficients (chart, derivative,
word split, and stationary leading and residual coefficients) are
absorbed at one common sufficiently large dyadic depth. The test
level Jtest=2N+4 is also paid as a polynomial of N. No coefficient
is selected after seeing the original class. -/
theorem actualLiteral_high_numeric_eventual
    (d J:ℕ) (σ₀ c aperture Aw MB Bdiam CB d₀ Cmask side
      WordCharge LeadingCharge InverseCharge:ℝ)
    (hσ₀:0<σ₀) (hσ₀1:σ₀≤1)
    (hc:0<c) (hap:0<aperture) (hAw:1≤Aw)
    (hMB:0≤MB) (hdiam:0≤Bdiam) (hCB:0≤CB)
    (hd₀:0<d₀) (hMask:0≤Cmask) (hside:0<side)
    (hWord:0≤WordCharge) (hLead:0≤LeadingCharge) (hInv:0≤InverseCharge) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ s:ℕ,0<N→σ₀*(N:ℝ)≤s→
      let R := (2:ℝ)^N
      let Z := (2:ℝ)^s
      let Jtest := (2*(N:ℝ)+4)
      (((N+1)*((N+1)*2):ℕ):ℝ)*Cmask≤c*Z ∧
      4*c*(MB*Bdiam)*Jtest≤Z^450 ∧
      16*MB*Bdiam*d≤Z^20 ∧
      2+MB*Bdiam≤Z^470 ∧
      (16/side+3)^d≤Z ∧
      CB*(16/aperture+17)^(2*d)≤R ∧
      WordCharge≤Z ∧
      ((4*Aw*(aperture⁻¹+5))^J)≤Z ∧
      8*Aw^2*(5+2*aperture⁻¹^2)≤d₀*Z^2 ∧
      d₀≤2*R ∧ LeadingCharge≤Z ∧ InverseCharge≤Z := by
  classical
  let costs : Fin 11→ℝ := ![16*c*(MB*Bdiam),16*MB*Bdiam*d,2+MB*Bdiam,
    (16/side+3)^d,CB*(16/aperture+17)^(2*d),WordCharge,
    (4*Aw*(aperture⁻¹+5))^J,8*Aw^2*(5+2*aperture⁻¹^2)/d₀,d₀,LeadingCharge,InverseCharge]
  have hcost (i:Fin 11) : 0≤costs i := by
    fin_cases i <;> simp [costs] <;> positivity
  let K := ∑ i:Fin 11,costs i
  have hK : 0≤K := Finset.sum_nonneg (fun i _=>hcost i)
  have hcostK (i:Fin 11) : costs i≤K :=
    Finset.single_le_sum (fun i _=>hcost i) (Finset.mem_univ i)
  obtain ⟨N₁,H₁⟩ := actualLiteral_dyadic_poly_absorb (C:=2*Cmask/c) (by positivity) hσ₀ 2
  obtain ⟨N₂,H₂⟩ := actualLiteral_dyadic_poly_absorb (C:=K) hK hσ₀ 1
  refine ⟨max N₁ N₂,?_⟩
  intro N hN s hNp hs
  let R := (2:ℝ)^N
  let Z := (2:ℝ)^s
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hZ : 1≤Z := one_le_pow₀ (by norm_num)
  have hZ' : R^σ₀≤Z := by
    unfold Z
    rw [←actualDyadicSlack_eq N s hNp]
    exact Real.rpow_le_rpow_of_exponent_le hR ((le_div_iff₀ (by positivity : 0<(N:ℝ))).mpr hs)
  have hZR : R^σ₀≤R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR hσ₀1
  have hKN : K*((N:ℝ)+1)≤R^σ₀ := by simpa using H₂ N (by omega)
  have hKz : K≤Z := (le_mul_of_one_le_right hK (show 1≤(N:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans (hKN.trans hZ')
  have hKR : K≤R := (le_mul_of_one_le_right hK (show 1≤(N:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) N])).trans (hKN.trans hZR)
  have hK1 : 16*c*(MB*Bdiam)≤K := by simpa [costs] using hcostK 0
  have hK2 : 16*MB*Bdiam*d≤K := by simpa [costs] using hcostK 1
  have hK3 : 2+MB*Bdiam≤K := by simpa [costs] using hcostK 2
  have hK4 : (16/side+3)^d≤K := by simpa [costs] using hcostK 3
  have hK5 : CB*(16/aperture+17)^(2*d)≤K := by simpa [costs] using hcostK 4
  have hK6 : WordCharge≤K := by simpa [costs] using hcostK 5
  have hK7 : (4*Aw*(aperture⁻¹+5))^J≤K := by simpa [costs] using hcostK 6
  have hK8 : 8*Aw^2*(5+2*aperture⁻¹^2)/d₀≤K := by simpa [costs] using hcostK 7
  have hK9 : d₀≤K := by simpa [costs] using hcostK 8
  have hK10 : LeadingCharge≤K := by simpa [costs] using hcostK 9
  have hK11 : InverseCharge≤K := by simpa [costs] using hcostK 10
  have hpowZ (i:ℕ) (hi : 1 ≤ i) : Z≤Z^i := by
    simpa using pow_le_pow_right₀ hZ hi
  dsimp only
  refine ⟨?_,?_,(hK2.trans hKz).trans (hpowZ 20 (by norm_num)),(hK3.trans hKz).trans (hpowZ 470 (by norm_num)),
    hK4.trans hKz,hK5.trans hKR,hK6.trans hKz,hK7.trans hKz,?_,
    hK9.trans (hKR.trans (by linarith)),hK10.trans hKz,hK11.trans hKz⟩
  · have hh := H₁ N (by omega)
    have hh' := mul_le_mul_of_nonneg_right (hh.trans hZ') hc.le
    push_cast
    field_simp [hc.ne'] at hh'
    nlinarith only [hh']
  · have hh : 4*c*(MB*Bdiam)*(2*(N:ℝ)+4)≤K*((N:ℝ)+1) := by
      have h₁ := mul_le_mul_of_nonneg_right hK1 (show 0≤(N:ℝ)+1 by positivity)
      nlinarith only [h₁,mul_nonneg (show 0≤4*c*(MB*Bdiam) by positivity) (show 0≤(N:ℝ) by positivity)]
    exact (hh.trans (hKN.trans hZ')).trans (hpowZ 450 (by norm_num))
  · exact (div_le_iff₀ hd₀).mp ((hK8.trans hKz).trans (hpowZ 2 (by norm_num))) |>.trans_eq (by ring)
end
end Falconer
