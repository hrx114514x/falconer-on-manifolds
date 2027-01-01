import Falconer.ActualLiteralRoundedNumeric
import Falconer.ActualBModelScalePacket
namespace Falconer
noncomputable section

/-- Fix the common and expensive losses before every geometric coefficient.
The actual rounded depth controls each high, direct, near, far and suffix
loss, while the frequently repeated low branch consumes only common/2
twice. The outer profile allowance is reserved separately. -/
theorem actualLiteral_global_payment_numeric (d lossThreshold : ℕ) {β : ℝ}
    (hd : 1≤d) (hβ : 0<β) :
    ∃ κ:ℝ, 0<κ ∧ ∃ σ₀:ℝ, 0<σ₀ ∧ ∃ η:ℝ, 0<η ∧ ∃ common:ℝ, 0<common ∧
    σ₀≤κ/10 ∧ κ≤1/1000 ∧
    ∃ N₀:ℕ,∀ N≥N₀,
      let R := (2:ℝ)^N
      let q := ⌈κ*(N:ℝ)⌉₊
      let s := ⌈σ₀*(N:ℝ)⌉₊
      let σ := (s:ℝ)/N
      let M := 4*(N/q)+5
      let K := M+N/s
      let B : ℝ := 32*(d:ℝ)+lossThreshold+520
      let expensive := B*σ
      let T := β+η+1
      let target := T+1
      let termLoss := η+(d:ℝ)*(100*q)/N+4*σ
      let loss := (K:ℝ)*common+(M:ℝ)*expensive+((d:ℝ)/N)*(10*q)+termLoss+η
      0<N ∧ 0<q ∧ 0<s ∧ s≤q ∧ κ*(N:ℝ)≤q ∧ (q:ℝ)≤κ*N+1 ∧
      σ₀≤σ ∧ σ≤2*σ₀ ∧ σ≤1 ∧
      (K:ℝ)≤R^η ∧ 2≤R^η ∧ 2≤R^(common/2) ∧ 2≤R^σ ∧
      2≤R^(β/4) ∧ η≤T ∧ 3*β/4≤target ∧
      0≤expensive ∧ 0≤termLoss ∧ 0≤loss ∧ loss≤β/8 ∧
      ∀ err e:ℝ, 0≤err→err≤σ→0≤e→e≤σ →
        let lossH := 4*err+σ*((32*d+lossThreshold+5:ℕ):ℝ)
        let lossD := 4*err+σ*((32*d+lossThreshold+3:ℕ):ℝ)
        let lossF := 4*err+2*σ
        let lossSuffix := 507*σ
        (common/2)+(common/2)≤common ∧
        0≤lossH ∧ lossH+common/2≤common+expensive ∧
        0≤lossD ∧ lossD≤common+expensive ∧
        4*err+σ+common/2≤common+expensive ∧
        0≤lossF ∧ lossF+common/2≤common+expensive ∧
        0≤lossSuffix ∧ lossSuffix≤common+expensive ∧
        2*err+504*σ≤506*σ ∧
        3*e+4*err+σ*((32*d+lossThreshold+4:ℕ):ℝ)+loss≤β/4 ∧
        σ≤target-T := by
  let B : ℝ := 32*(d:ℝ)+lossThreshold+520
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨κ,hκ,σ₀,hσ₀,η,hη,common,hcommon,hσκ,hκmax,N₁,H₁⟩ :=
    actualLiteral_rounded_numeric d (β:=β/2) (B:=B) (by positivity) hB
  obtain ⟨N₂,H₂⟩ := actualLiteral_dyadic_poly_absorb (C:=2) (by norm_num) (show 0<common/2 by positivity) 0
  obtain ⟨N₃,H₃⟩ := actualLiteral_dyadic_poly_absorb (C:=2) (by norm_num) (show 0<β/4 by positivity) 0
  refine ⟨κ,hκ,σ₀,hσ₀,η,hη,common,hcommon,hσκ,hκmax,max N₁ (max N₂ N₃),?_⟩
  intro N hN
  dsimp only
  let R := (2:ℝ)^N
  let q := ⌈κ*(N:ℝ)⌉₊
  let s := ⌈σ₀*(N:ℝ)⌉₊
  let σ := (s:ℝ)/N
  let M := 4*(N/q)+5
  let K := M+N/s
  let expensive := B*σ
  let T := β+η+1
  let target := T+1
  let termLoss := η+(d:ℝ)*(100*q)/N+4*σ
  let loss := (K:ℝ)*common+(M:ℝ)*expensive+((d:ℝ)/N)*(10*q)+termLoss+η
  obtain ⟨hNp,hqp,hsp,hsq,hqlo,hqhi,hσlo,hσhi,hK,htwo,hBudget⟩ := H₁ N (by omega)
  have hσp : 0<σ := hσ₀.trans_le hσlo
  have hσ1 : σ≤1 := by linarith
  have hcom2 : 2≤R^(common/2) := by simpa [R] using H₂ N (by omega)
  have hβ2 : 2≤R^(β/4) := by simpa [R] using H₃ N (by omega)
  have hσ2 : 2≤R^σ := by
    change 2≤((2:ℝ)^N)^((s:ℝ)/N)
    rw [actualDyadicSlack_eq N s hNp]
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤s by omega)
  have hExp : 0≤expensive := mul_nonneg hB hσp.le
  have hTerm : 0≤termLoss := by dsimp [termLoss]; positivity
  have hLoss : 0≤loss := by dsimp [loss]; positivity
  have hBudget' : loss≤β/8 := by
    change (K:ℝ)*common+(M:ℝ)*(B*σ)+((d:ℝ)/N)*(10*q)+
      (η+(d:ℝ)*(100*q)/N+4*σ)+η≤β/8
    linarith only [hBudget]
  have hBpay : expensive≤β/8 := by
    have hM : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by dsimp [M]; omega)
    have hMx : expensive≤(M:ℝ)*expensive := le_mul_of_one_le_left hExp hM
    have hO : 0≤(K:ℝ)*common+((d:ℝ)/N)*(10*q)+termLoss+η := by positivity
    change (K:ℝ)*common+(M:ℝ)*expensive+((d:ℝ)/N)*(10*q)+termLoss+η≤β/8 at hBudget'
    linarith only [hO,hMx,hBudget']
  refine ⟨hNp,hqp,hsp,hsq,hqlo,hqhi,hσlo,hσhi,hσ1,hK,htwo,hcom2,hσ2,hβ2,
    by linarith,by linarith,hExp,hTerm,hLoss,hBudget',?_⟩
  intro err e herr herrσ he heσ
  have hpay : (32*(d:ℝ)+lossThreshold+520)*σ=expensive := rfl
  have hA : 0≤(d:ℝ)*σ := mul_nonneg (Nat.cast_nonneg _) hσp.le
  have hL : 0≤(lossThreshold:ℝ)*σ := mul_nonneg (Nat.cast_nonneg _) hσp.le
  push_cast
  refine ⟨by linarith,by positivity,?_,by positivity,?_,?_,by positivity,?_,by positivity,?_,?_,?_,?_⟩
  · nlinarith only [hpay,hcommon,herrσ,hσp]
  · nlinarith only [hpay,hcommon,herrσ,hσp]
  · nlinarith only [hpay,hcommon,herrσ,hσp,hA,hL]
  · nlinarith only [hpay,hcommon,herrσ,hσp,hA,hL]
  · nlinarith only [hpay,hcommon,hσp,hA,hL]
  · linarith
  · have hOuter : 3*e+4*err+σ*(32*(d:ℝ)+lossThreshold+4)+loss≤β/4 := by
      nlinarith only [hpay,hBpay,hBudget',herrσ,heσ,hσp]
    unfold loss expensive B termLoss M K at hOuter
    push_cast at hOuter
    simpa [M,Nat.cast_add,Nat.cast_mul] using hOuter
  · linarith
/-- Actual Markov parallel threshold in the original sphere fibre,
and the matching literal projection profile. Both use the rounded
effective σ and the exact same original error. -/
theorem actualLiteral_projection_parallel_numeric
    (d lossThreshold : ℕ) (hLoss : 250*d+6≤lossThreshold)
    {R σ err : ℝ} (hR : 1≤R) (hσ : 0≤σ) (herr : 0≤err) (herrσ : err≤σ) :
    2*err+(500*((d:ℝ)/2)+4)*σ≤σ*lossThreshold ∧
    ∀ A:ℝ, R^(A+2*err+504*σ)≤R^(A+506*σ) := by
  have hL : (250:ℝ)*d+6≤lossThreshold := by exact_mod_cast hLoss
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hL hσ,herrσ]
  · intro A
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
end
end Falconer
