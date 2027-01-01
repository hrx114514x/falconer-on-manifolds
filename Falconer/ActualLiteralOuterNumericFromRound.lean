import Falconer.ActualLiteralOuterNumericTail
namespace Falconer
noncomputable section
/-- The exact rounded global loss feeds the outer margin directly.
The class trimming loss is distinct from the recursion depth coefficient. -/
theorem actualLiteral_outer_numeric_from_round
    (d lossThreshold:ℕ) (β κ σ₀ η common err lam κclass:ℝ)
    (hσ₀:0<σ₀) (hσκ:σ₀≤κ/10) (hκ:κ≤1/1000)
    (herr:0≤err) (herrσ:err≤σ₀) (hclass:err+lam+κclass≤σ₀)
    (Nbase:ℕ)
    (Hround:∀ N≥Nbase,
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
        σ≤target-T)
    : ∃ N₀≥Nbase,∀ N≥N₀,
      let R := (2:ℝ)^N
      let q := ⌈κ*(N:ℝ)⌉₊
      let s := ⌈σ₀*(N:ℝ)⌉₊
      let σ := (s:ℝ)/N
      let M := 4*(N/q)+5
      let K := M+N/s
      let B : ℝ := 32*(d:ℝ)+lossThreshold+520
      let expensive := B*σ
      let termLoss := η+(d:ℝ)*(100*q)/N+4*σ
      let loss := (K:ℝ)*common+(M:ℝ)*expensive+((d:ℝ)/N)*(10*q)+termLoss+η
      0<N ∧ 0<s ∧ 20*s≤N ∧ σ₀≤σ ∧ σ≤1 ∧ err≤σ ∧
      (d:ℝ)/N≤σ ∧ err+lam+κclass≤σ ∧
      3*σ+4*err+σ*((32*d+lossThreshold+4:ℕ):ℝ)+loss≤β/4 ∧ 2≤R^(β/4) := by
  let sDepth : ℕ→ℕ := fun N=>⌈σ₀*(N:ℝ)⌉₊
  let loss : ℕ→ℝ := fun N =>
    let q := ⌈κ*(N:ℝ)⌉₊
    let s := sDepth N
    let σ := (s:ℝ)/N
    let M := 4*(N/q)+5
    let K := M+N/s
    let B : ℝ := 32*(d:ℝ)+lossThreshold+520
    let expensive := B*σ
    let termLoss := η+(d:ℝ)*(100*q)/N+4*σ
    (K:ℝ)*common+(M:ℝ)*expensive+((d:ℝ)/N)*(10*q)+termLoss+η
  apply actualLiteral_outer_numeric_tail d lossThreshold σ₀ κ err lam κclass β sDepth loss hσ₀ hσκ hκ herrσ hclass Nbase
  intro N hN
  obtain ⟨hNp,hq,hs,hsq,hqlo,hqhi,hσlo,hσhi,hσ1,hKpath,htwo,hbranch,hσtwo,hβtwo,hTpay,hTgtβ,hexp,hterm,hloss,hloss8,Hloss⟩ := Hround N hN
  let σ:ℝ := (sDepth N:ℝ)/N
  have hσ : 0≤σ := hσ₀.le.trans hσlo
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hMargin,_⟩ := Hloss err σ herr (herrσ.trans hσlo) hσ le_rfl
  exact ⟨hNp,hs,hσlo,hσhi,hMargin,hβtwo⟩
end
end Falconer
