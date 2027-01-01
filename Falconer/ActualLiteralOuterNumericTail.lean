import Falconer.ActualLiteralGlobalPaymentNumeric
namespace Falconer
noncomputable section

/-- The global rounded recursion packet supplies all remaining outer
numeric hypotheses after an eventual threshold for d/N. The actual
outer class trimming parameters are distinct from the inner q depth
coefficient. The true effective rounded sigma is retained. -/
theorem actualLiteral_outer_numeric_tail
    (d lossThreshold:ℕ) (σ₀ κinner err lam κclass β:ℝ) (sDepth:ℕ→ℕ) (loss:ℕ→ℝ)
    (hσ₀:0<σ₀) (hσκ:σ₀≤κinner/10) (hκ:κinner≤1/1000)
    (herr:err≤σ₀) (hclass:err+lam+κclass≤σ₀)
    (Nbase:ℕ)
    (hBase:∀ N≥Nbase,
      let R:ℝ:=(2:ℝ)^N
      let σ:ℝ:=(sDepth N:ℝ)/N
      0<N ∧ 0<sDepth N ∧ σ₀≤σ ∧ σ≤2*σ₀ ∧
      3*σ+4*err+σ*((32*d+lossThreshold+4:ℕ):ℝ)+loss N≤β/4 ∧ 2≤R^(β/4)) :
    ∃ N₀≥Nbase,∀ N≥N₀,
      let R:ℝ:=(2:ℝ)^N
      let σ:ℝ:=(sDepth N:ℝ)/N
      0<N ∧ 0<sDepth N ∧ 20*sDepth N≤N ∧ σ₀≤σ ∧ σ≤1 ∧ err≤σ ∧
      (d:ℝ)/N≤σ ∧ err+lam+κclass≤σ ∧
      3*σ+4*err+σ*((32*d+lossThreshold+4:ℕ):ℝ)+loss N≤β/4 ∧ 2≤R^(β/4) := by
  obtain ⟨Nlarge,hNlarge⟩ := exists_nat_ge ((d:ℝ)/σ₀)
  refine ⟨max Nbase Nlarge,le_max_left _ _,?_⟩
  intro N hN
  dsimp only
  obtain ⟨hNp,hsp,hσlo,hσhi,hMargin,hPayβ⟩ := hBase N (by omega)
  have hNr : 0<(N:ℝ) := by exact_mod_cast hNp
  have hNlarge' : (Nlarge:ℝ)≤N := by exact_mod_cast (show Nlarge≤N by omega)
  have hd : (d:ℝ)/N≤σ₀ := by
    apply (div_le_iff₀ hNr).mpr
    have hh := (div_le_iff₀ hσ₀).mp (hNlarge.trans hNlarge')
    linarith only [hh]
  have hσsmall : (sDepth N:ℝ)/N≤1/20 := by linarith only [hσhi,hσκ,hκ]
  have hs20 : 20*sDepth N≤N := by
    have h := (div_le_iff₀ hNr).mp hσsmall
    exact_mod_cast (show (20:ℝ)*(sDepth N:ℝ)≤N by linarith only [h])
  refine ⟨hNp,hsp,hs20,hσlo,hσsmall.trans (by norm_num),herr.trans hσlo,hd.trans hσlo,
    hclass.trans hσlo,hMargin,hPayβ⟩

/-- The early N=0 value may be made positive without altering any
positive-depth actual rounded q used by the literal proof. -/
theorem actualLiteral_total_rounded_q_eq (κ:ℝ) (hκ:0<κ) (N:ℕ) (hN:0<N) :
    max 1 ⌈κ*(N:ℝ)⌉₊ = ⌈κ*(N:ℝ)⌉₊ := by
  apply max_eq_right
  have hpos : 0<⌈κ*(N:ℝ)⌉₊ := by exact_mod_cast (show 0<(⌈κ*(N:ℝ)⌉₊:ℝ) from
    (mul_pos hκ (by exact_mod_cast hN)).trans_le (Nat.le_ceil _))
  omega
end
end Falconer
