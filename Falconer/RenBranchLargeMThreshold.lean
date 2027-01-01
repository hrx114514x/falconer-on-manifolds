import Mathlib.Tactic

namespace Falconer
noncomputable section
open Classical Finset

/-- For m≥2R, the actual complete block count floor(m/R) loses at
most a factor two compared with m/R. -/
theorem renBranch_floor_blocks_lower (m R : ℕ) (hR : 0 < R)
    (hm : 2*R ≤ m) :
    (m:ℝ)/(2*(R:ℝ)) ≤ ((m/R:ℕ):ℝ) := by
  have hRr : 0<(R:ℝ) := by exact_mod_cast hR
  have hmod : ((m%R:ℕ):ℝ)<(R:ℝ) := by exact_mod_cast Nat.mod_lt m hR
  have hdiv := Nat.div_add_mod m R
  have he : (R:ℝ)*((m/R:ℕ):ℝ)+((m%R:ℕ):ℝ)=(m:ℝ) := by exact_mod_cast hdiv
  have hm' : 2*(R:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  apply (div_le_iff₀ (show 0<2*(R:ℝ) by positivity)).mpr
  linarith only [he,hmod,hm']

/-- Once the structured contact count R, physical block depth T,
minimum relative interval τ and analytic cutoff N₀ are fixed,
one uniform large-depth threshold pays every rounding and small
interval condition needed by the actual original branch chain. -/
theorem renBranch_large_m_threshold (d R T N₀ : ℕ) {g₀ τ : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hT : 0 < T)
    (hg : 0 < g₀) (hτ : 0 < τ) (hτBound : τ≤g₀/(8*(d:ℝ)*(R:ℝ))) :
    ∃ m₀ : ℕ, ∀ m≥m₀,
      2*R≤m ∧
      2*(d:ℝ)<g₀/2*((m/R:ℕ):ℝ) ∧
      τ*(m:ℝ)≤(g₀/2*((m/R:ℕ):ℝ))/(2*(d:ℝ)) ∧
      (R:ℝ)≤τ*(m:ℝ) ∧
      ∀ ℓ : ℕ,τ*(m:ℝ)≤(ℓ:ℝ) → N₀≤T*ℓ/2 := by
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd
  have hRr : 0<(R:ℝ) := by exact_mod_cast hR
  have hTr : 0<(T:ℝ) := by exact_mod_cast hT
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt
    (max (max (2*(R:ℝ)) (8*(d:ℝ)*(R:ℝ)/g₀))
      (max ((R:ℝ)/τ) (2*(N₀:ℝ)/((T:ℝ)*τ))))
  refine ⟨m₀,?_⟩
  intro m hm
  have hm' : (m₀:ℝ)≤m := by exact_mod_cast hm
  have h1 : 2*(R:ℝ)≤m :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (hm₀.le.trans hm')
  have h2 : 8*(d:ℝ)*(R:ℝ)/g₀<(m:ℝ) :=
    (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hm₀).trans_le hm'
  have h3 : (R:ℝ)/τ≤m :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hm₀.le.trans hm')
  have h4 : 2*(N₀:ℝ)/((T:ℝ)*τ)≤m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hm₀.le.trans hm')
  have h1' : 2*R≤m := by exact_mod_cast h1
  have hf := renBranch_floor_blocks_lower m R hR h1'
  have hf' := (div_le_iff₀ (show 0<2*(R:ℝ) by positivity)).mp hf
  have hgain : 2*(d:ℝ)<g₀/2*((m/R:ℕ):ℝ) := by
    have H := (div_lt_iff₀ hg).mp h2
    have H' := mul_le_mul_of_nonneg_left hf' hg.le
    apply (mul_lt_mul_right (show 0<(4:ℝ)*(R:ℝ) by positivity)).mp
    nlinarith only [H,H']
  have hshort : τ*(m:ℝ)≤(g₀/2*((m/R:ℕ):ℝ))/(2*(d:ℝ)) := by
    have H := (le_div_iff₀ (show 0<8*(d:ℝ)*(R:ℝ) by positivity)).mp hτBound
    have H' := mul_le_mul_of_nonneg_right H (Nat.cast_nonneg (α:=ℝ) m)
    have H'' := mul_le_mul_of_nonneg_left hf' hg.le
    apply (le_div_iff₀ (show 0<2*(d:ℝ) by positivity)).mpr
    apply (mul_le_mul_right (show 0<4*(R:ℝ) by positivity)).mp
    nlinarith only [H',H'']
  have hRτ : (R:ℝ)≤τ*(m:ℝ) := by
    have H := (div_le_iff₀ hτ).mp h3
    linarith
  refine ⟨h1',hgain,hshort,hRτ,?_⟩
  intro ℓ hℓ
  have H := (div_le_iff₀ (show 0<(T:ℝ)*τ by positivity)).mp h4
  have H' := mul_le_mul_of_nonneg_left hℓ hTr.le
  have H'' : 2*(N₀:ℝ)≤(T:ℝ)*(ℓ:ℝ) := by linarith only [H,H']
  have Hnat : 2*N₀≤T*ℓ := by exact_mod_cast H''
  omega

end
end Falconer
