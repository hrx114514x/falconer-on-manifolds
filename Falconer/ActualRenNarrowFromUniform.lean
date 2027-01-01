import Falconer.ActualAffineLocalACRadius

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "V" => RenGraphSampleSpace d

/-- A negative tube width cannot contain an actual nonempty
positive-degree incidence graph. This lets the radial input quantify
over every real fixed width without an extraneous sign premise. -/
theorem renGraphDualNiceLowerAt_negative_width
    (basis : OrthonormalBasis (Fin d) ℝ V) (N M : ℕ)
    (q t κ ε B C : ℝ) (hC : C < 0) :
    renGraphDualNiceLowerAt basis N M q t κ ε B C := by
  dsimp only [renGraphDualNiceLowerAt]
  intro o P S F D hP hD hbound hcanon hhit hpoint hPq hPκ
  exfalso
  obtain ⟨p,hp⟩ := hP
  have hh := hhit p hp
  have hF : (F p).Nonempty := Finset.card_pos.mp (by rw [hh.2.1]; exact hD)
  obtain ⟨u,hu⟩ := hF
  have hi := hh.2.2 u hu u.chart
  exact (not_le_of_gt (mul_neg_of_neg_of_pos hC (renDepthRadius_pos N))) ((abs_nonneg _).trans hi)

/-- Unconditional actual radial narrow Ren input for the genuine
even and odd dimensions of the intrinsic Falconer local theorem.
In odd dimension the actual positive plate exponent is selected
from the given diffuse angular band; no noninteger fallback is needed.
Every gain exponent is selected independently of the eventual fixed
tube width, as required by the original narrow interface. -/
theorem actualRenNarrowInput_from_uniform
    (hd : 2 ≤ d) (basis : OrthonormalBasis (Fin d) ℝ V)
    (hUniform : ∀ (k:ℕ), k+2≤d → ∀ q t κ:ℝ, 0<q → q<(k:ℝ)+1 → max q (k:ℝ)<t → t≤d → 0<κ →
      ∃ ε:ℝ, 0<ε ∧ ∀ B C:ℝ, 0≤B → 0≤C → ∃ N₀:ℕ,∀ N≥N₀,renGraphDualNiceLowerAt basis N (k+1) q t κ ε B C) :
    ActualRenNarrowInput basis := by
  unfold ActualRenNarrowInput
  intro s t hs hsUpper ht hts
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have ht0 : 0 ≤ t := by linarith only [hdR,ht]
  have htd : t ≤ (d:ℝ) := by linarith only [hdR,hsUpper,hts]
  constructor
  · intro hEven q hqlo hqhi
    let k := d/2-1
    obtain ⟨a,ha⟩ := hEven
    have hkEq : k+1=d/2 := by unfold k; omega
    have hkd : k+2 ≤ d := by unfold k; omega
    have hde : d=2*(k+1) := by unfold k; omega
    have hdeR : (d:ℝ)=2*((k:ℝ)+1) := by exact_mod_cast hde
    have hqklo : (k:ℝ) < q := by linarith only [hdeR,hs,hqlo]
    have hqkhi : q < (k:ℝ)+1 := by
      have hh : ((d/2:ℕ):ℝ)=(k:ℝ)+1 := by rw [←hkEq]; push_cast; rfl
      linarith only [hh,hqhi]
    have hq : 0 < q := (Nat.cast_nonneg k).trans_lt hqklo
    have hqt : q < t := by linarith only [hdeR,hqkhi,ht]
    have hkt : (k:ℝ) < t := by linarith only [hdeR,ht]
    have htk : max q (k:ℝ) < t := max_lt_iff.mpr ⟨hqt,hkt⟩
    let κ := q-(k:ℝ)
    have hκ : 0 < κ := sub_pos.mpr hqklo
    obtain ⟨ε,hε,H⟩ := hUniform k hkd q t κ hq hqkhi htk htd hκ
    refine ⟨t,ε,ht0,le_rfl,hε,?_⟩
    intro M
    by_cases hM : 0 ≤ M
    · obtain ⟨ND,hND⟩ := H 1 M (by norm_num) hM
      refine ⟨ND,?_⟩
      intro n hn
      have hh := hND n hn
      rw [hkEq] at hh
      exact hh
    · exact ⟨0,fun n _=>renGraphDualNiceLowerAt_negative_width basis n (d/2) q t (q-((d/2-1:ℕ):ℝ)) ε 1 M (lt_of_not_ge hM)⟩
  · intro hOdd omegaVal b hω hω1 hb q hqlo hqhi
    have hmod : d%2=1 := by
      by_cases h : d%2=1
      · exact h
      · have h0 : d%2=0 := by omega
        exact (hOdd ⟨d/2,by omega⟩).elim
    let k := (d+1)/2-1
    have hkEq : k+1=(d+1)/2 := by unfold k; omega
    have hkd : k+2 ≤ d := by unfold k; omega
    have hkD : d=2*k+1 := by unfold k; omega
    have hkDR : (d:ℝ)=2*(k:ℝ)+1 := by exact_mod_cast hkD
    have hq : 0 < q := by linarith only [hdR,hs,hqlo]
    have hqkhi : q < (k:ℝ)+1 := by linarith only [hkDR,hqhi]
    have hqt : q < t := hqhi.trans_le ht
    have hkt : (k:ℝ) < t := by linarith only [hkDR,ht]
    have htk : max q (k:ℝ) < t := max_lt_iff.mpr ⟨hqt,hkt⟩
    let κ := min q (omegaVal*b)/2
    have hκ : 0 < κ := div_pos (lt_min hq (mul_pos hω hb)) (by norm_num)
    have hκq : κ ≤ q := by unfold κ; linarith only [min_le_left q (omegaVal*b),hq]
    have hκband : κ ≤ omegaVal*b := by unfold κ; linarith only [min_le_right q (omegaVal*b),mul_pos hω hb]
    obtain ⟨ε,hε,H⟩ := hUniform k hkd q t κ hq hqkhi htk htd hκ
    refine ⟨t,ε,ht0,le_rfl,hε,Or.inl ⟨κ,hκ.le,hκq,hκband,?_⟩⟩
    intro M
    by_cases hM : 0 ≤ M
    · obtain ⟨ND,hND⟩ := H 1 M (by norm_num) hM
      refine ⟨ND,?_⟩
      intro n hn
      have hh := hND n hn
      rw [hkEq] at hh
      exact hh
    · exact ⟨0,fun n _=>renGraphDualNiceLowerAt_negative_width basis n ((d+1)/2) q t κ ε 1 M (lt_of_not_ge hM)⟩

end
end Falconer
