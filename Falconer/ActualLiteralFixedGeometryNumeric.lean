import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace Falconer
noncomputable section
set_option maxHeartbeats 100000

/-- One fixed small local radius places the common root in the
true phase collar, and pays the fixed high and outer separations.
The radius is selected before the original measures. -/
theorem actualLiteral_geometry_radius (d:ℕ) (sep Rloc e:ℝ)
    (hs:0 < sep) (hR:0 < Rloc) (he:0 < e) (hRl:Rloc=sep/8) :
    ∃ rShell > 0,rShell≤e/80 ∧ rShell≤e/160 ∧ rShell≤e*sep/320 ∧
      4*Real.sqrt d*rShell≤e/160 ∧ 4*Real.sqrt d*rShell≤Rloc ∧
      2*(4*Real.sqrt d*rShell)≤sep ∧ 4*Real.sqrt d*rShell≤1/2 := by
  let L:ℝ:=4*(Real.sqrt d+1)
  have hL:0 < L:=by dsimp [L];positivity
  have hLle:4*Real.sqrt d≤L:=by dsimp [L];linarith
  let u₁:ℝ := e/160
  let u₂:ℝ := e*sep/320
  let u₃:ℝ := (e/160)/L
  let u₄:ℝ := Rloc/L
  let u₅:ℝ := (1/2)/L
  have hu₁:0 < u₁ := by dsimp [u₁]; positivity
  have hu₂:0 < u₂ := by dsimp [u₂]; positivity
  have hu₃:0 < u₃ := by dsimp [u₃]; positivity
  have hu₄:0 < u₄ := by dsimp [u₄]; positivity
  have hu₅:0 < u₅ := by dsimp [u₅]; positivity
  let u := min u₁ (min u₂ (min u₃ (min u₄ u₅)))
  have hu:0 < u := lt_min hu₁ (lt_min hu₂ (lt_min hu₃ (lt_min hu₄ hu₅)))
  obtain ⟨r,hr,hru⟩ := exists_between hu
  have hru₁:r≤u₁ := hru.le.trans (min_le_left _ _)
  have hru₂:r≤u₂ := hru.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hru₃:r≤u₃ := hru.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hru₄:r≤u₄ := hru.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hru₅:r≤u₅ := hru.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hr160:r≤e/160 := hru₁
  have hrsep:r≤e*sep/320 := hru₂
  have hrL:r≤(e/160)/L := hru₃
  have hrR:r≤Rloc/L := hru₄
  have hr1:r≤(1/2)/L := hru₅
  have hD:4*Real.sqrt d*r≤L*r:=mul_le_mul_of_nonneg_right hLle hr.le
  have hD160:4*Real.sqrt d*r≤e/160:=hD.trans (by simpa only [mul_comm] using (le_div_iff₀ hL).mp hrL)
  have hDR:4*Real.sqrt d*r≤Rloc:=hD.trans (by simpa only [mul_comm] using (le_div_iff₀ hL).mp hrR)
  have hD1:4*Real.sqrt d*r≤1/2:=hD.trans (by simpa only [mul_comm] using (le_div_iff₀ hL).mp hr1)
  refine ⟨r,hr,hr160.trans (by linarith),hr160,hrsep,hD160,hDR,?_,hD1⟩
  linarith only [hRl,hDR,hs]
end
end Falconer
