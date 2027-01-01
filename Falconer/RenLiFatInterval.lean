import Falconer.RenLiInverse
import Falconer.RenScalarHomogeneousGrowth

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators Pointwise
open Classical

theorem renScalarRealGood_mono_budget {δ K L a : ℝ} {X : Set ℝ}
    (h : K≤L) (ha : renScalarRealGood δ X K a) :
    renScalarRealGood δ X L a :=
  ⟨ha.1.trans h,ha.2.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

/-- True bounded-depth ring cover of a fat interval implies goodness of
every ordinary test coefficient. Perturbation, inversion and arithmetic
are applied to the same original X, with explicit polynomial loss. -/
theorem renLi_good_from_fat_interval {δ K L G B : ℝ} (S X : Set ℝ) (j : ℕ)
    (hδ : 0<δ) (hδ1 : δ≤1) (hK : 1≤K) (hL : 0<L)
    (hX : X.Nonempty) (hXb : ∀ x∈X, |x|≤K)
    (h1 : renScalarRealGood δ X K 1)
    (hS : ∀ a∈S, renScalarRealGood δ X K a)
    (hG : renScalarIterBudget 1 K j≤G) (hKG : K≤G)
    (hBG : 26*G^3≤B) (hBL : 2/L≤B)
    (hcover : ∀ w : ℝ, |w|≤L → ∃ a∈renScalarGenerated S j, |w-a|≤δ) :
    ∀ v : ℝ, |v|≤2 → renScalarRealGood δ X (renScalarNext 1 (26*B^2)) v := by
  have hG1 : 1≤G := hK.trans hKG
  have hpow : G≤G^3 := by simpa using (pow_le_pow_right₀ hG1 (by norm_num : 1≤3))
  have hGB : G≤B := hpow.trans ((by linarith : G^3≤26*G^3).trans hBG)
  have hB1 : 1≤B := hG1.trans hGB
  have hBbudget : B≤26*B^2 := by nlinarith
  have hfat (w:ℝ) (hw:|w|≤L) : renScalarRealGood δ X B w := by
    obtain ⟨a,ha,he⟩ := hcover w hw
    have hgood := renScalarRealGood_generated hδ hK hX hXb h1 S hS j a ha
    have hgoodG := renScalarRealGood_mono_budget hG hgood
    have hp := renScalarRealGood_perturb_budget hδ hδ1 hG1
      (fun x hx=>(hXb x hx).trans hKG) hgoodG
      (he.trans (le_mul_of_one_le_right hδ.le hG1))
    exact renScalarRealGood_mono_budget hBG hp
  have hh : renScalarRealGood δ X B (L/2) := hfat _ (by rw [abs_of_pos (by positivity)]; linarith)
  have hi : |(L/2)⁻¹|≤B := by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    convert hBL using 1 <;> field_simp
  have hInv := renScalarRealGood_inv hδ hB1 (show (L/2:ℝ)≠0 by positivity) hXb hh hi
  intro v hv
  let w := (L/2)*v
  have hw : |w|≤L := by
    rw [abs_mul,abs_of_pos (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hv (show 0≤L/2 by positivity)]
  have hGood := renScalarRealGood_mono_budget hBbudget (hfat w hw)
  have hXX : ∀ x∈X, |x|≤K := hXb
  have HH := (renScalarRealGood_arithmetic hδ (hB1.trans hBbudget) hX hXX
    (renScalarRealGood_mono_budget ((hKG.trans hGB).trans hBbudget) h1) hInv hGood).2.2
  have he : (L/2)⁻¹*w=v := by dsimp [w]; field_simp; ring
  rw [he] at HH
  exact HH

end
end Falconer
