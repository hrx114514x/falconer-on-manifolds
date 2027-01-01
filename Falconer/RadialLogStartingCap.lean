import Falconer.RadialStartingCap
import Falconer.RadialActualBootstrap
import Mathlib.Analysis.Normed.Module.Basic

/-! The true normalized Log cap lies near the corresponding Exp ray.
The auxiliary ray is chosen at a hit point, so arbitrary cap centers do
not require normalization, and no measurable choice of hit is needed. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

def radialLogDirection (Log : E × E → E) (x y : E) : E :=
  ‖Log (x,y)‖⁻¹ • Log (x,y)

theorem radialLogDirection_norm (Log : E × E → E) (x y : E) (h : Log (x,y) ≠ 0) :
    ‖radialLogDirection Log x y‖ = 1 := by
  unfold radialLogDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem radialLogDirection_recover (Log : E × E → E) (x y : E) :
    ‖Log (x,y)‖ • radialLogDirection Log x y = Log (x,y) := by
  by_cases h : Log (x,y) = 0
  · simp [radialLogDirection,h]
  rw [radialLogDirection,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

/-- Actual one-sided initial cap estimate from a bounded Log range and
uniform vertical Lipschitz bound of its genuine inverse Exp. -/
theorem radialLog_starting_cap
    (ν : Measure E) (Exp Log : E × E → E) (x : E) (Γ : Set E)
    (L R : ℝ≥0) (hL : 0 < L) (hR : 0 < R)
    (hExp : LipschitzOnWith L (fun v => Exp (x,v)) (closedBall 0 (R:ℝ)))
    (hLog : ∀ y ∈ Γ, Log (x,y) ≠ 0 ∧ ‖Log (x,y)‖ ≤ R ∧ Exp (x,Log (x,y)) = y)
    {K s : ℝ} (hK : 0 ≤ K)
    (hF : ∀ y r, 0 < r → ν (closedBall y r) ≤ ENNReal.ofReal (K*r^s))
    (w : E) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ν (Γ ∩ radialLogDirection Log x ⁻¹' closedBall w r) ≤
      ENNReal.ofReal (3*K*(3*(L:ℝ)*(R:ℝ))^s*r^(s-1)) := by
  classical
  let U := Γ ∩ radialLogDirection Log x ⁻¹' closedBall w r
  by_cases hU : U.Nonempty
  · obtain ⟨z,hz⟩ := hU
    let u := radialLogDirection Log x z
    have hu : ‖u‖ = 1 := radialLogDirection_norm Log x z (hLog z hz.1).1
    let γ := fun t : ℝ => Exp (x,(t*(R:ℝ)) • u)
    have hmem : ∀ t ∈ Icc (0:ℝ) 1, (t*(R:ℝ)) • u ∈ closedBall (0:E) (R:ℝ) := by
      intro t ht
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ht.1 R.coe_nonneg),hu,mul_one]
      exact (mul_le_mul_of_nonneg_right ht.2 R.coe_nonneg).trans_eq (one_mul _)
    have hγ : LipschitzOnWith (L*R) γ (Icc (0:ℝ) 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro t ht t' ht'
      calc
        _ ≤ (L:ℝ)*dist ((t*(R:ℝ)) • u) ((t'*(R:ℝ)) • u) :=
          hExp.dist_le_mul _ (hmem t ht) _ (hmem t' ht')
        _ = _ := by
          rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,hu,mul_one,
            ← sub_mul,abs_mul,abs_of_nonneg R.coe_nonneg,Real.dist_eq,NNReal.coe_mul]
          ring
    have hcover : U ⊆ {y : E | ∃ t ∈ Icc (0:ℝ) 1, dist y (γ t) ≤ (2*(L:ℝ)*(R:ℝ))*r} := by
      intro y hy
      obtain ⟨hy0,hyR,hyexp⟩ := hLog y hy.1
      let t := ‖Log (x,y)‖/(R:ℝ)
      have hRp : 0 < (R:ℝ) := by exact_mod_cast hR
      have ht : t ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg (norm_nonneg _) hRp.le,(div_le_one hRp).mpr hyR⟩
      have hts : t*(R:ℝ) = ‖Log (x,y)‖ := div_mul_cancel₀ _ hRp.ne'
      have hlogmem : Log (x,y) ∈ closedBall (0:E) (R:ℝ) := by simpa [mem_closedBall,dist_zero_right] using hyR
      have hdir : dist (radialLogDirection Log x y) u ≤ 2*r := by
        calc
          _ ≤ dist (radialLogDirection Log x y) w + dist w u := dist_triangle _ _ _
          _ ≤ r+r := add_le_add hy.2 (by rw [dist_comm]; exact hz.2)
          _ = _ := by ring
      refine ⟨t,ht,?_⟩
      calc
        _ = dist (Exp (x,Log (x,y))) (Exp (x,(t*(R:ℝ)) • u)) := by rw [hyexp]
        _ ≤ (L:ℝ)*dist (Log (x,y)) ((t*(R:ℝ)) • u) := hExp.dist_le_mul _ hlogmem _ (hmem t ht)
        _ = (L:ℝ)*(‖Log (x,y)‖*dist (radialLogDirection Log x y) u) := by
          rw [hts,dist_eq_norm]
          nth_rw 1 [← radialLogDirection_recover Log x y]
          rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
          rw [← dist_eq_norm]
        _ ≤ (L:ℝ)*((R:ℝ)*(2*r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hyR hdir dist_nonneg R.coe_nonneg) L.coe_nonneg
        _ = _ := by ring
    have hCL : 0 < 2*(L:ℝ)*(R:ℝ)+((L*R:ℝ≥0):ℝ) := by
      have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
      have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
      positivity
    have h := radialCurve_starting_cap ν γ (L*R) hγ hr hr1 hK
      (show 0 ≤ 2*(L:ℝ)*(R:ℝ) by positivity) hCL
      (fun y => hF y _ (mul_pos hCL hr)) U hcover
    apply h.trans
    rw [NNReal.coe_mul,show 2*(L:ℝ)*(R:ℝ)+(L:ℝ)*(R:ℝ) = 3*(L:ℝ)*(R:ℝ) by ring]
  · have he : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hU
    change ν U ≤ _
    simp [he]

/-- Actual two-sided starting estimate from the same Exp and Log.
Combined with the actual endpoint bootstrap, this eliminates the
separate assumed initial power cap bound. -/
theorem radialLog_original_pin_start
    (μ ν : Measure E) (Exp Log : E × E → E) (Γ : Set (E × E))
    (L R : ℝ≥0) (hL : 0 < L) (hR : 0 < R)
    (hExp : ∀ x, ((∃ y, (x,y) ∈ Γ) ∨ (∃ y, (y,x) ∈ Γ)) →
      LipschitzOnWith L (fun v => Exp (x,v)) (closedBall (0:E) (R:ℝ)))
    (hLog : ∀ p ∈ Γ,
      (Log p ≠ 0 ∧ ‖Log p‖ ≤ R ∧ Exp (p.1,Log p) = p.2) ∧
      (Log (p.2,p.1) ≠ 0 ∧ ‖Log (p.2,p.1)‖ ≤ R ∧ Exp (p.2,Log (p.2,p.1)) = p.1))
    {K s : ℝ} (hK : 0 ≤ K)
    (hFμ : ∀ y r, 0 < r → μ (closedBall y r) ≤ ENNReal.ofReal (K*r^s))
    (hFν : ∀ y r, 0 < r → ν (closedBall y r) ≤ ENNReal.ofReal (K*r^s))
    (p : (E × E) ⊕ (E × E)) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    radialOriginalPinTest μ ν (radialLogDirection Log) (radialLogDirection Log) Γ p r ≤
      ENNReal.ofReal (3*K*(3*(L:ℝ)*(R:ℝ))^s*r^(s-1)) := by
  cases p with
  | inl p =>
    obtain ⟨x,w⟩ := p
    by_cases hx : ∃ y, (x,y) ∈ Γ
    · exact radialLog_starting_cap ν Exp Log x {y | (x,y) ∈ Γ} L R hL hR (hExp x (Or.inl hx))
        (fun y hy => (hLog (x,y) hy).1) hK hFν w hr hr1
    · have he : {y | (x,y) ∈ Γ} = (∅ : Set E) := Set.not_nonempty_iff_eq_empty.mp (fun ⟨y,h⟩ => hx ⟨y,h⟩)
      simp [radialOriginalPinTest,he]
  | inr p =>
    obtain ⟨y,v⟩ := p
    by_cases hy : ∃ x, (x,y) ∈ Γ
    · exact radialLog_starting_cap μ Exp Log y {x | (x,y) ∈ Γ} L R hL hR (hExp y (Or.inr hy))
        (fun x hx => (hLog (x,y) hx).2) hK hFμ v hr hr1
    · have he : {x | (x,y) ∈ Γ} = (∅ : Set E) := Set.not_nonempty_iff_eq_empty.mp (fun ⟨x,h⟩ => hy ⟨x,h⟩)
      simp [radialOriginalPinTest,he]

end
end Falconer
