import Falconer.ActualParallelCanonicalPayment
import Falconer.RenUniformSubpower
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section

/-- Original integer threshold absorbs the exact real bad-mass budget
at a sufficiently large physical shell. All profile cost stays at
k(g,p), while rounding and geometric constants are paid by slack. -/
theorem actualParallelThreshold_pay
    {R σ k lossExp S K₀ A₀ : ℝ} (hR : 1≤R) (hσ : 0≤σ)
    (hK₀ : 0≤K₀) (hA₀ : 0≤A₀) (loss : ℕ) (profile : ℕ→ℕ→ℝ) (g p : ℕ)
    (hk : profile g p=k)
    (hloss : lossExp+(500*S+3)*σ+σ≤σ*(loss:ℝ))
    (hconst : 1+2*K₀*A₀^S≤R^σ) :
    ENNReal.ofReal ((1+2*K₀*A₀^S)*R^(k+lossExp+(500*S+3)*σ))≤
      (actualParallelThreshold R σ loss profile g p:ℝ≥0∞) := by
  rw [←ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ R^σ*R^(k+lossExp+(500*S+3)*σ) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = R^(σ+(k+lossExp+(500*S+3)*σ)) := (Real.rpow_add (zero_lt_one.trans_le hR) _ _).symm
    _ ≤ R^(k+σ*(loss:ℝ)) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    _ ≤ _ := by unfold actualParallelThreshold; rw [hk]; exact Nat.le_ceil _

/-- Arbitrarily large N pays any fixed dimensional constant and the
polynomial canonical annulus/descriptor list count with one R^σ. -/
theorem actual_parallel_eventual_constants {σ : ℝ} (hσ : 0<σ) (C : ℝ) :
    ∃ N₀ : ℕ,∀ N≥N₀,C≤((2:ℝ)^N)^σ ∧ (N+1:ℝ)≤((2:ℝ)^N)^σ := by
  have H := ren_subpower_depth_add (ι:=Unit) 1 1 (by decide)
  obtain ⟨ε,hε,N₁,hN₁⟩ := H σ hσ
  have Hc := ren_subpower_const (ι:=Unit) (max 1 C) (by exact zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨ε',hε',N₂,hN₂⟩ := Hc σ hσ
  refine ⟨max N₁ N₂,fun N hN=>?_⟩
  have hones (a:ℝ) (ha:0<a) : (1:ℝ)≤renDepthRadius N^(-a) := by
    rw [Real.rpow_neg (renDepthRadius_pos N).le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos (renDepthRadius_pos N) a)).mpr
      (renDepthRadius_rpow_le_one N a ha.le)
  have h₁ := (hN₁ N ((le_max_left _ _).trans hN) (fun _=>1)
    (fun _=>⟨le_rfl,hones ε hε⟩)).2
  have h₂ := (hN₂ N ((le_max_right _ _).trans hN) (fun _=>1)
    (fun _=>⟨le_rfl,hones ε' hε'⟩)).2
  have he : renDepthRadius N^(-σ)=((2:ℝ)^N)^σ := by
    unfold renDepthRadius
    rw [inv_pow,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
  rw [he] at h₁ h₂
  refine ⟨(le_max_right _ _).trans h₂,?_⟩
  simpa using h₁

/-- The actual mixed width and original threshold parameters are
enough to discharge the parallel exception in original fibre units.
The annulus estimate, with exactly the original true mass ratio,
is a Lean-proved premise from actual canonical geometry. -/
theorem canonical_parallel_exception_payment
    {R σ k lossExp S K₀ A₀ : ℝ} (hR : 1≤R) (hσ : 0≤σ)
    (hk : 0≤k) (hlossExp : 0≤lossExp) (hS : 0≤S) (hK₀ : 0≤K₀) (hA₀ : 0≤A₀)
    (loss : ℕ) (profile : ℕ→ℕ→ℝ) (g p : ℕ) (hkprofile : profile g p=k)
    (hloss : lossExp+(500*S+3)*σ+σ≤σ*(loss:ℝ))
    (hconst : 1+2*K₀*A₀^S≤R^σ)
    (J : ℕ) (hJ : (J:ℝ)≤R^σ)
    {K C A : ℝ} (hK : 0≤K) (hC : 0≤C) (hA : 0≤A)
    (hKb : K≤K₀*R^lossExp) (hCb : C≤R^σ) (hAb : A≤A₀*R^(500*σ))
    (bad : ℝ≥0∞)
    (hmarkov : (actualParallelThreshold R σ loss profile g p:ℝ≥0∞)*bad≤
      1+(J:ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*R^k)) :
    bad≤ENNReal.ofReal (R^(-σ)) :=
  actual_parallel_count_bad_power hR hσ hk hlossExp hS hK₀ hA₀ hK hC hA J hJ hKb hCb hAb _
    (actualParallelThreshold_pay hR hσ hK₀ hA₀ loss profile g p hkprofile hloss hconst) bad hmarkov

end
end Falconer
