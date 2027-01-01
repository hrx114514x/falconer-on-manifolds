import Falconer.RenScalarProductFourierFromLi
import Falconer.RenScalarGeneratedUnitRough
import Falconer.RenScalarRectHomogeneous

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000

/-- Arbitrarily precise original weighted scalar interval growth,
in the exact homogeneous Proposition 4 interface used by Ren §3.3.
The only deep input is the independently stated real Li theorem;
the Fourier, interval-generation, and residual precision steps are
deduced rather than assumed. -/
theorem renRealIntervalGrowth_of_realLi {α p : ℝ}
    (hα : 0<α) (hp : 0<p)
    (hLi : ∀ κ σ : ℝ, 0<κ → 0<σ → σ<1 → renRealLiSumProduct κ σ) :
    renRealIntervalGrowth α p := by
  have hC₀ : 2≤2*(2:ℝ)^α := by
    have H := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hα.le
    linarith
  have hFourier := renRealProductFourierDecay_of_realLi hα hC₀ hLi
  obtain ⟨j,Hj⟩ := renRealGenerated_unit_rough hα hFourier
  obtain ⟨n,hn⟩ := exists_nat_ge (16*p+1)
  let q:=((n+1:ℕ):ℝ)/16
  have hq : 0<q-p := by dsimp [q]; push_cast; linarith
  let j' := j+2*n
  let s:=renScalarRectSize j'
  have hs : 0<s := renScalarRectSize_pos j'
  have H : ∀ᶠ R : ℝ in atTop,
      ∀ (B : Finset ℝ) (w : ℝ→ℝ),
      0∈B → 1∈B → (∀ y∈B,0≤y ∧ y≤1) → (∀ y∈B,0≤w y) →
      (∑ y∈B,w y)=1 →
      (∀ c ρ, R⁻¹≤ρ → ρ≤1 → renSliceScalarMass B w c ρ≤2*(2*ρ)^α) →
      ∀ t : ℝ, |t|≤1 →
        ∃ a∈renScalarGenerated (B : Set ℝ) j', |t-a|≤R^(-p) := by
    filter_upwards [Hj,eventually_ge_atTop (1:ℝ),
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).eventually_ge_atTop 4,
      (tendsto_rpow_atTop hq).eventually_ge_atTop ((5:ℝ)^(n+1))]
      with R HR hR hRfour hRcost
    intro B w hzero hone hB hw ht hf t htarg
    have hR0 : 0<R := by linarith
    let σ:=R^(-1/16:ℝ)
    have hσ : 0<σ := Real.rpow_pos_of_pos hR0 _
    have hσ4 : σ≤1/4 := by
      unfold σ
      rw [show (-1/16:ℝ)=-(1/16) by norm_num,Real.rpow_neg hR0.le,←one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hRfour
    have hOne : (1:ℝ)∈renScalarGenerated (B : Set ℝ) j :=
      renScalarGenerated_mono_stage _ (Nat.zero_le _) hone
    have Hbase : ∀ u : ℝ, |u|≤1 → ∃ a∈renScalarGenerated (B : Set ℝ) j, |u-a|≤1*σ := by
      intro u hu
      simpa only [one_mul] using HR B w hzero hone hB hw ht hf u hu
    obtain ⟨a,ha,he⟩ := renScalarGenerated_refine_interval (B : Set ℝ) j
      (L:=1) (by norm_num) hσ hσ4 hOne Hbase n t (by simpa using htarg)
    refine ⟨a,ha,he.trans ?_⟩
    simp only [one_pow,one_mul]
    have hσpow : σ^(n+1)=R^(-q) := by
      unfold σ q
      rw [←Real.rpow_mul_natCast hR0.le]
      congr 1
      ring
    rw [mul_pow,hσpow]
    calc
      _ ≤ R^(q-p)*R^(-q) := mul_le_mul_of_nonneg_right hRcost (by positivity)
      _ = _ := by rw [←Real.rpow_add hR0]; congr 1; ring
  obtain ⟨R₀,HR₀⟩ := Filter.eventually_atTop.mp H
  let S:=max 1 R₀
  let σ₀:=S⁻¹
  have hS : 0<S := (zero_lt_one : (0:ℝ)<1).trans_le (le_max_left _ _)
  have hσ₀ : 0<σ₀ := inv_pos.mpr hS
  refine ⟨s,hs,σ₀,hσ₀,?_⟩
  intro B w σ hσ hσσ₀ hσ1 hzero hone hB hw ht hf t ht0 ht1
  let R:=σ⁻¹
  have hR : 0<R := inv_pos.mpr hσ
  have hR₀ : R₀≤R := by
    have H' := inv_anti₀ hσ hσσ₀
    change σ₀⁻¹≤R at H'
    rw [show σ₀⁻¹=S by exact inv_inv _] at H'
    exact (le_max_right _ _).trans H'
  have hfin : ∀ c ρ,R⁻¹≤ρ → ρ≤1 → renSliceScalarMass B w c ρ≤2*(2*ρ)^α := by
    intro c ρ hρ hρ1
    rw [show R⁻¹=σ by exact inv_inv _] at hρ
    exact hf c ρ hρ hρ1
  obtain ⟨a,ha,herr⟩ := HR₀ R hR₀ B w hzero hone hB hw ht hfin t (by rwa [abs_of_nonneg ht0])
  obtain ⟨f,g,hfg,hEq⟩ := renScalarGenerated_homogeneous B hzero hone j' a ha
  refine ⟨f,g,hfg,?_⟩
  rw [←hEq]
  apply herr.trans_eq
  unfold R
  rw [Real.inv_rpow hσ.le,Real.rpow_neg hσ.le,inv_inv]

end
end Falconer
