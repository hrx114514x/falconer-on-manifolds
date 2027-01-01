import Falconer.RenScalarHomogeneousGrowth

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

/-- Quantitative real-only reduction of the original coefficient law
to bounded ring expressions dense on a subinterval. The only missing
analytic input is precisely `renRealIntervalGrowth`, the stated finite
weighted real Proposition 4. The auxiliary exponent μ pays the actual
coordinate-size factor in the original scalar perturbation. -/
theorem renSliceScalar_interval_from_real_growth
    {α μ τ C₀ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) (hτ : 0 < τ) (hC₀ : 0 < C₀)
    (hProp : renRealIntervalGrowth α (2*(1+μ))) :
    ∃ e : ℝ, 0 < e ∧ ∃ j : ℕ, ∀ᶠ R : ℝ in atTop,
      ∀ (A : Finset ℝ) (w : ℝ → ℝ),
        (∀ x∈A,0 ≤ w x) → (∑ x∈A,w x)=1 →
        (∀ x∈A, |x| ≤ R^e) →
        (∀ c r, R⁻¹ ≤ r → r ≤ 1 → renSliceScalarMass A w c r  ≤  C₀*R^e*r^(2*α)) →
        ∀ v : ℝ, |v| ≤ R^(-τ) →
          ∃ a∈renScalarGenerated (↑A : Set ℝ) j, |v-a| *R^μ ≤ R⁻¹ := by
  let p := 2*(1+μ)
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨s,hs,σ₀,hσ₀,hDense⟩ := hProp
  let γ := min (1/2:ℝ) (τ/(s:ℝ))
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγh : γ ≤ 1/2 := min_le_left _ _
  have hγ1 : γ < 1 := by linarith
  have hγs : γ*(s:ℝ) ≤ τ := (le_div_iff₀ hsR).mp (min_le_right _ _)
  let e := α*γ/4
  have he : 0 < e := by dsimp [e]; positivity
  have hθ : 0 < α*γ-2*e := by dsimp [e]; nlinarith [mul_pos hα hγ]
  refine ⟨e,he,2*s,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop hθ).eventually_ge_atTop (24*C₀),
    (tendsto_rpow_atTop (show 0 < 1-γ by linarith)).eventually_ge_atTop σ₀⁻¹]
    with R hR hbig hbig₂
  intro A w hw ht hA hF v hv
  have hR0 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  let δ := R⁻¹
  let L := R^e
  let C := C₀*R^e
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1/4 := by dsimp [δ]; rw [← one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR
  have hL : 0 < L := by dsimp [L]; positivity
  have hL1 : 1 ≤ L := Real.one_le_rpow hR1 he.le
  have hC : 0 < C := by dsimp [C]; positivity
  have hden : 0 < 4*C*(4*L+2) := by positivity
  have hLden : 4*C*(4*L+2)  ≤  24*C₀*R^(2*e) := by
    calc
      _  ≤  4*C*(6*L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by dsimp [C,L]; rw [show 2*e=e+e by ring,Real.rpow_add hR0]; ring
  have hden' : 4*C*(4*L+2)  ≤  R^(α*γ) := by
    calc
      _  ≤  _ := hLden
      _  ≤  R^(α*γ-2*e)*R^(2*e) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = _ := by rw [← Real.rpow_add hR0]; congr 1; ring
  have hlow : R^(-α*γ) ≤ 1/(4*C*(4*L+2)) := by
    rw [show -α*γ=-(α*γ) by ring,Real.rpow_neg hR0.le,←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hden hden'
  have hδpow : δ^α=R^(-α) := by
    dsimp [δ]
    rw [←Real.rpow_neg_one R,←Real.rpow_mul hR0.le]
    congr 1
    ring
  have hsmall : δ^α < 1/(4*C*(4*L+2)) := by
    rw [hδpow]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < R)
      (by nlinarith [mul_pos hα (show 0 < 1-γ by linarith)] : -α <  -α*γ)).trans_le hlow
  obtain ⟨B,u,D,M,hB,hu,hvB,hδD,hD1,hM,hDpow,hunit⟩ :=
    renSliceScalar_unit_localized A w hw ht hδ hδ1 hα hC hL.le hA hF hsmall
  obtain ⟨hzero,hOne,hbound,hweights,htotal,hfrost⟩ := hunit
  have hD : 0 < D := hδ.trans hδD
  have hDlower : R^(-γ) ≤ D := by
    have hh : (R^(-γ))^α ≤ D^α := by
      rw [←Real.rpow_mul hR0.le,show -γ*α= -α*γ by ring]
      exact hlow.trans hDpow
    apply le_of_not_gt
    intro hn
    exact (not_lt_of_ge hh) (Real.rpow_lt_rpow hD.le hn hα)
  let σ := δ/D
  have hσ : 0 < σ := div_pos hδ hD
  have hσ1 : σ ≤ 1 := (div_le_one hD).mpr hδD.le
  have hσpow : σ ≤ R^(-1+γ) := by
    calc
      _  ≤  δ/(R^(-γ)) := div_le_div_of_nonneg_left hδ.le (by positivity) hDlower
      _ = _ := by dsimp [δ]; rw [←Real.rpow_neg_one R,←Real.rpow_sub hR0]; congr 1; ring
  have hσsmall : σ ≤ σ₀ := by
    apply hσpow.trans
    rw [show -1+γ=-(1-γ) by ring,Real.rpow_neg hR0.le]
    exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hR0 _)).mpr
      (by have H := mul_le_mul_of_nonneg_right hbig₂ hσ₀.le
          rw [inv_mul_cancel₀ hσ₀.ne'] at H
          simpa [mul_comm] using H)
  have hDs : R^(-τ) ≤ D^s := by
    calc
      _  ≤  R^(-γ*(s:ℝ)) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      _ = (R^(-γ))^s := by rw [←Real.rpow_mul_natCast hR0.le]
      _  ≤  _ := pow_le_pow_left₀ (by positivity) hDlower _
  have hDense' := hDense (B.image (fun x => (x-u)/D)) (fun y => w (u+D*y)/M)
    σ hσ hσsmall hσ1 hzero hOne hbound hweights htotal hfrost
  obtain ⟨a,ha,herr⟩ := renScalarGenerated_scaled_interval A B hB (hB hu) hD hσ s hs hDense' v (hv.trans hDs)
  refine ⟨a,ha,?_⟩
  have hpow : D^s ≤ 1 := pow_le_one₀ hD.le (hD1.trans (by norm_num))
  calc
    _  ≤  D^s*σ^p*R^μ := mul_le_mul_of_nonneg_right herr (by positivity)
    _  ≤  1*(R^(-1+γ))^p*R^μ := by
      gcongr
    _ = R^((-1+γ)*p+μ) := by rw [one_mul,←Real.rpow_mul hR0.le,←Real.rpow_add hR0]
    _  ≤  R^(-1:ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hR1
      dsimp [p]
      nlinarith [mul_nonneg (sub_nonneg.mpr hγh) (show 0 ≤ 1+μ by linarith)]
    _ = _ := Real.rpow_neg_one _

end
end Falconer
