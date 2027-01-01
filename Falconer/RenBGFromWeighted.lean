import Falconer.RenBGNormalized
import Falconer.RenHeFromBG

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators Pointwise Topology
open Classical

/-- Every positive radius L between δ^s and 1 is an exact power of δ
with exponent between 0 and s. -/
theorem renBG_radius_exponent {δ L C : ℝ} (hδ : 0<δ) (hδ1 : δ<1)
    (hL : 0<L) (hL1 : L≤1) (hLC : δ^C≤L) :
    ∃ α∈Icc (0:ℝ) C, δ^α=L := by
  let α := Real.log L/Real.log δ
  have hlogδ := Real.log_neg hδ hδ1
  have hα0 : 0≤α := div_nonneg_of_nonpos (Real.log_nonpos hL.le hL1) hlogδ.le
  have hαC : α≤C := by
    apply (div_le_iff_of_neg hlogδ).mpr
    have H := Real.log_le_log (Real.rpow_pos_of_pos hδ _) hLC
    rw [Real.log_rpow hδ] at H
    simpa [mul_comm] using H
  refine ⟨α,⟨hα0,hαC⟩,?_⟩
  rw [Real.rpow_def_of_pos hδ]
  have H : Real.log δ*α=Real.log L := by
    unfold α
    field_simp [hlogδ.ne] <;> ring
  rw [H,Real.exp_log hL]

/-- The single-scale real BG Corollary 8 follows from its corrected,
endpoint-anchored weighted Proposition 4 at exponent min(κ,1/2)/4.
Original finite density localization, endpoint normalization and genuine
homogeneous denominator clearing are fully discharged. No Fourier decay
or Li theorem is used to obtain the weighted proposition. -/
theorem renRealBGSmallSegment_of_weighted {κ : ℝ} (hκ : 0<κ)
    (hProp : renRealIntervalGrowth ((min κ (1/2))/4) 1) :
    renRealBGSmallSegment κ := by
  let κ₀ := min κ (1/2)
  have hk : 0<κ₀ := lt_min hκ (by norm_num)
  have hk1 : κ₀≤1/2 := min_le_right _ _
  have hkκ : κ₀≤κ := min_le_left _ _
  obtain ⟨j,hj,σ₀,hσ₀,H⟩ := hProp
  obtain ⟨d₁,hd₁,b₁⟩ := renLi_small_const_power (show 0<κ₀/8 by positivity) (7*(2:ℝ)^(κ₀/4))
  obtain ⟨d₂,hd₂,b₂⟩ := renLi_small_const_power (show 0<κ₀/2 by positivity) σ₀⁻¹
  obtain ⟨d₃,hd₃,b₃⟩ := renLi_small_const_power (show 0<κ₀/4 by positivity) ((2:ℝ)^j)
  let d := min (min d₁ d₂) (min d₃ (1/2))
  have hd : 0<d := lt_min (lt_min hd₁ hd₂) (lt_min hd₃ (by norm_num))
  refine ⟨j,by positivity,κ₀/4,by positivity,2*j,d,hd,?_⟩
  intro δ hδ hδd A hA hcount
  have hδ₁ : δ≤d₁ := (hδd.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ₂ : δ≤d₂ := (hδd.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ₃ : δ≤d₃ := (hδd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδhalf : δ≤1/2 := (hδd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ1 : δ<1 := by linarith
  obtain ⟨P,hPA,hsep,hcover⟩ := renLi_maximal_separated_net A hδ.le
  have hPcount : δ^(-κ₀)≤(P.card:ℝ) := by
    calc
      _ ≤ δ^(-κ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
      _ ≤ _ := hcount
      _ ≤ _ := by exact_mod_cast renBSGBallNum_le δ (A:Set ℝ) P hcover
  obtain ⟨B,u,D,hBP,hu,huv,hDlow,hD2,hunit⟩ :=
    renBG_density_normalized P hδ hδ1 hk hk1
      (fun x hx=>hA x (hPA hx)) (fun x hx y hy hne=>(hsep x hx y hy hne).le)
      hPcount (b₁ δ hδ hδ₁)
  have hD : 0<D := (Real.rpow_pos_of_pos hδ _).trans_le hDlow
  let σ := δ/D
  have hσ : 0<σ := div_pos hδ hD
  have hσb : σ≤δ^(κ₀/2) := by
    calc
      _ ≤ δ/δ^(1-κ₀/2) :=
        div_le_div_of_nonneg_left hδ.le (Real.rpow_pos_of_pos hδ _) hDlow
      _ = _ := by
        calc
          _ = δ^(1:ℝ)/δ^(1-κ₀/2) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_sub hδ]; congr 1; ring
  have hσ1 : σ≤1 := hσb.trans (Real.rpow_le_one hδ.le hδ1.le (by positivity))
  have hσsmall : σ≤σ₀ := by
    have H' := b₂ δ hδ hδ₂
    rw [Real.rpow_neg hδ.le] at H'
    exact hσb.trans ((inv_le_inv₀ hσ₀ (Real.rpow_pos_of_pos hδ _)).mp H')
  let B' := B.image (fun x=>(x-u)/D)
  let w' := fun _ : ℝ=>1/(B.card:ℝ)
  obtain ⟨hbound,hweights,htotal,hfrost⟩ := hunit
  have hzero : (0:ℝ)∈B' := mem_image.mpr ⟨u,hu,by simp⟩
  have hone : (1:ℝ)∈B' := mem_image.mpr ⟨u+D,huv,by simp [hD.ne']⟩
  have hDense := H B' w' σ hσ hσsmall hσ1 hzero hone hbound hweights htotal
    (fun c ρ hρ hρ1=>(hfrost c ρ hρ hρ1).trans
      (by linarith [Real.rpow_nonneg (show 0≤2*ρ by linarith [hσ]) (κ₀/4)]))
  have hGenerated := renScalarGenerated_scaled_interval A B (hBP.trans hPA)
    (hPA (hBP hu)) hD hσ j hj hDense
  let L := min (D^j) 1
  have hL : 0<L := lt_min (by positivity) (by norm_num)
  have hL1 : L≤1 := min_le_right _ _
  have hLD : L≤D^j := min_le_left _ _
  have hδD : δ≤D := by
    calc
      δ = δ^(1:ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ^(1-κ₀/2) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
      _ ≤ _ := hDlow
  have hLlow : δ^(j:ℝ)≤L := by
    rw [Real.rpow_natCast]
    exact le_min (pow_le_pow_left₀ hδ.le hδD _) (pow_le_one₀ hδ.le hδ1.le)
  obtain ⟨α,hα,hLα⟩ := renBG_radius_exponent hδ hδ1 hL hL1 hLlow
  refine ⟨α,hα,?_⟩
  have hpow : D^j≤(2:ℝ)^j*L := by
    unfold L
    by_cases hh : D^j≤1
    · rw [min_eq_left hh]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    · rw [min_eq_right (le_of_not_ge hh),mul_one]
      exact pow_le_pow_left₀ hD.le hD2 j
  intro x hx
  rw [hLα] at hx
  obtain ⟨a,ha,he⟩ := hGenerated x (hx.trans hLD)
  refine ⟨a,ha,he.trans ?_⟩
  rw [Real.rpow_one]
  calc
    _ ≤ ((2:ℝ)^j*L)*δ^(κ₀/2) := mul_le_mul hpow hσb hσ.le (by positivity)
    _ ≤ δ^(-(κ₀/4))*L*δ^(κ₀/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b₃ δ hδ hδ₃) hL.le) (by positivity)
    _ = δ^(α+κ₀/4) := by
      rw [←hLα,←Real.rpow_add hδ,←Real.rpow_add hδ]
      congr 1
      ring

end
end Falconer
