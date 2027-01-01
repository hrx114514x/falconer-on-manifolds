import Falconer.RenOriginalDualBad
import Falconer.RadialMiddleNumeric

namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
local notation "H" => RenGraphSampleSpace d

theorem ren_radial_delta_eq_depth (j k : ℕ) :
    radialMiddleDelta j k = renDepthRadius (k-j) := by
  unfold radialMiddleDelta renDepthRadius
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast, inv_pow]

set_option maxHeartbeats 1000000 in
/-- Exact middle-fibre conditional law profiles, with separate thresholds
and exponent losses, imply contradiction via the actual dyadic dual hook. -/
theorem ren_radial_normalized_bad_impossible
    (hd : 0<d) (b : OrthonormalBasis (Fin d) ℝ H)
    (μE : Measure H) [μE.IsAddHaarMeasure]
    (μP : Measure (H →L[ℝ] H)) [μP.IsAddHaarMeasure]
    {R₀ q t κ c η u ε Cwidth Cm : ℝ} (M : ℕ)
    (hR₀ : 0≤R₀) (hR₀1 : R₀<1)
    (hq : 0≤q) (ht : 0≤t) (hκ : 0≤κ) (hκq : κ≤q)
    (hc : 0≤c) (hη : η≤u) (hcu : c≤u) (hu : 0<u)
    (hε : 10*u<ε) (hWidth : 0≤Cwidth) (hCm : 0≤Cm) :
    ∃ N₀ : ℕ, ∀ j k : ℕ, N₀≤k-j →
      let δ := radialMiddleDelta j k
      renGraphDualNiceLowerAt b (k-j) M q t κ ε 1 (2*Cwidth+5) →
      ∀ (α σ : Measure H) [IsProbabilityMeasure α] [IsProbabilityMeasure σ]
        (G : Finset H) (m : ℕ),
      (m:ℝ)≤Cm*δ^(-(q+c/2)) →
      α (closedBall (0:H) R₀)ᶜ=0 →
      σ (renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^c))∩sphere (0:H) 1)ᶜ=0 →
      (∀ v r, δ≤r → r≤1 → α (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^t)) →
      (∀ v r, δ≤r → r≤1 → σ (closedBall v r)≤ENNReal.ofReal (δ^(-η)*r^q)) →
      (∀ W : Submodule ℝ H, Module.finrank ℝ W=M → ∀ r, δ≤r → r≤1 →
        σ {v | ‖Wᗮ.orthogonalProjection v‖≤r}≤ENNReal.ofReal (δ^(-η)*r^κ)) →
      False := by
  classical
  obtain ⟨N₀,hmain⟩ := ren_original_bad_small_of_dual hd b μE μP
    R₀ q t κ u ε 1 Cwidth Cm M hR₀ hR₀1 hq ht hκ hκq hu hε (by norm_num) hWidth hCm
  refine ⟨N₀,?_⟩
  intro j k hN δ hdeep α σ instα instσ G m hm hα hσ hp hcap hplane
  let N := k-j
  have hδeq : δ=renDepthRadius N := ren_radial_delta_eq_depth j k
  have hδ : 0<δ := by rw [hδeq]; exact renDepthRadius_pos _
  have hδ1 : δ≤1 := by rw [hδeq]; unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : δ^(-η) ≤ (renDepthRadius N)⁻¹^u := by
    rw [← hδeq, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hm' : (m:ℝ)≤Cm*(renDepthRadius N)⁻¹^(q+u) := by
    rw [← hδeq, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) hCm)
  have hz : σ (sphere (0:H) 1)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr inter_subset_right) hσ
  have hmass : ENNReal.ofReal (δ^u)≤ENNReal.ofReal (δ^c) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hcu)
  have hbadsub : renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^c)) ⊆
      renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^u)) := by
    intro w hw
    simp only [renBadDirections,mem_iUnion,Finset.mem_filter,Finset.mem_powerset,mem_setOf_eq] at hw ⊢
    obtain ⟨A,hA,hM⟩ := hw
    exact ⟨A,hA,hmass.trans hM⟩
  have hbadnull : σ (renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^u)))ᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr (inter_subset_left.trans hbadsub)) hσ
  have hbadone : σ (renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^u)))=1 := by
    rw [← prob_compl_eq_zero_iff (renBadDirections_measurable α G m (Cwidth*δ) (ENNReal.ofReal (δ^u)))]
    exact hbadnull
  have hpraw : ∀ r, renDepthRadius N≤r → r≤1 → ∀ B,
      renRawTest R₀ M 0 r B →
      α B ≤ ENNReal.ofReal (1*(renDepthRadius N)⁻¹^u*r^t) := by
    intro r hr hr1 B hB
    rw [← hδeq] at hr
    obtain ⟨v,hv,rfl⟩ := (by simpa [renRawTest] using hB : ∃ v∈closedBall (0:H) R₀, B=closedBall v r)
    exact (hp v r hr hr1).trans (ENNReal.ofReal_le_ofReal (by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hδ.le.trans hr) _)))
  have hsraw : ∀ tag∈({1,2}:Finset (Fin 3)), ∀ r, renDepthRadius N≤r → r≤1 → ∀ B,
      renRawTest R₀ M tag r B →
      σ B ≤ ENNReal.ofReal (1*(renDepthRadius N)⁻¹^u*r^(if tag=1 then q else κ)) := by
    intro tag ht' r hr hr1 B hB
    rw [← hδeq] at hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
    rcases ht' with rfl|rfl
    · simp only [renRawTest,if_neg (show (1:Fin 3)≠0 by decide),if_pos rfl] at hB
      obtain ⟨v,hv,rfl⟩ := hB
      simp only [if_pos rfl,one_mul]
      exact (measure_mono inter_subset_right).trans ((hcap v r hr hr1).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hδ.le.trans hr) _))))
    · simp only [renRawTest,if_neg (show (2:Fin 3)≠0 by decide),if_neg (show (2:Fin 3)≠1 by decide)] at hB
      obtain ⟨P,⟨W,hW,rfl⟩,rfl⟩ := hB
      simp only [if_neg (show (2:Fin 3)≠1 by decide),one_mul]
      have hsub : sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖≤r} ⊆ {v | ‖Wᗮ.orthogonalProjection v‖≤r} := by
        intro v hv
        show ‖Wᗮ.orthogonalProjection v‖≤r
        rw [← Submodule.norm_coe, Submodule.orthogonalProjection_orthogonal_val]
        exact hv.2
      exact (measure_mono hsub).trans ((hplane W hW r hr hr1).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hδ.le.trans hr) _))))
  have hfinal := hmain N hN hdeep α σ (by simp) (by simp) G m hm' hz hα hsraw hpraw
  rw [←hδeq,hbadone] at hfinal
  exact (not_lt_of_ge (by simpa using ENNReal.ofReal_le_ofReal (Real.rpow_le_one hδ.le hδ1 hu.le))) hfinal

end
end Falconer
