import Falconer.RenWeakCVSingleScaleActual

namespace Falconer
noncomputable section
open Filter Set MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical
variable {d m : ℕ}

/-- The normalized primal gain exponent is independent of the fixed
tube count, point count and plate-profile constants. -/
theorem renBushGraph_singleScale_weak_fixed_constants
    (hd : 0  <  d) (hm : 2  ≤  m) (hmd : m ≤ d) (hdim : m-1  ≤  Module.finrank ℝ (RenKakeyaSpace d))
    (C κ s : ℝ) (hC : 0  ≤  C) (hκ : 0  <  κ) (hκ1 : κ  ≤  1)
    (hs : 0  ≤  s) (hs' : s  <  (m:ℝ)-1) :
    ∃ ε > (0:ℝ), ε  <  1/4 ∧ ∀ cT CP A : ℝ, 0 < cT → 0 < CP → 1 ≤ A → ∃ R₀ : ℝ,
      ∀ N : ℕ, R₀  ≤  (2:ℝ)^N →
        let R := (2:ℝ)^N
        let δ := R⁻¹
        ∀ (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
          (G : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (o : Fin d → ℝ),
          P.Nonempty → S.Nonempty →
          (∀ p ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ p‖  ≤  1) →
          (∀ t ∈ S, t.canonical) → (∀ t ∈ S, ∀ j, |t.sl δ j|  ≤  2) →
          (∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
            t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) →
          (∀ t ∈ S, R^(1-ε)  ≤  ((RenGraphNetTube.tubeAssigned P G t).card:ℝ)) →
          cT*R^(2*s-ε)  ≤  (S.card:ℝ) →
          (P.card:ℝ)  ≤  CP*R^(s+1+ε) →
          (∀ p ∈ P, ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
            ∀ w : ℝ, δ ≤ w → w ≤ 1 →
            ((renPlateTubeBand S (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
              (fun t => t.physicalAxis (renBushStdFrame d) δ)
              ((⌈2*(d:ℝ)*C⌉₊:ℝ)*δ) Vᗮ.orthogonalProjection
              (renBushPhysicalCenter (renBushStdFrame d) o δ p) w).card:ℝ)  ≤
                A*δ^(-ε)*(S.card:ℝ)*w^κ) → False := by
  obtain ⟨ε₀,hε₀,he₀,R₀,hPrimal⟩ := renBushGraph_singleScale_weak hd hm hmd hdim C κ s 1 1 1
    hC hκ hκ1 hs hs' (by norm_num) (by norm_num) (by norm_num)
  let ε := ε₀/2
  have hε : 0 < ε := by positivity
  refine ⟨ε,hε,by unfold ε; linarith,?_⟩
  intro cT CP A hcT hCP hA
  obtain ⟨R₁,hR₁⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hε).eventually_ge_atTop
    (max cT⁻¹ (max CP A)))
  refine ⟨max R₀ (max 1 R₁),?_⟩
  intro N hN
  dsimp only
  let R := (2:ℝ)^N
  let δ := R⁻¹
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := by linarith
  have hδ : 0 < δ := by positivity
  have hRP := hR₁ R ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hsT : cT⁻¹ ≤ R^ε := (le_max_left _ _).trans hRP
  have hsP : CP ≤ R^ε := (le_max_left _ _).trans ((le_max_right _ _).trans hRP)
  have hsA : A ≤ R^ε := (le_max_right _ _).trans ((le_max_right _ _).trans hRP)
  intro P S G o hP hS hp hc hslope hhit hdegree hSbound hPbound hplate
  apply hPrimal N ((le_max_left _ _).trans hN) P S G o hP hS hp hc hslope hhit
  · intro t ht
    exact (Real.rpow_le_rpow_of_exponent_le hR (by unfold ε; linarith)).trans (hdegree t ht)
  · rw [one_mul]
    calc
      _ = R^(-ε)*R^(2*s-ε) := by rw [←Real.rpow_add hR0]; congr 1; unfold ε; ring
      _ ≤ cT*R^(2*s-ε) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_neg hR0.le]
        simpa using inv_anti₀ (inv_pos.mpr hcT) hsT
      _ ≤ _ := hSbound
  · rw [one_mul]
    calc
      _ ≤ R^ε*R^(s+1+ε) := hPbound.trans (mul_le_mul_of_nonneg_right hsP (by positivity))
      _ = _ := by rw [←Real.rpow_add hR0]; congr 1; unfold ε; ring
  · intro p hp W hW w hw hw1
    apply (hplate p hp W hW w hw hw1).trans
    rw [one_mul]
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)) (Real.rpow_nonneg (hδ.le.trans hw) _)
    calc
      _ ≤ R^ε*δ^(-ε) := mul_le_mul_of_nonneg_right hsA (by positivity)
      _ = δ^(-ε₀) := by
        have he : R^ε=δ^(-ε) := by unfold δ; rw [Real.inv_rpow hR0.le,Real.rpow_neg hR0.le,inv_inv]
        rw [he,←Real.rpow_add hδ]; congr 1; unfold ε; ring

end
end Falconer
