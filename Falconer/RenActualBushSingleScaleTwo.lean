import Falconer.RenActualBushSingleScale
import Falconer.RenKakeyaPairCV

/-! Unconditional two-family canonical graph single-scale theorem. -/
open Filter Set MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace BigOperators
namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}

/-- In the two-family case (k=0, m=2) the analytic CV input is an
actual checked theorem, so no Kakeya inequality is assumed. -/
theorem renBushGraph_singleScale_two
    (hd : 0 < d)
    (C κ s cT CP A : ℝ) (hC : 0 ≤ C) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : 0 ≤ s) (hs' : s < 1)
    (hcT : 0 < cT) (hCP : 0 < CP) (hA : 1 ≤ A) :
    ∃ ε > (0:ℝ), ε < 1/4 ∧ ∃ R₀ : ℝ,
      ∀ N : ℕ, R₀ ≤ (2:ℝ)^N →
        let R := (2:ℝ)^N
        let δ := R⁻¹
        ∀ (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
          (G : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (o : Fin d → ℝ),
          P.Nonempty → S.Nonempty →
          (∀ p ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ p‖ ≤ 1) →
          (∀ t ∈ S, t.canonical) → (∀ t ∈ S, ∀ j, |t.sl δ j| ≤ 2) →
          (∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
            t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)) →
          (∀ t ∈ S, R^(1-ε) ≤ ((RenGraphNetTube.tubeAssigned P G t).card:ℝ)) →
          cT*R^(2*s-ε) ≤ (S.card:ℝ) →
          (P.card:ℝ) ≤ CP*R^(s+1+ε) →
          (∀ p ∈ P, ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = 1 →
            ∀ w : ℝ, 0 < w → w ≤ 1 →
            ((renPlateTubeBand S (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
              (fun t => t.physicalAxis (renBushStdFrame d) δ)
              ((⌈2*(d:ℝ)*C⌉₊:ℝ)*δ) Vᗮ.orthogonalProjection
              (renBushPhysicalCenter (renBushStdFrame d) o δ p) w).card:ℝ) ≤
                A*δ^(-ε)*(S.card:ℝ)*w^κ) → False := by
  let K : ℝ := 8*(4:ℝ)^d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCV : renCarberyValdimarssonBound d 2 (ENNReal.ofReal K) := by
    dsimp [K]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
    exact renCarberyValdimarsson_rescale d 2 _ (renCarberyValdimarsson_two d)
  exact renBushGraph_singleScale_CV (m:=2) hd (by norm_num) (by simp; omega)
    C κ s cT CP A K hC hκ hκ1 hs (by norm_num; exact hs') hcT hCP hA hK hCV

end
end Falconer
