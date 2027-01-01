import Falconer.RenWeakCVSingleScale
import Falconer.RenWeakCVGraphBoundActual

namespace Falconer
noncomputable section
open Filter Set MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical
variable {d m : ℕ}

theorem renBushGraph_singleScale_weak
    (hd : 0  <  d) (hm : 2  ≤  m) (hmd : m ≤ d) (hdim : m-1  ≤  Module.finrank ℝ (RenKakeyaSpace d))
    (C κ s cT CP A : ℝ) (hC : 0  ≤  C) (hκ : 0  <  κ) (hκ1 : κ  ≤  1)
    (hs : 0  ≤  s) (hs' : s  <  (m:ℝ)-1)
    (hcT : 0  <  cT) (hCP : 0  <  CP) (hA : 1  ≤  A) :
    ∃ ε > (0:ℝ), ε  <  1/4 ∧ ∃ R₀ : ℝ,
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
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ)-1 := by linarith
  have hg : 0 < renFurstGap m s := by
    unfold renFurstGap
    rw [sub_pos,div_lt_iff₀ hm0]
    nlinarith
  let η := renFurstGap m s/2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : η < renFurstGap m s := by dsimp [η]; linarith
  have hW : 1 ≤ 2*(d:ℝ)*(C+1) := by
    have H : (1:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_nonneg (zero_le_one.trans H) hC]
  obtain ⟨K,hK,hWeak⟩ := renWeakCVGraphBound_exists d m hm hmd hW hη
  exact renBushGraph_singleScale_weak_conditional hd hm hdim C κ s cT CP A K η hC hκ hκ1 hs hs' hcT hCP hA hK.le hη hηsmall hWeak

end
end Falconer
