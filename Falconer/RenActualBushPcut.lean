import Falconer.RenActualBushPlateBridge
import Falconer.RenAffinePlateCut

/-! Apply the derived affine incidence band count to the true
perpendicular projection of each exact-rank greedy plane. -/
open Set Submodule Finset
open scoped RealInnerProductSpace BigOperators
namespace Falconer
noncomputable section
open Classical
variable {d m : ℕ}

theorem renBushGraphPcut_selected
    (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
    (G : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (o : Fin d → ℝ)
    {R δ C : ℝ} (N : ℕ) (hRN : R=(2:ℝ)^N) (hδeq : δ=R⁻¹) (hC : 0 ≤ C)
    (hP : P.Nonempty) (hS : S.Nonempty)
    (hbound : ∀ p ∈ P, ‖renBushPhysicalCenter (renBushStdFrame d) o δ p‖ ≤ 1)
    (hHit : ∀ p ∈ P, ∀ t ∈ S, (p,t)∈G →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (A ε κ s CP : ℝ) (hA : 1≤A) (hε : 0<ε) (hκ : 0<κ) (hκ1 : κ≤1) (hCP : 0≤CP)
    (hsmall : renFurstPlateChoice (2*(d:ℝ))*ε/κ ≤ 1)
    (hRich : (S.card:ℝ)*R^(1-ε)≤renBushInc P S (fun p t => (p,t)∈G))
    (hPsize : (P.card:ℝ)≤CP*R^(s+1+ε))
    (hPlate : ∀ p ∈ P, ∀ V : Submodule ℝ (RenKakeyaSpace d), Module.finrank ℝ V = m-1 →
      ∀ w : ℝ, 0 < w → w ≤ 1 →
      ((renPlateTubeBand S (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
        (fun t => t.physicalAxis (renBushStdFrame d) δ)
        ((⌈2*(d:ℝ)*C⌉₊:ℝ)*δ) Vᗮ.orthogonalProjection
        (renBushPhysicalCenter (renBushStdFrame d) o δ p) w).card:ℝ) ≤
          A*δ^(-ε)*(S.card:ℝ)*w^κ)
    (p : Fin d → ℤ) (hp : p ∈ P) (V : Submodule ℝ (RenKakeyaSpace d))
    (hV : Module.finrank ℝ V = m-1) :
    let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
    (((renBushPcut P S (fun p t => (p,t)∈G)).filter (fun q =>
      ∃ u ∈ V, ‖renBushPhysicalCenter (renBushStdFrame d) o δ q -
        renBushPhysicalCenter (renBushStdFrame d) o δ p-u‖ < ρ)).card:ℝ) ≤
      (renPlateAbsoluteConstant d ⌈2*(d:ℝ)*C⌉₊ A*CP*(1+ε⁻¹))*
        R^(s+1-(renFurstBushLoss (2*(d:ℝ))+1)*ε) := by
  classical
  let x := renBushPhysicalCenter (renBushStdFrame d) o δ
  let ρ := R^(-renFurstPlateChoice (2*(d:ℝ))*ε/κ)
  let L := Vᗮ.orthogonalProjection
  let H := ⌈2*(d:ℝ)*C⌉₊
  have hR : 0<R := by rw [hRN]; positivity
  have hδ : 0<δ := by rw [hδeq]; positivity
  have hL : ‖L‖ ≤ 1 := Submodule.orthogonalProjection_norm_le _
  have hb := renPlatePcut_selected N hRN hδeq P S G hP hS x
    (renBushStdCenter_addr_injective o hδ).injOn
    (fun t => t.physicalPerpAnchor (renBushStdFrame d) δ)
    (fun t => t.physicalAxis (renBushStdFrame d) δ) (x p) L hL
    (fun t _ => (RenGraphNetTube.physicalAxis_unit _ _ t).le) H
    (fun t ht q hq he => renBushGraph_bounded_line_parameter _ o q t hδ hC
      (hbound q hq) (hHit q hq t ht he))
    A ε κ s CP hA hε hκ hκ1 hCP hsmall hRich hPsize (hPlate p hp V hV)
  let Pcut := renBushPcut P S (fun p t => (p,t)∈G)
  let Bad := Pcut.filter (fun q => ∃ u ∈ V, ‖x q-x p-u‖ < ρ)
  change (Bad.card:ℝ) ≤ _
  have hBad : Bad ⊆ renPlatePointBand Pcut x L (x p) ρ := by
    intro q hq
    obtain ⟨hq',u,hu,hu'⟩ := Finset.mem_filter.mp hq
    have hu0 : L u = 0 := by
      apply Submodule.orthogonalProjection_eq_zero_iff.mpr
      simpa using hu
    have he : L (x q-x p-u) = L (x q-x p) := by rw [map_sub,hu0,sub_zero]
    have hnorm : ‖L (x q-x p)‖ ≤ ‖x q-x p-u‖ := by
      rw [← he]
      exact (L.le_opNorm _).trans (by
        simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (x q-x p-u)))
    exact Finset.mem_filter.mpr ⟨hq',hnorm.trans hu'.le⟩
  exact (show (Bad.card:ℝ) ≤ ((renPlatePointBand Pcut x L (x p) ρ).card:ℝ) by
    exact_mod_cast Finset.card_le_card hBad).trans hb

end
end Falconer
