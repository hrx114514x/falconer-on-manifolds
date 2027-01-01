import Falconer.ActualShellLiftCompositionJets
import Falconer.ActualNormalizedEndpointJets
import Falconer.ActualShellSpherePhysical
open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace V] [BorelSpace V]

/-- The actual cut off independent-angle profile of (A), including
its normalized derivative word, is admissible for (B) at the same
angular scale. Constants are fixed before masks and angular scale. -/
theorem shellActualSphereLift_jet_budget
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ y, ⟪e,T y⟫_ℝ=0)
    (hsupp : tsupport η⊆{w | 0<(L.symm w).1})
    (N m : ℕ) :
    ∃ C≥(0:ℝ), ∀ (word : List (Fin (Module.finrank ℝ V))), word.length ≤ m →
      ∀ (a : E×E→ℂ), (∀ x, ContDiff ℝ ∞ (fun w => a (x,w))) →
      ∀ {W B : ℝ}, 1≤W → 0≤B →
      (∀ x w, ‖w‖=1 → ∀ k≤N+m, ‖iteratedFDeriv ℝ k (fun v => a (x,v)) w‖≤B*W^k) →
      ∀ x w, ∀ k≤N, ‖iteratedFDeriv ℝ k (fun v => shellActualSphereLift η L e T word a W (x,v)) w‖≤C*B*W^k := by
  obtain ⟨γ,hγ,hge⟩ := shellAxialInverse_compact_extension η hηc L hsupp
  obtain ⟨Ccut,hCcut,Hcut⟩ := shell_compact_scaled_cutoff_comp_jets η hη hηc γ hγ N
  obtain ⟨Cchart,hCchart,Hchart⟩ := shellCell_global_ambient_mask_jets (E:=V) (V:=E) (N+m)
  refine ⟨Ccut*Cchart,mul_nonneg hCcut hCchart,?_⟩
  intro word hword a ha W B hW hB hj x w k hk
  let axis := fun i => stdOrthonormalBasis ℝ V i
  let f := fun v => a (x,gnomonicChart e T v)
  let g := normalizedEndpointWord axis word f W
  have hf : ContDiff ℝ ∞ f := (ha x).comp (gnomonicChart_contDiff e T)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_directionalWord _ (fun _ => contDiff_const) word f hf).div_const _
  have hJ : ∀ y, ∀ i≤N+word.length, ‖iteratedFDeriv ℝ i f y‖≤(Cchart*B)*W^i := by
    intro y i hi
    exact Hchart e T he ho _ (ha x) hW hB (hj x) y i (by omega)
  have hG y i (hi : i≤N) : ‖iteratedFDeriv ℝ i g y‖≤(Cchart*B)*W^i :=
    normalizedEndpointWord_jet_le axis (fun i => (stdOrthonormalBasis ℝ V).orthonormal.1 i) word f hf
      hW (mul_nonneg hCchart hB) N hJ y i hi
  have hEq : (fun v => shellActualSphereLift η L e T word a W (x,v)) =
      fun v => η v • g (γ v) := by
    funext v
    change η v • g (shellAxialInverse L v) = _
    by_cases hv : v∈tsupport η
    · rw [hge hv]
    · have hz : η v=0 := by
        by_contra H
        exact hv (subset_closure H)
      simp [hz]
  rw [hEq]
  exact (Hcut g hg hW (mul_nonneg hCchart hB) hG w k hk).trans_eq (by ring)
end
end Falconer
