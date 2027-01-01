import Falconer.RenWedgeProjectionFactor
import Falconer.RenProjectionSineFactor
import Falconer.RenDualIncidenceEnergy

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d n : ℕ} {Y : Type*} [DecidableEq Y]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual normal norm decreases upon enlarging the subspace. -/
theorem ren_normal_projection_antitone
    (V W : Submodule ℝ E) (hVW : V≤W) (x : E) :
    ‖Wᗮ.orthogonalProjection x‖≤‖Vᗮ.orthogonalProjection x‖ := by
  let L := Wᗮ.orthogonalProjection
  have hzero : L (V.orthogonalProjection x:E)=0 := Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero
    (W.le_orthogonal_orthogonal (hVW (V.orthogonalProjection x).property))
  have hp : (Vᗮ.orthogonalProjection x:E)=x-(V.orthogonalProjection x:E) := V.orthogonalProjection_orthogonal_val x
  have he : L (Vᗮ.orthogonalProjection x:E)=L x := by rw [hp,map_sub,hzero,sub_zero]
  rw [←he]
  exact (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg (Vᗮ.orthogonalProjection x:E)))

/-- Critical finite higher-rank angular energy of the actual
sphere label law. A degenerate original tuple causes no exception:
its span is enlarged to the exact tested rank and clipping handles
the zero Gram volume. -/
theorem ren_wedge_angular_mean
    (G : Finset Y) (u : Y → E) (hG : G.Nonempty)
    (N : ℕ) (β K : ℝ) (hβ : 0≤β) (hK : 1≤K)
    (hu : ∀ g∈G,‖u g‖=1) (hn : n≤d)
    (hband : ∀ W : Submodule ℝ E, Module.finrank ℝ W=n →
      ∀ r≥renDepthRadius N,
        ((G.filter fun g=>‖Wᗮ.orthogonalProjection (u g)‖≤r).card:ℝ)≤K*G.card*r^β)
    (v : Fin n → E) :
    ∑ g∈G,(max (renDepthRadius N) (renWedgeMagnitude (fun i=>renPerpendicular (u g) (v i))))^(-β)≤
      (max (renDepthRadius N) (min 1 (renWedgeMagnitude v)))^(-β)*
        ((1+(N+1:ℕ)*2^β)*K*G.card) := by
  let δ := renDepthRadius N
  let V := Submodule.span ℝ (Set.range v)
  obtain ⟨W,hVW,hW⟩ := renSpan_extend_rank V n (renSpan_range_finrank_le v) (by simpa using hn)
  let ρ := fun (_ : Y) g => ‖Wᗮ.orthogonalProjection (u g)‖
  have hδ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hv : 0≤renWedgeMagnitude v := Real.sqrt_nonneg _
  obtain ⟨g₀,hg₀⟩ := hG
  have henergy := ren_dual_dyadic_energy G g₀ ρ N β K hβ hK (fun r hr _=>hband W hW r hr)
    (fun g _=>norm_nonneg _)
  let R := max δ (min 1 (renWedgeMagnitude v))
  have hR : 0<R := hδ.trans_le (le_max_left _ _)
  have hpair (g : Y) (hg : g∈G) :
      (max δ (renWedgeMagnitude (fun i=>renPerpendicular (u g) (v i))))^(-β)≤R^(-β)*(max δ (ρ g₀ g))^(-β) := by
    have hρ1 : ρ g₀ g≤1 := by
      have h := (Wᗮ.orthogonalProjection.le_opNorm (u g)).trans
        (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg (u g)))
      exact h.trans_eq (hu g hg)
    have hh := ren_clipped_projection_factor hδ hδ1 hv (norm_nonneg (Wᗮ.orthogonalProjection (u g))) hρ1
    have hh' : R*max δ (ρ g₀ g)≤ max δ (renWedgeMagnitude (fun i=>renPerpendicular (u g) (v i))) := by
      rw [ren_wedge_projection_factor (u g) v (hu g hg)]
      exact hh.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left (ren_normal_projection_antitone V W hVW (u g)) hv))
    have he := Real.rpow_le_rpow_of_nonpos (show 0<R*max δ (ρ g₀ g) by positivity) hh' (neg_nonpos.mpr hβ)
    exact he.trans_eq (Real.mul_rpow hR.le (by positivity))
  calc
    _ ≤ ∑ g∈G,R^(-β)*(max δ (ρ g₀ g))^(-β) := Finset.sum_le_sum hpair
    _ = R^(-β)*∑ g∈G,(max δ (ρ g₀ g))^(-β) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (Real.rpow_nonneg hR.le _)

end
end Falconer
