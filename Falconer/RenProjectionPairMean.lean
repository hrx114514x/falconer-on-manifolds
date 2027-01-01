import Falconer.RenProjectionSineFactor
import Falconer.RenDualIncidenceEnergy

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace
variable {d : ℕ} {X Y : Type*} [DecidableEq X] [DecidableEq Y]
local notation "E" => EuclideanSpace ℝ (Fin d)

def renProjectionPairEnergy (δ q : ℝ) (P : Finset X) (x : X → E) (u : E) : ℝ :=
  ∑ p∈P,∑ z∈P,(max δ ‖renPerpendicular u (x z-x p)‖)^(-q)

/-- Clipped angular energy of the actual finite original axis labels,
at the critical exponent allowed by their line-band profile. -/
theorem ren_projection_angular_mean
    (G : Finset Y) (u : Y → E) (hG : G.Nonempty)
    (N : ℕ) (q K : ℝ) (hq : 0≤q) (hK : 1≤K)
    (hu : ∀ g∈G,‖u g‖=1)
    (hband : ∀ W : Submodule ℝ E, Module.finrank ℝ W=1 →
      ∀ r≥renDepthRadius N,
        ((G.filter fun g=>‖Wᗮ.orthogonalProjection (u g)‖≤r).card:ℝ)≤K*G.card*r^q)
    (v : E) :
    ∑ g∈G,(max (renDepthRadius N) ‖renPerpendicular (u g) v‖)^(-q)≤
      (max (renDepthRadius N) (min 1 ‖v‖))^(-q)*
        ((1+(N+1:ℕ)*2^q)*K*G.card) := by
  let δ := renDepthRadius N
  let L : ℝ := (1+(N+1:ℕ)*(2:ℝ)^q)*K
  have hδ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hL : 1≤L := by
    dsimp [L]
    exact one_le_mul_of_one_le_of_one_le (by linarith [show 0≤(N+1:ℕ)*(2:ℝ)^q by positivity]) hK
  by_cases hv : v=0
  · simp only [hv,renPerpendicular,map_zero,inner_zero_left,zero_smul,sub_zero,norm_zero,min_eq_right (by norm_num : (0:ℝ)≤1),max_eq_left hδ.le,Finset.sum_const,nsmul_eq_mul]
    change (G.card:ℝ)*δ^(-q)≤δ^(-q)*(L*G.card)
    rw [mul_comm (G.card:ℝ)]
    gcongr
    simpa using mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg G.card)
  let W := ℝ ∙ renUnit v
  let ρ := fun (_ : Y) g => ‖Wᗮ.orthogonalProjection (u g)‖
  have hvu : ‖renUnit v‖=1 := renUnit_norm hv
  have hW : Module.finrank ℝ W=1 := finrank_span_singleton (by intro he; rw [he,norm_zero] at hvu; norm_num at hvu)
  obtain ⟨g₀,hg₀⟩ := hG
  have henergy := ren_dual_dyadic_energy G g₀ ρ N q K hq hK (fun r hr _=>hband W hW r hr)
    (fun g _=>norm_nonneg _)
  let R := max δ (min 1 ‖v‖)
  have hR : 0<R := hδ.trans_le (le_max_left _ _)
  have hpair (g : Y) (hg : g∈G) : (max δ ‖renPerpendicular (u g) v‖)^(-q)≤R^(-q)*(max δ (ρ g₀ g))^(-q) := by
    have hρ1 : ρ g₀ g≤1 := by
      have h := (Wᗮ.orthogonalProjection.le_opNorm (u g)).trans
        (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg (u g)))
      exact h.trans_eq (hu g hg)
    have hh := ren_clipped_projection_factor hδ hδ1 (norm_nonneg v) (norm_nonneg (Wᗮ.orthogonalProjection (u g))) hρ1
    rw [←ren_projection_sine_factor (u g) v (hu g hg) hv] at hh
    have he := Real.rpow_le_rpow_of_nonpos (show 0<R*max δ (ρ g₀ g) by positivity) hh (neg_nonpos.mpr hq)
    exact he.trans_eq (Real.mul_rpow hR.le (by positivity))
  calc
    _ ≤ ∑ g∈G,R^(-q)*(max δ (ρ g₀ g))^(-q) := Finset.sum_le_sum hpair
    _ = R^(-q)*∑ g∈G,(max δ (ρ g₀ g))^(-q) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (Real.rpow_nonneg hR.le _)

/-- Finite original-sample rank-one projection energy averaged over
the selected original tube-axis labels. Exact point/axis clipping,
with explicit dyadic losses; no idealized continuum law. -/
theorem ren_projection_pair_mean
    (P : Finset X) (x : X → E) (G : Finset Y) (u : Y → E) (hG : G.Nonempty)
    (N : ℕ) (q Kp Kt : ℝ) (hq : 0≤q) (hKp : 1≤Kp) (hKt : 1≤Kt)
    (hu : ∀ g∈G,‖u g‖=1)
    (hpoint : ∀ p∈P,∀ r,renDepthRadius N≤r → r≤1 →
      ((P.filter fun z=>min 1 ‖x z-x p‖≤r).card:ℝ)≤Kp*P.card*r^q)
    (hband : ∀ W : Submodule ℝ E, Module.finrank ℝ W=1 →
      ∀ r≥renDepthRadius N,
        ((G.filter fun g=>‖Wᗮ.orthogonalProjection (u g)‖≤r).card:ℝ)≤Kt*G.card*r^q) :
    ∑ g∈G,renProjectionPairEnergy (renDepthRadius N) q P x (u g)≤
      ((1+(N+1:ℕ)*2^q)^2*Kp*Kt)*(P.card:ℝ)^2*G.card := by
  let δ := renDepthRadius N
  let L : ℝ := (1+(N+1:ℕ)*(2:ℝ)^q)
  have hL : 0≤L := by dsimp [L]; positivity
  let ρ := fun p z=> min 1 ‖x z-x p‖
  have henergy (p : X) (hp : p∈P) := ren_dual_dyadic_energy P p ρ N q Kp hq hKp
    (hpoint p hp) (fun z _=>le_min (by norm_num) (norm_nonneg _))
  unfold renProjectionPairEnergy
  rw [Finset.sum_comm]
  calc
    _ = ∑ p∈P,∑ z∈P,∑ g∈G,(max δ ‖renPerpendicular (u g) (x z-x p)‖)^(-q) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ ≤ ∑ p∈P,∑ z∈P,(max δ (ρ p z))^(-q)*(L*Kt*G.card) :=
      Finset.sum_le_sum fun p hp=>Finset.sum_le_sum fun z hz=>
        ren_projection_angular_mean G u hG N q Kt hq hKt hu hband (x z-x p)
    _ = ∑ p∈P,(∑ z∈P,(max δ (ρ p z))^(-q))*(L*Kt*G.card) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_mul]
    _ ≤ ∑ _p∈P,(L*Kp*P.card)*(L*Kt*G.card) := Finset.sum_le_sum fun p hp=>
      mul_le_mul_of_nonneg_right (henergy p hp) (by positivity)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; dsimp only [L]; ring

end
end Falconer
