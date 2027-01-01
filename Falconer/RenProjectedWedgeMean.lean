import Falconer.RenPointWedgeEnergy

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ} {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y]
local notation "E" => EuclideanSpace ℝ (Fin d)

def renProjectedWedgeEnergy (δ β : ℝ) (n : ℕ) (x : X → E) (u : E) : ℝ :=
  ∑ p : X, ∑ v : Fin n → X,
    (max δ (renWedgeMagnitude (fun i=>renPerpendicular u (x (v i)-x p))))^(-β)

/-- True finite higher-rank projected energy mean over the selected
original tube-axis labels. Both actual affine point plane counts and
axis bands are used to discharge every tuple energy. -/
theorem ren_projected_wedge_energy_mean
    (x : X → E) (G : Finset Y) (u : Y → E) (hG : G.Nonempty) (hX : Nonempty X)
    (N k : ℕ) (hk : k+1≤d) (β Kp Kt : ℝ) (hβ : 0≤β) (hKp : 1≤Kp) (hKt : 1≤Kt)
    (hu : ∀ g∈G,‖u g‖=1)
    (hplane : ∀ p : X,∀ W : Submodule ℝ E, Module.finrank ℝ W=k →
      ∀ r,renDepthRadius N≤r → r≤1 →
      ((Finset.univ.filter fun z : X=>‖Wᗮ.orthogonalProjection (x z-x p)‖≤r).card:ℝ)≤Kp*(Fintype.card X)*r^β)
    (hband : ∀ W : Submodule ℝ E, Module.finrank ℝ W=k+1 →
      ∀ r≥renDepthRadius N,
        ((G.filter fun g=>‖Wᗮ.orthogonalProjection (u g)‖≤r).card:ℝ)≤Kt*G.card*r^β) :
    ∑ g∈G,renProjectedWedgeEnergy (renDepthRadius N) β (k+1) x (u g)≤
      (((1+(N+1:ℕ)*2^β)^(k+2)*Kp^(k+1)*Kt)*(Fintype.card X:ℝ)^(k+2))*G.card := by
  let δ := renDepthRadius N
  let L : ℝ := (1+(N+1:ℕ)*(2:ℝ)^β)
  have hL : 0≤L := by dsimp [L]; positivity
  have hE (p : X) := ren_point_wedge_energy x (x p) N k β Kp hβ hKp (by omega) hX (hplane p) (k+1) le_rfl
  unfold renProjectedWedgeEnergy
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : X,∑ v : Fin (k+1)→X,∑ g∈G,
        (max δ (renWedgeMagnitude (fun i=>renPerpendicular (u g) (x (v i)-x p))))^(-β) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ ≤ ∑ p : X,∑ v : Fin (k+1)→X,
      (max δ (min 1 (renWedgeMagnitude (fun i=>x (v i)-x p))))^(-β)*(L*Kt*G.card) :=
        Finset.sum_le_sum fun p _=>Finset.sum_le_sum fun v _=>
          ren_wedge_angular_mean G u hG N β Kt hβ hKt hu hk hband (fun i=>x (v i)-x p)
    _ = ∑ p : X,(∑ v : Fin (k+1)→X,
      (max δ (min 1 (renWedgeMagnitude (fun i=>x (v i)-x p))))^(-β))*(L*Kt*G.card) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_mul]
    _ ≤ ∑ _p : X,((L*Kp*(Fintype.card X))^(k+1))*(L*Kt*G.card) :=
      Finset.sum_le_sum fun p _=>mul_le_mul_of_nonneg_right (hE p) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_pow]
      rw [show k+2=k+1+1 by omega,pow_succ L,pow_succ (Fintype.card X:ℝ)]
      dsimp only [L]
      ring

end
end Falconer
