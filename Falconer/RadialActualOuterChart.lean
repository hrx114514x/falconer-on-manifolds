import Falconer.RadialActualOuterContactPrepared
import Falconer.RadialActualTreeDirections
import Falconer.RadialEuclideanTwoCap

/-! On the actual separated source/target boxes, the genuine
Euclidean-normalized Log antipodal estimate gives the exact annular
two-cap containment required by the outer prepared payment. The
coordinate norm conversion costs a single explicit fixed constant. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric
open scoped InnerProductSpace ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialOuterChart_actual_twoCap
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Log : E × E → E) (O : Set (E × E)) (P Z : Set E)
    (hC : ∀ x ∈ C.carrier, coord.symm x ∈ Z) (hPZ : P ×ˢ Z ⊆ O)
    (hsep : Disjoint P Z)
    (x₀ : E) {δ K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hP : P ⊆ closedBall x₀ δ) (hZ : Z ⊆ closedBall x₀ δ)
    (hgeo : ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
      ‖radialLogDirection Log y x-radialLogDirection Log y x'‖ ≤ r →
        ‖radialLogDirection Log x x'-radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
        ‖radialLogDirection Log x x'-(-radialLogDirection Log x y)‖ ≤ K*r/dist x x')
    (Γ : Set ((Fin d → ℝ) × E)) (hΓ : Γ ⊆ C.carrier ×ˢ P) :
    ∃ Ccap ≥ (1:ℝ), ∀ j k : ℕ, ∀ z ∈ C.carrier, ∀ y ∈ C.carrier,
      y ∈ radialPhysicalAnnulus C.side z k →
      ∃ v w : E,
        {p | (z,p) ∈ Γ} ∩ {p |
          dist (radialLogBoxBorel Log O P (p,coord.symm z))
            (radialLogBoxBorel Log O P (p,coord.symm y)) ≤ L/2^j} ⊆
          (fun p => radialLogDirection Log (coord.symm z) p) ⁻¹'
          (closedBall v (Ccap*(2:ℝ)^(-((j:ℝ)-(k:ℝ)))) ∪
            closedBall w (Ccap*(2:ℝ)^(-((j:ℝ)-(k:ℝ))))) := by
  let B := 2*K*L*‖coord.toContinuousLinearMap‖/C.side
  let Ccap := max 1 B
  refine ⟨Ccap,le_max_left _ _,fun j k z hz y hy hyann => ?_⟩
  have hzZ := hC z hz
  have hyZ := hC y hy
  have hsep' : z ≠ y := by
    intro h
    subst y
    exact hyann.2 (mem_closedBall_self (by unfold radialPhysicalRadius; exact div_nonneg C.pos.le (by positivity)))
  have hzy : coord.symm z ≠ coord.symm y := fun h => hsep' (coord.symm.injective h)
  have hd : 0 < dist (coord.symm z) (coord.symm y) := dist_pos.mpr hzy
  have hlow : C.side/(2:ℝ)^(k+1) < dist z y := by
    have hh := not_le.mp (show ¬ dist y z ≤ radialPhysicalRadius C.side (k+1) from hyann.2)
    simpa [radialPhysicalRadius,dist_comm] using hh
  have hcomp : dist z y ≤ ‖coord.toContinuousLinearMap‖*dist (coord.symm z) (coord.symm y) := by
    rw [dist_eq_norm,dist_eq_norm]
    calc
      _ = ‖coord (coord.symm z-coord.symm y)‖ := by rw [map_sub,coord.apply_symm_apply,coord.apply_symm_apply]
      _ ≤ _ := ContinuousLinearMap.le_opNorm coord.toContinuousLinearMap _
  have hratio : K*(L/(2:ℝ)^j)/dist (coord.symm z) (coord.symm y) ≤
      Ccap*(2:ℝ)^(-((j:ℝ)-(k:ℝ))) := by
    have hlow' := hlow.le.trans hcomp
    have hden : 0 < C.side/(2:ℝ)^(k+1) := div_pos C.pos (by positivity)
    have hscale : K*(L/(2:ℝ)^j)/dist (coord.symm z) (coord.symm y) ≤
        K*(L/(2:ℝ)^j)*‖coord.toContinuousLinearMap‖/(C.side/(2:ℝ)^(k+1)) := by
      rw [div_le_div_iff₀ hd hden]
      nlinarith [mul_le_mul_of_nonneg_left hlow' (show 0 ≤ K*(L/(2:ℝ)^j) by positivity)]
    calc
      _ ≤ _ := hscale
      _ = B*(2:ℝ)^(-((j:ℝ)-(k:ℝ))) := by
        dsimp [B]; rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_sub (by norm_num : (0:ℝ)<2),
          Real.rpow_natCast,Real.rpow_natCast,pow_succ]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨radialLogDirection Log (coord.symm z) (coord.symm y),
    -radialLogDirection Log (coord.symm z) (coord.symm y),?_⟩
  intro p hp
  have hpP := (hΓ hp.1).2
  have hpz : p ≠ coord.symm z := fun he => (Set.disjoint_left.mp hsep hpP) (he.symm ▸ hzZ)
  have hpy : p ≠ coord.symm y := fun he => (Set.disjoint_left.mp hsep hpP) (he.symm ▸ hyZ)
  have hclose := hp.2
  change dist (radialLogBoxBorel Log O P (p,coord.symm z)) (radialLogBoxBorel Log O P (p,coord.symm y)) ≤ L/2^j at hclose
  rw [radialLogBoxBorel_eq Log O P p _ hpP (hPZ ⟨hpP,hzZ⟩),
    radialLogBoxBorel_eq Log O P p _ hpP (hPZ ⟨hpP,hyZ⟩),dist_eq_norm] at hclose
  have hh := hgeo (coord.symm z) (hZ hzZ) (coord.symm y) (hZ hyZ) p (hP hpP)
    hzy hpz hpy (L/(2:ℝ)^j) (by positivity) hclose
  change radialLogDirection Log (coord.symm z) p ∈ closedBall _ _ ∪ closedBall _ _
  rcases hh with hh|hh
  · left
    rw [mem_closedBall,dist_comm,dist_eq_norm]
    exact hh.trans hratio
  · right
    rw [mem_closedBall,dist_eq_norm,show radialLogDirection Log (coord.symm z) p-
      (-radialLogDirection Log (coord.symm z) (coord.symm y)) =
      radialLogDirection Log (coord.symm z) (coord.symm y)-
      (-radialLogDirection Log (coord.symm z) p) by abel]
    exact hh.trans hratio

end
end FrostmanCube
end Falconer
