import Falconer.RenActualBushGeometry

/-! Explicit small-scale loss budget for the actual geometric bush.
The near radius is δ^{2ε}; the assigned tube richness is δ^{-1+ε}. -/
namespace Falconer
noncomputable section
open Classical Set Metric

variable {d : ℕ}

theorem ren_bush_radius_budget {δ ε C : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε1 : 2*ε ≤ 1) (hC : 0 ≤ C)
    (hFar : 4*C*δ^(1-2*ε) ≤ 1)
    (hSmall : 12*(4*C+3)^d*δ^ε ≤ 1) :
    let ℓ := δ^(2*ε)
    let M := δ^(-1+ε)
    0 < ℓ ∧ ℓ ≤ 1 ∧ 4*(C*δ) ≤ ℓ ∧
      0 < M ∧ 2*(3*(4*C+3)^d*(1+ℓ/δ)) ≤ M := by
  dsimp
  have hℓ : 0 < δ^(2*ε) := by positivity
  -- use monotonicity in the exponent at a base no larger than one
  have hℓ1' : δ^(2*ε) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show (0:ℝ) ≤ 2*ε by linarith)
  have hfar : 4*(C*δ) ≤ δ^(2*ε) := by
    have hh := mul_le_mul_of_nonneg_right hFar hℓ.le
    rw [one_mul,mul_assoc,← Real.rpow_add hδ,show (1-2*ε)+(2*ε)=1 by ring,Real.rpow_one] at hh
    simpa [mul_assoc] using hh
  have hquot : δ^(2*ε)/δ = δ^(2*ε-1) := by
    rw [Real.rpow_sub hδ,Real.rpow_one]
  have hQ : 1 ≤ δ^(2*ε-1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hsmall : 12*(4*C+3)^d*δ^(2*ε-1) ≤ δ^(-1+ε) := by
    have hh := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hδ.le (-1+ε))
    rw [one_mul,mul_assoc,← Real.rpow_add hδ,show ε+(-1+ε)=2*ε-1 by ring] at hh
    exact hh
  refine ⟨hℓ,hℓ1',hfar,by positivity,?_⟩
  rw [hquot]
  calc
    _ ≤ 12*(4*C+3)^d*δ^(2*ε-1) := by
      nlinarith [mul_le_mul_of_nonneg_left hQ (show 0 ≤ 6*(4*C+3)^d by positivity)]
    _ ≤ _ := hsmall

/-- Numerical degree after substituting the actual bush near radius
and assigned richness; the fixed-dimensional exponent loss is explicit. -/
theorem ren_actual_bush_scale
    (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d))
    (o : Fin d → ℝ) (a : Fin d → ℤ) (ha : a ∈ P)
    {δ ε C B : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε1 : 2*ε ≤ 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hFar : 4*C*δ^(1-2*ε) ≤ 1)
    (hSmall : 12*(4*C+3)^d*δ^ε ≤ 1)
    (hP : ∀ p ∈ P, ∀ j, |RenGraphNetTube.gridPoint o δ p j| ≤ B)
    (hCanon : ∀ t ∈ T, t.canonical)
    (hSlope : ∀ t ∈ T, ∀ j, |t.sl δ j| ≤ 2)
    (hHit : ∀ p ∈ P, ∀ t ∈ T, (p,t) ∈ E →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hTube : ∀ t ∈ T, δ^(-1+ε) ≤ ((RenGraphNetTube.tubeAssigned P E t).card:ℝ)) :
    (((RenGraphNetTube.pointBush T E a).card):ℝ) ≤
      (2*(d:ℝ)*(32*C+3)^d*(4*C+32*C*B+3)^d)*(P.card:ℝ)*
        δ^(1-ε-4*(d:ℝ)*ε) := by
  obtain ⟨hℓ,hℓ1,hfar,hM,hnear⟩ := ren_bush_radius_budget (d:=d)
    hδ hδ1 hε hε1 hC hFar hSmall
  have H := RenGraphNetTube.actual_bush_degree P T E o a ha hδ hC hℓ hℓ1 hB hM
    hfar hnear hP hCanon hSlope hHit hTube
  refine H.trans_eq ?_
  have heq : (δ^(2*ε))^(2*d) * δ^(-1+ε) = δ^(-(1-ε-4*(d:ℝ)*ε)) := by
    rw [← Real.rpow_natCast (δ^(2*ε)) (2*d),← Real.rpow_mul hδ.le,← Real.rpow_add hδ]
    congr 1
    push_cast
    ring
  calc
    _ = 2*(P.card:ℝ)*(d:ℝ)*((32*C+3)^d*((4*C+32*C*B+3)^d)) /
        ((δ^(2*ε))^(2*d)*δ^(-1+ε)) := by ring
    _ = _ := by rw [heq,Real.rpow_neg hδ.le,div_inv_eq_mul]; ring

end
end Falconer
