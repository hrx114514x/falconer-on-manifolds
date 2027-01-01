import Falconer.RenStrongSliceFromIntermediate

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A verified fourfold exponent slack converts the independent
intermediate slicing gain into exactly the strong exponent required
by the actual regular graph product reduction. -/
theorem renGraphStrongAffineSlice_power_from_intermediate
    (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (k : ℕ)
    (τ κ By Bt e q η : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η)
    (hsmall : δ^(12*η)<1/4)
    (hWeak : renGraphIntermediateAffineSliceAt b δ k τ κ By Bt e (δ^(-48*η)) (δ^(-48*η))
      (δ^(-2*q+48*η)) (δ^(48*η)) ⌊δ^(-q-48*η)⌋₊ (δ^(48*η))) :
    renGraphStrongAffineSliceAt b δ k τ κ By Bt e (δ^(-η)) (δ^(-3*η))
      (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η)) := by
  let a := δ^(12*η)
  let ρ := δ^(24*η)
  let θ := δ^(48*η)
  have ha : 0<a := Real.rpow_pos_of_pos hδ _
  have hρ : 0<ρ := Real.rpow_pos_of_pos hδ _
  have hθ : 0<θ := Real.rpow_pos_of_pos hδ _
  have hρe : ρ=a^2 := by unfold ρ a; rw [pow_two,←Real.rpow_add hδ]; congr 1 <;> ring
  have hθe : θ=ρ^2 := by unfold θ ρ; rw [pow_two,←Real.rpow_add hδ]; congr 1 <;> ring
  have hρ1 : ρ≤1 := by rw [hρe]; nlinarith
  have hθρ : θ≤ρ := by rw [hθe]; nlinarith
  have hSlack : θ<a-ρ-ρ := by
    have h3 : 3*ρ<a := by rw [hρe]; nlinarith [mul_lt_mul_of_pos_left hsmall ha]
    linarith
  have hM : δ^(-2*q+48*η)≤ρ*δ^(-2*q+12*η) := by
    unfold ρ
    rw [←Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hKt : δ^(-3*η)/ρ≤δ^(-48*η) := by
    unfold ρ
    rw [←Real.rpow_sub hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hL : ⌊δ^(-q-12*η)⌋₊≤⌊δ^(-q-48*η)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hβ : θ/ρ≤a := by
    unfold θ ρ a
    rw [←Real.rpow_sub hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hWeak' : renGraphIntermediateAffineSliceAt b δ k τ κ By Bt e (δ^(-η)) (δ^(-48*η))
      (δ^(-2*q+48*η)) θ ⌊δ^(-q-48*η)⌋₊ θ := by
    intro U o Y T hY hYb hYp hM hG hP
    exact hWeak U o Y T hY hYb (fun c r hr hr1=>(hYp c r hr hr1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -48*η≤ -η)) (Nat.cast_nonneg _))
          (Real.rpow_nonneg (hδ.le.trans hr) _))) hM hG hP
  exact renGraphStrongAffineSlice_from_intermediate b δ k τ κ By Bt e (δ^(-η)) (δ^(-3*η)) (δ^(-48*η))
    (δ^(-2*q+12*η)) (δ^(-2*q+48*η)) θ a (δ^(-q-12*η)) a θ ρ ρ ⌊δ^(-q-48*η)⌋₊
    hδ (Real.rpow_pos_of_pos hδ _) (Real.rpow_nonneg hδ.le _) hθ.le hρ hρ hθ.le hSlack
    hM hKt (Real.rpow_nonneg hδ.le _) hL hβ hWeak'

end
end Falconer
