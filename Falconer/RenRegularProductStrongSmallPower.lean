import Falconer.RenRegularProductStrongReady
import Falconer.RenProductStrongNumericSlack

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A larger scalar and tube plate allowance can only strengthen
the strong slicing assertion (enlarges its permitted input class). -/
theorem renGraphStrongAffineSlice_monotone_profiles
    (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ) (k : ℕ)
    (τ κ By Bt e Ky Kt Ky' Kt' M α Lmax β : ℝ)
    (hδ : 0<δ) (hKy : Ky≤Ky') (hKt : Kt≤Kt')
    (h : renGraphStrongAffineSliceAt b δ k τ κ By Bt e Ky' Kt' M α Lmax β) :
    renGraphStrongAffineSliceAt b δ k τ κ By Bt e Ky Kt M α Lmax β := by
  intro U o Y S hY hYbound hYprof hM hgeom hPlate
  exact h U o Y S hY hYbound (fun c r hr hr1=>(hYprof c r hr hr1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKy (Nat.cast_nonneg _))
        (Real.rpow_nonneg (hδ.le.trans hr) _))) hM hgeom
    (fun c W hW r hr=>(hPlate c W hW r hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKt (Nat.cast_nonneg _))
        (Real.rpow_nonneg (hδ.le.trans hr) _)))

/-- Numeric normalized product failure is ruled out by a single
finite strong-slicing gain with exponent 12η and actual original
scalar and plate inputs of loss at most 3η. The remaining analytic
premise is the explicit strong slice statement, not the original
dual-incidence gain nor its product-corollary conclusion. -/
theorem ren_regular_product_ready_small_power_strong
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k≤d)
    (o : Fin d→ℝ) (q t η : ℝ) (hη : 0<η) (hηq : 2*η≤q)
    (cost : RenRegularProductCosts)
    (hB : 0≤cost.B) (hC : 0≤cost.C) (hK : 1≤cost.Kx) (hκ : 0≤cost.κ)
    (hReady : renRegularProductReady b n k o q t cost) :
    let δ := renDepthRadius n
    δ^η<1/2 →
    cost.Ky≤δ^(-η) → cost.Kx≤δ^(-η) →
    δ^η≤cost.ax → δ^η≤cost.aD → cost.bT≤δ^(-η) →
    ((2*⌈2*cost.C⌉₊+1:ℕ):ℝ)^(d-1)≤δ^(-η) →
    ((2*⌈cost.C+1⌉₊+1:ℕ):ℝ)^(d-1)≤δ^(-η) →
    (renProductPlateConstant d (2*cost.B) cost.C)^cost.κ≤δ^(-η) →
    renGraphStrongAffineSliceAt b δ k (t-q) cost.κ cost.B (4*cost.B+cost.C) δ
      (δ^(-η)) (δ^(-3*η)) (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η)) →
    False := by
  dsimp only
  let δ := renDepthRadius n
  have hδ := renDepthRadius_pos n
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  intro hsmall hKy hKx hax haD hbT hL hLs hA hStrong
  let L : ℝ := ((2*⌈2*cost.C⌉₊+1:ℕ):ℝ)^(d-1)
  let Ls : ℝ := ((2*⌈cost.C+1⌉₊+1:ℕ):ℝ)^(d-1)
  let A := renProductPlateConstant d (2*cost.B) cost.C
  have hL0 : 0≤L := by dsimp [L]; positivity
  have hLs0 : 0≤Ls := by dsimp [Ls]; positivity
  obtain ⟨D,hD,hDnum,hM,hDensity,hImage,hBeta⟩ := ren_product_strong_numeric_slack δ q η L Ls cost.ax cost.aD cost.bT
    hδ hδ1 hη hηq hsmall hL0 hLs0 hL hLs hax haD hbT
  have hKx0 : 0≤cost.Kx := by linarith
  have hKt : L*cost.Kx*A^cost.κ≤δ^(-3*η) := by
    calc
      _ ≤ δ^(-η)*δ^(-η)*δ^(-η) := mul_le_mul
        (mul_le_mul hL hKx hKx0 (Real.rpow_nonneg hδ.le _)) hA (Real.rpow_nonneg (by
          unfold renProductPlateConstant; positivity) _) (by positivity)
      _ = _ := by rw [←Real.rpow_add hδ,←Real.rpow_add hδ]; congr 1 <;> ring
  have hStrong' := renGraphStrongAffineSlice_monotone_profiles b δ k (t-q) cost.κ cost.B (4*cost.B+cost.C) δ
    cost.Ky (L*cost.Kx*A^cost.κ) (δ^(-η)) (δ^(-3*η)) (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η))
    (δ^(12*η)) hδ hKy hKt hStrong
  exact ren_regular_product_ready_from_strong_slice b n k hk o q t cost hB hC hK hκ
    ((Real.rpow_pos_of_pos hδ η).trans_le hax) hReady D hD (δ^(5*η)) (δ^(-2*q+12*η))
    (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η)) (by positivity) (Real.rpow_le_one hδ.le hδ1 (by positivity))
    (by positivity) hBeta.le hBeta hStrong' hDnum hM hDensity hImage

end
end Falconer
