import Falconer.RenEndpointCornersTransfer
import Falconer.RenSliceRatios

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped Pointwise
variable {d : ℕ} {ι : Type*} [DecidableEq ι]

/-- Actual original coherent finite vector endpoint sets initialize
the scalar-ring argument. The normalized ratios of original finite
scalar labels are good coefficients for the same physical X.
All cover lower bounds follow from original occupied-cell counts. -/
theorem renEndpoint_ratio_good_from_uniform
    (δ : ℝ) (hδ : 0<δ) (I : Finset ι) (i₀ : ι) (hi₀ : i₀∈I)
    (X Y : Finset (Fin d→ℤ)) (hY : Y.Nonempty) (a : ι→ℝ)
    (H H' : ℕ) (L U K : ℝ) (hL : 0<L) (hK : 1≤K)
    (hA : ∀ i∈I,a i≠0 ∧ |(a i)⁻¹|≤H ∧ |a i/a i₀|≤H')
    (hHK : (H':ℝ)≤K)
    (hXc : (3:ℝ)^d*L≤X.card)
    (hYc : (3:ℝ)^d*renSliceDilationCost d H*L≤Y.card)
    (hMixed : ∀ i∈I,(renBSGBallNum δ (renEndpointCorners δ X+a i • renEndpointCorners δ Y):ℝ)≤U)
    (hKdouble : renSliceRuzsaCost d*U^2≤K*L^2)
    (hKratio : renSliceRuzsaCost d^3*renSliceDilationCost d H'*U^4≤K*L^4) :
    renScalarGood δ (renEndpointCorners δ X) K 1 ∧
    ∀ i∈I,renScalarGood δ (renEndpointCorners δ X) K (a i/a i₀) := by
  let X' := renEndpointCorners δ X
  let Y' := renEndpointCorners δ Y
  have hX' := renEndpointCorners_bounded δ X
  have hY' := renEndpointCorners_bounded δ Y
  have hY'n : Y'.Nonempty := by
    obtain ⟨z,hz⟩ := hY
    exact ⟨renBSGToEuc (fun i=>δ*(z i:ℝ)),⟨z,hz,rfl⟩⟩
  have hD : 0<renSliceDilationCost d H := by unfold renSliceDilationCost; positivity
  have hXlow : L≤renBSGBallNum δ X' := by
    have h : (X.card:ℝ)≤(renBSGBallNum δ X':ℝ)*(3:ℝ)^d := by exact_mod_cast (renEndpointCorners_compare δ hδ X).2
    apply (mul_le_mul_left (by positivity : 0<(3:ℝ)^d)).mp
    simpa [mul_comm] using hXc.trans h
  have hYlow (i : ι) (hi : i∈I) : L≤renBSGBallNum δ (a i • Y') := by
    have h := renEndpointCorners_scaled_lower δ (a i) hδ (hA i hi).1 H (hA i hi).2.1 Y
    exact (mul_le_mul_left (by positivity : 0<(3:ℝ)^d*renSliceDilationCost d H)).mp (hYc.trans h)
  have hh (i : ι) (hi : i∈I) :=
    renSlice_ratio_good hδ hL hK X' Y' hX' hY' hY'n (a i) (hA i₀ hi₀).1 H' (hA i hi).2.2 hHK
      hXlow (hYlow i hi) (hYlow i₀ hi₀) (hMixed i hi) (hMixed i₀ hi₀) hKdouble hKratio
  exact ⟨(hh i₀ hi₀).1,fun i hi=>(hh i hi).2⟩

end
end Falconer
