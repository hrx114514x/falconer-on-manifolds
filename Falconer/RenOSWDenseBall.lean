import Falconer.RenScalarCoefficientBin
import Falconer.RenScalarApproxAddEnergy
import Falconer.RenScalarProductFourierDense

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators
set_option maxHeartbeats 350000

/-- Positive entropy density gives a genuine uniform-law ball cap at
all larger scales. The affine normalization is by a fixed integer
whose denominator is later removed homogeneously. -/
theorem renOSW_dense_ball {ι : Type*} [Fintype ι] (y : ι→ℝ)
    {h lam r c D A : ℝ} (hh : 0<h) (hlam : 0<lam)
    (hD : 1≤D) (hr : h≤r) (hmass : lam≤h*(Fintype.card ι:ℝ))
    (hsep : ∀p q,p≠q→h≤|y p-y q|) :
    renFiniteBallMass (fun _ : ι=>(Fintype.card ι:ℝ)⁻¹) (fun i=>(y i+A)/D) r c ≤
      ((2*D+2)/lam)*r := by
  let P := Finset.univ.filter (fun i : ι=>|(y i+A)/D-c|≤r)
  have hcardpos : 0<(Fintype.card ι:ℝ) := by
    by_contra! H
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le H]
  have hD0 : 0<D := by linarith
  have hP (i : ι) (hi : i∈P) : |y i+(A-D*c)|≤D*r := by
    obtain ⟨_,H⟩ := mem_filter.mp hi
    have he : y i+(A-D*c)=D*((y i+A)/D-c) := by field_simp <;> ring
    rw [he,abs_mul,abs_of_pos hD0]
    exact mul_le_mul_of_nonneg_left H hD0.le
  have H := renCoefficientBins_card P (fun i=>y i+(A-D*c)) (mul_nonneg hD0.le (hh.le.trans hr)) hh hP
  have hshift : ∀i j : ι,i≠j→h≤|y i+(A-D*c)-(y j+(A-D*c))| := by
    intro i j hij
    simpa [add_sub_add_right_eq_sub] using hsep i j hij
  rw [Finset.card_image_of_injective _ (renFloor_injective_of_separated _ hh hshift)] at H
  have he : renFiniteBallMass (fun _ : ι=>(Fintype.card ι:ℝ)⁻¹) (fun i=>(y i+A)/D) r c =
      (P.card:ℝ)/(Fintype.card ι:ℝ) := by
    unfold renFiniteBallMass
    rw [←Finset.sum_filter]
    simp [P,nsmul_eq_mul,div_eq_mul_inv]
  rw [he,div_le_iff₀ hcardpos]
  have Hp : (P.card:ℝ)*h≤(2*D+2)*r := by
    apply (mul_le_mul_of_nonneg_right H hh.le).trans
    have he' : (2*(D*r)/h+2)*h=2*(D*r)+2*h := by field_simp <;> ring
    rw [he']
    linarith
  have Hr : 0≤r := hh.le.trans hr
  have Hmul : ((2*D+2)/lam)*r*h*(Fintype.card ι:ℝ)≥(2*D+2)*r := by
    calc
      _ ≥ ((2*D+2)/lam)*r*lam := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by field_simp <;> ring
  exact le_of_mul_le_mul_right (by nlinarith only [Hp,Hmul]) hh

end
end Falconer
