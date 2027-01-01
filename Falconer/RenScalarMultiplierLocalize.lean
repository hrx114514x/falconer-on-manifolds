import Falconer.RenScalarCoefficientBin
import Falconer.RenScalarDyadicGood

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι ω : Type*} [Fintype ι] [Fintype ω]

/-- Remove the original near-zero multiplier labels and select an
original relative bin by weighted collision contribution (not by a
uniform re-sampling). The retained law is the original subprobability
and the high collision threshold loses only the explicit bin count. -/
theorem renAffineMultiplier_localize (w x : ι→ℝ) (u y : ω→ℝ)
    (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (hu : ∀j,0≤u j)
    {h η b B r : ℝ} (hh : 0<h) (hη : 0<η) (hb : 0<b) (hB : 0≤B) (hr : 0<r)
    (hE : 0<renCollisionMass w x h 0) (hy : ∀j,|y j|≤B)
    (hnear : renFiniteBallMass u y b 0≤η/10)
    (H : η*renCollisionMass w x h 0≤
      ∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) :
    ∃ T : Finset ω, T.Nonempty ∧
      (∀j∈T,b≤|y j| ∧ |y j|≤B) ∧
      (∀i∈T,∀j∈T,|y i/y j-1|<r) ∧
      η/(2*(4*B/(b*r)+2))*renCollisionMass w x h 0≤
        ∑j∈T,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0 := by
  let E := renCollisionMass w x h 0
  let f := fun j=>renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0
  let v := fun j=>u j*f j
  have hv : ∀j,0≤v j := fun j=>mul_nonneg (hu j) (renCollisionMass_nonneg _ _ (renPairWeight_nonneg w hw) _ _)
  let S := Finset.univ.filter (fun j=>¬ |y j|≤b)
  let B₀ := Finset.univ.filter (fun j=>|y j|≤b)
  have hsmall : ∑j∈B₀,v j≤η/2*E := by
    calc
      _ ≤ ∑j∈B₀,u j*(5*E) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (renAffineCollision_uniform w x hw ht hh (y j)) (hu j)
      _ = renFiniteBallMass u y b 0*(5*E) := by
        rw [←Finset.sum_mul]
        unfold renFiniteBallMass B₀
        simp only [sub_zero,Finset.sum_filter]
      _ ≤ η/10*(5*E) := mul_le_mul_of_nonneg_right hnear (by positivity)
      _ = _ := by ring
  have hbig : η/2*E≤∑j∈S,v j := by
    have Hsplit : (∑j∈B₀,v j)+(∑j∈S,v j)=∑j,v j :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j=>|y j|≤b) v
    change η*E≤∑j,v j at H
    linarith
  have hpos : 0<∑j∈S,v j := (by positivity : 0<η/2*E).trans_le hbig
  obtain ⟨T,hTS,hTn,hMass,hT⟩ := renCoefficientBin_select S v y hv hB hb hr
    (fun j hj=>⟨le_of_lt (lt_of_not_ge (mem_filter.mp hj).2),hy j⟩) hpos
  refine ⟨T,hTn,?_,hT,?_⟩
  · intro j hj
    exact ⟨le_of_lt (lt_of_not_ge (mem_filter.mp (hTS hj)).2),hy j⟩
  · have hK : 0<4*B/(b*r)+2 := by positivity
    have H' := (div_le_div_of_nonneg_right hbig hK.le).trans hMass
    change η/(2*(4*B/(b*r)+2))*E≤∑j∈T,v j
    have he : η/(2*(4*B/(b*r)+2))*E=η/2*E/(4*B/(b*r)+2) := by rw [←div_div]; ring
    rw [he]
    exact H'

/-- Restriction of original multiplier labels changes no selected
collision mass and loses no original ball-cap bound. -/
theorem renAffineMultiplier_restrict (w x : ι→ℝ) (u y : ω→ℝ) (hu : ∀j,0≤u j)
    (T : Finset ω) (h : ℝ) :
    (∑j∈T,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) =
      ∑j : ↥T,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0 := by
  exact Finset.sum_subtype T (fun _=>Iff.rfl) _

theorem renFiniteBallMass_restrict_le (u y : ω→ℝ) (hu : ∀j,0≤u j)
    (T : Finset ω) (r c : ℝ) :
    renFiniteBallMass (fun j : ↥T=>u j) (fun j=>y j) r c≤renFiniteBallMass u y r c := by
  unfold renFiniteBallMass
  have H : (∑j∈T,if |y j-c|≤r then u j else 0) = ∑j : ↥T,if |y j-c|≤r then u j else 0 :=
    Finset.sum_subtype T (fun _=>Iff.rfl) _
  rw [←H]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun j _ _=>by split; exact hu j; exact le_rfl)

end
end Falconer
