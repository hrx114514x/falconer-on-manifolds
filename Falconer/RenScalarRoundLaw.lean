import Falconer.RenScalarCollisionDiscard

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

def renFiniteLawLabelWeight (w : ι→ℝ) (z : ι→α) (a : α) :=
  ∑i∈Finset.univ.filter (fun i=>z i=a),w i

/-- Exact weighted finite pushforward. Repeated original labels contribute
their full weight, never one arbitrarily chosen representative. -/
theorem renFiniteLawLabel_sum (w : ι→ℝ) (z : ι→α) (f : α→ℝ) :
    ∑i,w i*f (z i) =
      ∑a∈Finset.univ.image z,renFiniteLawLabelWeight w z a*f a := by
  have H : (∑i,w i*f (z i)) =
      ∑a∈Finset.univ.image z,∑i∈Finset.univ.filter (fun i=>z i=a),w i*f (z i) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun i _=>mem_image_of_mem z (mem_univ i)) _
  rw [H]
  apply Finset.sum_congr rfl
  intro a _
  unfold renFiniteLawLabelWeight
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

theorem renFiniteLawLabel_nonneg (w : ι→ℝ) (z : ι→α) (hw : ∀i,0≤w i) :
    ∀a,0≤renFiniteLawLabelWeight w z a :=
  fun a=>Finset.sum_nonneg fun i _=>hw i

theorem renFiniteLawLabel_total (w : ι→ℝ) (z : ι→α) (ht : ∑i,w i=1) :
    ∑a∈Finset.univ.image z,renFiniteLawLabelWeight w z a=1 := by
  have H := renFiniteLawLabel_sum w z (fun _=>1)
  simp only [mul_one] at H
  exact H.symm.trans ht

theorem renFiniteLawLabel_pair_sum (w : ι→ℝ) (z : ι→α) (F : α→α→ℝ) :
    ∑i,∑j,w i*w j*F (z i) (z j) =
      ∑a∈Finset.univ.image z,∑b∈Finset.univ.image z,
        renFiniteLawLabelWeight w z a*renFiniteLawLabelWeight w z b*F a b := by
  calc
    _ = ∑i,w i*(∑j,w j*F (z i) (z j)) := by simp [Finset.mul_sum,mul_assoc]
    _ = ∑i,w i*(∑b∈Finset.univ.image z,renFiniteLawLabelWeight w z b*F (z i) b) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [renFiniteLawLabel_sum w z (F (z i))]
    _ = ∑a∈Finset.univ.image z,renFiniteLawLabelWeight w z a*(∑b∈Finset.univ.image z,renFiniteLawLabelWeight w z b*F a b) := renFiniteLawLabel_sum w z (fun a=>∑b∈Finset.univ.image z,renFiniteLawLabelWeight w z b*F a b)
    _ = _ := by simp [Finset.mul_sum,mul_assoc]

def renScalarFloor (h x : ℝ) : ℤ := ⌊x/h⌋

def renScalarRounded (h x : ℝ) : ℝ := h*(renScalarFloor h x:ℝ)

theorem renScalarRound_error {h : ℝ} (hh : 0<h) (x : ℝ) :
    0≤x-renScalarRounded h x ∧ x-renScalarRounded h x<h := by
  unfold renScalarRounded renScalarFloor
  have H := (le_div_iff₀ hh).mp (Int.floor_le (x/h))
  have H' := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))
  constructor <;> linarith

theorem renScalarRound_difference {h : ℝ} (hh : 0<h) (x y : ℝ) :
    |(x-y)-(renScalarRounded h x-renScalarRounded h y)|≤h := by
  have hx := renScalarRound_error hh x
  have hy := renScalarRound_error hh y
  rw [abs_le]
  constructor <;> linarith

/-- Actual affine collision survives rounding of the two original
summands at the same resolution; the multiplier y stays original. -/
theorem renScalarRound_affineCollision {h y a b a' b' : ℝ} (hh : 0<h)
    (H : |a+y*b-(a'+y*b')|≤h) :
    |renScalarRounded h a+y*renScalarRounded h b-
      (renScalarRounded h a'+y*renScalarRounded h b')|≤(2+|y|)*h := by
  have ha := renScalarRound_difference hh a a'
  have hb := renScalarRound_difference hh b b'
  have he : renScalarRounded h a+y*renScalarRounded h b-
      (renScalarRounded h a'+y*renScalarRounded h b')=
      (a+y*b-(a'+y*b'))-((a-a')-(renScalarRounded h a-renScalarRounded h a'))-
      y*((b-b')-(renScalarRounded h b-renScalarRounded h b')) := by ring
  rw [he]
  have H1 := abs_sub (a+y*b-(a'+y*b')) ((a-a')-(renScalarRounded h a-renScalarRounded h a'))
  have H2 := abs_sub ((a+y*b-(a'+y*b'))-((a-a')-(renScalarRounded h a-renScalarRounded h a')))
      (y*((b-b')-(renScalarRounded h b-renScalarRounded h b')))
  rw [abs_mul] at H2
  linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg y)]

/-- Original mixed collision is bounded by actual rounded sample cells,
with no deletion or renormalization yet. -/
theorem renScalarRound_mixedCollision (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h : ℝ} (hh : 0<h) (y : ℝ) :
    renCollisionMass (renPairWeight w) (renPairAffine x y) h 0 ≤
      renCollisionMass (renPairWeight w) (renPairAffine (fun i=>renScalarRounded h (x i)) y)
        ((2+|y|)*h) 0 := by
  unfold renCollisionMass
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro q _
  by_cases H : |renPairAffine x y p-renPairAffine x y q-0|≤h
  · have H' := renScalarRound_affineCollision (a:=x p.1) (b:=x p.2) (a':=x q.1) (b':=x q.2) (y:=y) hh
        (by simpa [renPairAffine] using H)
    simp only [if_pos H]
    simpa [renPairAffine,H']
  · rw [if_neg H]
    split
    · exact mul_nonneg (renPairWeight_nonneg w hw _) (renPairWeight_nonneg w hw _)
    · exact le_rfl

end
end Falconer
