import Falconer.RenScalarFiniteFejerTail
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators ComplexConjugate
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

def renPairWeight (w : ι→ℝ) (p : ι×ι) : ℝ := w p.1*w p.2
def renPairDiff (x : ι→ℝ) (p : ι×ι) : ℝ := x p.1-x p.2
def renPairProd (x : ι→ℝ) (p : ι×ι) : ℝ := x p.1*x p.2

theorem renPairWeight_nonneg (w : ι→ℝ) (hw : ∀i,0≤w i) :
    ∀p, 0≤renPairWeight w p := fun p => mul_nonneg (hw _) (hw _)

theorem renPairWeight_total (w : ι→ℝ) (hw : ∑i,w i=1) :
    ∑p,renPairWeight w p=1 := by
  unfold renPairWeight
  rw [Fintype.sum_prod_type]
  simp_rw [←Finset.mul_sum,hw,mul_one]
  exact hw

theorem renFiniteChar_pairDiff (w x : ι→ℝ) (ξ : ℝ) :
    renFiniteChar (renPairWeight w) (renPairDiff x) ξ =
      (‖renFiniteChar w x ξ‖^2:ℝ) := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  unfold renFiniteChar renPairWeight renPairDiff
  rw [Fintype.sum_prod_type,map_sum,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  simp only [map_mul,Complex.conj_ofReal,renRealPhase_conj]
  rw [show ξ*(x j-x i)=ξ*x j+(- (ξ*x i)) by ring,renRealPhase_add]
  ring

theorem renFiniteChar_pairProd (w x : ι→ℝ) (ξ : ℝ) :
    renFiniteChar (renPairWeight w) (renPairProd x) ξ =
      ∑ i,(w i:ℂ)*renFiniteChar w x (ξ*x i) := by
  unfold renFiniteChar renPairWeight renPairProd
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem renFiniteChar_weightedJensen {κ : Type*} [Fintype κ]
    (w : κ→ℝ) (f : κ→ℂ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1) (n : ℕ) :
    ‖∑ i,(w i:ℂ)*f i‖^n ≤ ∑i,w i*‖f i‖^n := by
  have H : ‖∑i,(w i:ℂ)*f i‖ ≤ ∑i,w i*‖f i‖ := by
    calc
      _ ≤ ∑i,‖(w i:ℂ)*f i‖ := norm_sum_le _ _
      _ = _ := by simp [norm_mul,Complex.norm_real,abs_of_nonneg (hw _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) H n).trans
  simpa [smul_eq_mul] using
    (convexOn_pow (𝕜:=ℝ) n).map_sum_le (t:=Finset.univ)
      (w:=w) (p:=fun i=>‖f i‖) (fun i _=>hw i) ht (fun i _=>norm_nonneg _)

def renDifferenceSumWeight (w : ι→ℝ) (r : ℕ) :=
  renFiniteSumWeight (renPairWeight w) r

def renDifferenceSumValue (x : ι→ℝ) (r : ℕ) :=
  renFiniteSumValue (renPairDiff x) r

theorem renFiniteChar_differenceSum (w x : ι→ℝ) (r : ℕ) (ξ : ℝ) :
    renFiniteChar (renDifferenceSumWeight w r) (renDifferenceSumValue x r) ξ =
      (‖renFiniteChar w x ξ‖^(2*r):ℝ) := by
  unfold renDifferenceSumWeight renDifferenceSumValue
  rw [renFiniteChar_sum_power, renFiniteChar_pairDiff]
  push_cast
  rw [pow_mul]

theorem renFiniteChar_doubleMoment (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) (ξ : ℝ) :
    ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖^(2*r) ≤
      ∑ p,renDifferenceSumWeight w r p*
        ‖renFiniteChar w x (ξ*renDifferenceSumValue x r p)‖ := by
  rw [renFiniteChar_pairProd]
  apply (renFiniteChar_weightedJensen w (fun i=>renFiniteChar w x (ξ*x i)) hw ht _).trans
  have H (i : ι) : (∑ p,renDifferenceSumWeight w r p*Real.cos (ξ*x i*renDifferenceSumValue x r p)) = ‖renFiniteChar w x (ξ*x i)‖^(2*r) := by
    have HH := congrArg Complex.reCLM (renFiniteChar_differenceSum w x r (ξ*x i))
    simpa only [renFiniteChar, map_sum,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,renRealPhase_re,zero_mul,sub_zero] using HH
  simp_rw [←H]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  simp_rw [show ∀ i : ι, w i * (renDifferenceSumWeight w r p * Real.cos (ξ*x i*renDifferenceSumValue x r p)) = renDifferenceSumWeight w r p * (w i * Real.cos (ξ*x i*renDifferenceSumValue x r p)) from fun i => by ring, ←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (renFiniteSumWeight_nonneg _ (renPairWeight_nonneg w hw) _ _)
  have HH : (∑ i,w i*Real.cos (ξ*x i*renDifferenceSumValue x r p)) =
      (renFiniteChar w x (ξ*renDifferenceSumValue x r p)).re := by
    change _ = Complex.reCLM (renFiniteChar w x (ξ*renDifferenceSumValue x r p))
    unfold renFiniteChar
    simp only [map_sum,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,renRealPhase_re]
    apply Finset.sum_congr rfl
    intro i _
    congr 2 <;> ring
  rw [HH]
  exact Complex.re_le_norm _

end
end Falconer
