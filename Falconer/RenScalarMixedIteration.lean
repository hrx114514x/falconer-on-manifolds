import Falconer.RenScalarMixedMoment

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators ComplexConjugate
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

theorem renFiniteChar_doubleMixedMoment (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) (ξ : ℝ) :
    ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖^(4*(2*r^2+r)) ≤
      ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖^(4*r) *
        ∑ p,renDifferenceSumWeight w r p*
          ‖renFiniteChar w x (ξ*renDifferenceSumValue x r p)‖^(4*r) := by
  let g := ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖
  let f := fun p => ‖renFiniteChar w x (ξ*renDifferenceSumValue x r p)‖
  let U := renDifferenceSumWeight w r
  have hU : ∀p,0≤U p := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg w hw) _
  have hUt : ∑p,U p=1 := renFiniteSumWeight_total _ (renPairWeight_total w ht) _
  have H : g^(2*r) ≤ ∑p,U p*f p := renFiniteChar_doubleMoment w x hw ht r ξ
  have H' : (g^(2*r))^(4*r) ≤ ∑p,U p * f p^(4*r) := by
    apply (pow_le_pow_left₀ (by dsimp [g]; positivity) H _).trans
    simpa [smul_eq_mul] using (convexOn_pow (𝕜:=ℝ) (4*r)).map_sum_le
      (t:=Finset.univ) (w:=U) (p:=f) (fun p _=>hU p) hUt (fun p _=>norm_nonneg _)
  have HH := mul_le_mul_of_nonneg_left H' (show 0≤g^(4*r) from pow_nonneg (norm_nonneg _) _)
  change g^(4*(2*r^2+r)) ≤ g^(4*r)*∑p,U p*f p^(4*r)
  rw [←pow_mul,←pow_add] at HH
  convert HH using 2
  ring

variable {κ : Type*} [Fintype κ]

def renMixWeight (u : ι→ℝ) (v : κ→ℝ) : ι⊕κ→ℝ :=
  Sum.elim (fun i=>u i/2) (fun j=>v j/2)
def renMixValue (x : ι→ℝ) (y : κ→ℝ) : ι⊕κ→ℝ := Sum.elim x y

theorem renMixWeight_nonneg (u : ι→ℝ) (v : κ→ℝ)
    (hu : ∀i,0≤u i) (hv : ∀j,0≤v j) :
    ∀ z,0≤renMixWeight u v z := by
  intro z
  cases z with
  | inl i => exact div_nonneg (hu i) (by norm_num)
  | inr j => exact div_nonneg (hv j) (by norm_num)

theorem renMixWeight_total (u : ι→ℝ) (v : κ→ℝ)
    (hu : ∑i,u i=1) (hv : ∑j,v j=1) :
    ∑z,renMixWeight u v z=1 := by
  rw [Fintype.sum_sum_type]
  simp only [renMixWeight,Sum.elim_inl,Sum.elim_inr,←Finset.sum_div,hu,hv]
  norm_num

theorem renFiniteChar_mix (u x : ι→ℝ) (v y : κ→ℝ) (ξ : ℝ) :
    renFiniteChar (renMixWeight u v) (renMixValue x y) ξ =
      (renFiniteChar u x ξ+renFiniteChar v y ξ)/2 := by
  unfold renFiniteChar
  rw [Fintype.sum_sum_type,add_div,Finset.sum_div,Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [renMixWeight,renMixValue]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    simp [renMixWeight,renMixValue]
    ring

/-- A single real moment iteration from Li §3.2, with actual
finite probability laws and an exact product doubling. This is the
algebraic pointwise mixed moment inequality; the integrated
collision flattening estimate remains separate. -/
theorem renFiniteChar_mixedIteration (w x : ι→ℝ) (hw : ∀i,0≤w i)
    (ht : ∑i,w i=1) (r : ℕ) (ξ : ℝ) :
    let u := renDifferenceSumWeight w r
    let a := renDifferenceSumValue x r
    let v := renDifferenceSumWeight (renPairWeight w) r
    let b := renDifferenceSumValue (renPairProd x) r
    let σ := renMixWeight u v
    let z := renMixValue a b
    ‖renFiniteChar (renPairWeight w) (renPairProd x) ξ‖^(4*(2*r^2+r)) ≤
      32*(∑p,σ p * ‖renFiniteChar σ z ξ‖^2 *
        ‖renFiniteChar σ z (ξ*z p)‖^2) := by
  dsimp only
  let u := renDifferenceSumWeight w r
  let a := renDifferenceSumValue x r
  let v := renDifferenceSumWeight (renPairWeight w) r
  let b := renDifferenceSumValue (renPairProd x) r
  let σ := renMixWeight u v
  let z := renMixValue a b
  let f := fun q => ‖renFiniteChar w x q‖
  let g := fun q => ‖renFiniteChar (renPairWeight w) (renPairProd x) q‖
  let F := fun q => ‖renFiniteChar σ z q‖
  have hu : ∀ p,0≤u p := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg w hw) _
  have hv : ∀p,0≤v p := renFiniteSumWeight_nonneg _ (renPairWeight_nonneg _ (renPairWeight_nonneg w hw)) _
  have hF (q : ℝ) : F q=(f q^(2*r)+g q^(2*r))/2 := by
    unfold F σ z
    rw [renFiniteChar_mix]
    change ‖(renFiniteChar u a q + renFiniteChar v b q)/2‖=_
    dsimp only [u,a,v,b]
    rw [renFiniteChar_differenceSum,renFiniteChar_differenceSum]
    rw [←Complex.ofReal_add,←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hf (q : ℝ) : f q^(4*r) ≤ 4*F q^2 := by
    rw [hF]
    have H := pow_nonneg (norm_nonneg (renFiniteChar w x q)) (2*r)
    have H' := pow_nonneg (norm_nonneg (renFiniteChar (renPairWeight w) (renPairProd x) q)) (2*r)
    dsimp [f,g] at *
    rw [show 4*r=2*r*2 by ring,pow_mul]
    nlinarith [mul_nonneg H H',sq_nonneg (‖renFiniteChar (renPairWeight w) (renPairProd x) q‖^(2*r))]
  have hg (q : ℝ) : g q^(4*r) ≤ 4*F q^2 := by
    rw [hF]
    have H := pow_nonneg (norm_nonneg (renFiniteChar w x q)) (2*r)
    have H' := pow_nonneg (norm_nonneg (renFiniteChar (renPairWeight w) (renPairProd x) q)) (2*r)
    dsimp [f,g] at *
    rw [show 4*r=2*r*2 by ring,pow_mul]
    nlinarith [mul_nonneg H H',sq_nonneg (‖renFiniteChar w x q‖^(2*r))]
  change g ξ^(4*(2*r^2+r)) ≤ 32*(∑p,σ p*F ξ^2*F (ξ*z p)^2)
  apply (renFiniteChar_doubleMixedMoment w x hw ht r ξ).trans
  change g ξ^(4*r)*∑p,u p*f (ξ*a p)^(4*r) ≤ _
  rw [Finset.mul_sum,Fintype.sum_sum_type]
  have hterm (p : Fin r→ι×ι) :
      g ξ^(4*r)*(u p*f (ξ*a p)^(4*r)) ≤
        32*(σ (Sum.inl p)*F ξ^2*F (ξ*z (Sum.inl p))^2) := by
    have H := mul_le_mul (hg ξ) (hf (ξ*a p)) (by dsimp [f]; positivity) (by positivity)
    have HH := mul_le_mul_of_nonneg_left H (hu p)
    change _ ≤ 32*(u p/2*F ξ^2*F (ξ*a p)^2)
    nlinarith
  calc
    _ ≤ ∑p,32*(σ (Sum.inl p)*F ξ^2*F (ξ*z (Sum.inl p))^2) := Finset.sum_le_sum fun p _=>hterm p
    _ = 32*(∑p,σ (Sum.inl p)*F ξ^2*F (ξ*z (Sum.inl p))^2) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro p _
      exact mul_nonneg (mul_nonneg (div_nonneg (hv p) (by norm_num)) (sq_nonneg _)) (sq_nonneg _)

end
end Falconer
