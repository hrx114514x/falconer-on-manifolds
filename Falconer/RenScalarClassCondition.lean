import Falconer.RenScalarDyadicGood

namespace Falconer
noncomputable section
open Finset Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def renCrossPairWeight (u v : ι→ℝ) (q : ι×ι) := u q.1*v q.2

/-- Actual conditional collision estimate for two possibly unnormalized
original sublaws. The second law contributes only its total mass. -/
theorem renAffineCollision_condition (u v x : ι→ℝ) (hu : ∀i,0≤u i) (hv : ∀i,0≤v i)
    {h C : ℝ} (hh : 0<h) (hC : 0≤C) (y : ℝ) :
    renCollisionMass (renCrossPairWeight u v) (renPairAffine x y) (C*h) 0 ≤
      ((2*⌈C⌉+3).toNat:ℝ)*renCollisionMass u x h 0*(∑j,v j)^2 := by
  have H (i j k l : ι) :
      (if |renPairAffine x y (i,j)-renPairAffine x y (k,l)-0|≤C*h
        then renCrossPairWeight u v (i,j)*renCrossPairWeight u v (k,l) else 0) =
      v j*v l * (if |x i-x k-(-y*(x j-x l))|≤C*h then u i*u k else 0) := by
    unfold renPairAffine renCrossPairWeight
    rw [show x i+y*x j-(x k+y*x l)-0=x i-x k-(-y*(x j-x l)) by ring]
    split <;> ring
  unfold renCollisionMass
  simp_rw [Fintype.sum_prod_type]
  simp_rw [H]
  let F := fun i j k l : ι => v j*v l *
      (if |x i-x k-(-y*(x j-x l))|≤C*h then u i*u k else 0)
  have E : (∑ i,∑j,∑k,∑l,F i j k l) =
      ∑j,∑l,v j*v l * renCollisionMass u x (C*h) (-y*(x j-x l)) := by
    calc
      _ = ∑j,∑i,∑k,∑l,F i j k l := Finset.sum_comm
      _ = ∑j,∑i,∑l,∑k,F i j k l := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑j,∑l,∑i,∑k,F i j k l := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := by simp [F,renCollisionMass,Finset.mul_sum]
  change (∑ i,∑j,∑k,∑l,F i j k l) ≤ _
  rw [E]
  let D : ℝ := ((2*⌈C⌉+3).toNat:ℝ)
  calc
    _ ≤ ∑j,∑l,v j*v l*(D*renCollisionMass u x h 0) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left
        (renCollisionMass_shift_bound u x hu hh hC (-y*(x j-x l))) (mul_nonneg (hv j) (hv l))
    _ = _ := by
      change (∑j,∑l,v j*v l*(D*renCollisionMass u x h 0))=D*renCollisionMass u x h 0*(∑j,v j)^2
      simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul]
      ring

theorem renAffineCollision_reverse (u v x : ι→ℝ) {h y : ℝ} (hy : y≠0) :
    renCollisionMass (renCrossPairWeight u v) (renPairAffine x y) h 0 =
      renCollisionMass (renCrossPairWeight v u) (renPairAffine x y⁻¹) (h/|y|) 0 := by
  let e : (ι×ι) ≃ (ι×ι) := Equiv.prodComm _ _
  unfold renCollisionMass
  apply Fintype.sum_equiv e
  intro p
  apply Fintype.sum_equiv e
  intro q
  have hc : |renPairAffine x y p-renPairAffine x y q-0|≤h ↔
      |renPairAffine x y⁻¹ (e p)-renPairAffine x y⁻¹ (e q)-0|≤h/|y| := by
    have hE : renPairAffine x y p-renPairAffine x y q-0=
        y*(renPairAffine x y⁻¹ (e p)-renPairAffine x y⁻¹ (e q)-0) := by
      dsimp [e,Equiv.prodComm,renPairAffine]
      field_simp [hy]
      ring
    rw [hE,abs_mul,le_div_iff₀ (abs_pos.mpr hy)]
    rw [mul_comm |y|]
  by_cases H : |renPairAffine x y p-renPairAffine x y q-0|≤h
  · rw [if_pos H,if_pos (hc.mp H)]
    dsimp [renCrossPairWeight,e,Equiv.prodComm]
    ring
  · rw [if_neg H,if_neg (fun h=>H (hc.mpr h))]

theorem renAffineCollision_class_both (w x : ι→ℝ) (label : ι→κ)
    (hw : ∀i,0≤w i) (p : κ×κ) {h b y : ℝ} (hh : 0<h) (hb : 0<b)
    (hy : b≤|y|) :
    let u := renMassPart w label p.1
    let v := renMassPart w label p.2
    let E := renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0
    E ≤ 5*renCollisionMass u x h 0*(∑j,v j)^2 ∧
    E ≤ ((2*⌈b⁻¹⌉+3).toNat:ℝ)*renCollisionMass v x h 0*(∑i,u i)^2 := by
  dsimp only
  let u := renMassPart w label p.1
  let v := renMassPart w label p.2
  have hu : ∀i,0≤u i := renMassPart_nonneg w label hw _
  have hv : ∀i,0≤v i := renMassPart_nonneg w label hw _
  change renCollisionMass (renCrossPairWeight u v) (renPairAffine x y) h 0≤_ ∧
    renCollisionMass (renCrossPairWeight u v) (renPairAffine x y) h 0≤_
  constructor
  · have H := renAffineCollision_condition u v x hu hv hh (C:=1) (by norm_num) y
    norm_num [Int.toNat] at H
    exact H
  · have hy' : y≠0 := abs_pos.mp (hb.trans_le hy)
    rw [renAffineCollision_reverse u v x hy']
    have hr : h/|y|≤b⁻¹*h := by
      rw [div_eq_mul_inv,mul_comm h]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hb hy) hh.le
    apply (renCollisionMass_mono (renCrossPairWeight v u) _
      (fun q=>mul_nonneg (hv _) (hu _)) hr 0).trans
    exact renAffineCollision_condition v u x hv hu hh (inv_nonneg.mpr hb.le) y⁻¹

end
end Falconer
