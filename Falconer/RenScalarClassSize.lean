import Falconer.RenScalarClassCondition
import Falconer.RenScalarApproxAddEnergy

namespace Falconer
noncomputable section
open Finset Set Metric
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

theorem renSeparated_ball_card (x : ι→ℝ) {h : ℝ} (hh : 0<h)
    (hx : ∀i j,i≠j→h≤|x i-x j|) (c : ℝ) :
    (Finset.univ.filter (fun i=>|x i-c|≤h)).card≤5 := by
  let S := Finset.univ.filter (fun i=>|x i-c|≤h)
  let z := fun i=>⌊x i/h⌋
  have hz : Function.Injective z := renFloor_injective_of_separated x hh hx
  have hsub : S.image z ⊆ Finset.Icc (⌊c/h⌋-2) (⌊c/h⌋+2) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have H := TranslatedBinCollision.translatedOffset_mem (s:=x i) (t:=c) (a:=0)
      hh (C:=1) (by norm_num) (by simpa using (mem_filter.mp hi).2)
    unfold TranslatedBinCollision.offsets TranslatedBinCollision.binIndex at H
    norm_num at H
    rw [Finset.mem_Icc]
    dsimp [z]
    omega
  have H := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hz,Int.card_Icc] at H
  have he : ((⌊c/h⌋+2)+1-(⌊c/h⌋-2)).toNat=5 := by omega
  rw [he] at H
  exact H

theorem renSeparated_ball_mass (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h U : ℝ} (hh : 0<h) (hU : 0≤U) (hwU : ∀i,w i≤U)
    (hx : ∀i j,i≠j→h≤|x i-x j|) (c : ℝ) :
    renFiniteBallMass w x h c≤5*U := by
  unfold renFiniteBallMass
  rw [←Finset.sum_filter]
  calc
    _ ≤ ∑_i∈Finset.univ.filter (fun i=>|x i-c|≤h),U := Finset.sum_le_sum fun i _=>hwU i
    _ = ((Finset.univ.filter (fun i=>|x i-c|≤h)).card:ℝ)*U := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast renSeparated_ball_card x hh hx c) hU

theorem renSeparated_collision_weight_ceiling (w x : ι→ℝ) (hw : ∀i,0≤w i)
    {h U : ℝ} (hh : 0<h) (hU : 0≤U) (hwU : ∀i,w i≤U)
    (ht : ∑i,w i≤1) (hx : ∀i j,i≠j→h≤|x i-x j|) :
    renCollisionMass w x h 0≤5*U := by
  unfold renCollisionMass
  calc
    _ = ∑i,w i*renFiniteBallMass w x h (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold renFiniteBallMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases H : |x i-x j|≤h
      · have H' : |x j-x i|≤h := by simpa [abs_sub_comm] using H
        simp [H,H',sub_zero]
      · have H' : ¬|x j-x i|≤h := by simpa [abs_sub_comm] using H
        simp [H,H',sub_zero]
    _ ≤ ∑i,w i*(5*U) := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
      (renSeparated_ball_mass w x hw hh hU hwU hx (x i)) (hw i)
    _ ≤ _ := by rw [←Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (one_mul _)

/-- A genuine selected affine collision forces both class masses
large and both class cardinalities small. Constants come from the two
conditional collision estimates and separation only. -/
theorem renDyadicClass_mass_size (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (p : Fin (J+1)×Fin (J+1)) (hp1 : p.1.val≠J) (hp2 : p.2.val≠J)
    {h η y b : ℝ} (hh : 0<h) (hη : 0<η) (hb : 0<b) (hy : b≤|y|)
    (hC : 0<renCollisionMass w x h 0)
    (hsep : ∀i j,i≠j→h≤|x i-x j|)
    (H : η*renCollisionMass w x h 0 ≤
      renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0) :
    let D := ((2*⌈b⁻¹⌉+3).toNat:ℝ)
    η/D ≤ ∑i,renMassPart w label p.1 i ∧
    η/5 ≤ ∑i,renMassPart w label p.2 i ∧
    η*renCollisionMass w x h 0*(Fintype.card {i : ι // label i=p.1}:ℝ)≤50 ∧
    η*renCollisionMass w x h 0*(Fintype.card {i : ι // label i=p.2}:ℝ)≤10*D := by
  dsimp only
  let D := ((2*⌈b⁻¹⌉+3).toNat:ℝ)
  let u := renMassPart w label p.1
  let v := renMassPart w label p.2
  let m := ∑i,u i
  let n := ∑i,v i
  let E := renCollisionMass w x h 0
  let U := renDyadicWeightFloor p.1.val
  let V := renDyadicWeightFloor p.2.val
  let M := (Fintype.card {i : ι // label i=p.1}:ℝ)
  let N := (Fintype.card {i : ι // label i=p.2}:ℝ)
  have hD : 0 < D := by
    dsimp [D]
    have H := Int.ceil_nonneg (inv_nonneg.mpr hb.le)
    exact_mod_cast (show 0<(2*⌈b⁻¹⌉+3).toNat by omega)
  have hu : ∀i,0≤u i := renMassPart_nonneg w label hw _
  have hv : ∀i,0≤v i := renMassPart_nonneg w label hw _
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _=>hu i
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _=>hv i
  have hm1 : m≤1 := by rw [←ht]; exact Finset.sum_le_sum fun i _=>renMassPart_le w label hw _ _
  have hn1 : n≤1 := by rw [←ht]; exact Finset.sum_le_sum fun i _=>renMassPart_le w label hw _ _
  obtain ⟨H1,H2⟩ := renAffineCollision_class_both w x label hw p hh hb hy
  have H1' : η*E≤5*renCollisionMass u x h 0*n^2 := H.trans H1
  have H2' : η*E≤D*renCollisionMass v x h 0*m^2 := H.trans H2
  have hEu : renCollisionMass u x h 0≤E := by
    simpa using renCollisionMass_weight_bound u w x hu hw (C:=1) (by norm_num)
      (fun i=>by simpa using renMassPart_le w label hw p.1 i) h 0
  have hEv : renCollisionMass v x h 0≤E := by
    simpa using renCollisionMass_weight_bound v w x hv hw (C:=1) (by norm_num)
      (fun i=>by simpa using renMassPart_le w label hw p.2 i) h 0
  have hn2 : n^2≤ n := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hn1)]
  have hm2 : m^2≤ m := by nlinarith [mul_nonneg hm (sub_nonneg.mpr hm1)]
  have Hm : η/D≤ m := by
    apply (div_le_iff₀ hD).mpr
    apply le_of_mul_le_mul_right _ hC
    have H' := H2'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hEv hD.le) hm2 (sq_nonneg _) (by positivity))
    nlinarith
  have Hn : η/5≤ n := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<5)).mpr
    apply le_of_mul_le_mul_right _ hC
    have H' := H1'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hEu (by norm_num)) hn2 (sq_nonneg _) (by positivity))
    nlinarith
  have hU : 0<U := renDyadicWeightFloor_pos _
  have hV : 0<V := renDyadicWeightFloor_pos _
  have huU (i : ι) : u i≤U := by
    unfold u renMassPart
    split
    · have H' := hlabel i
      rw [‹label i=p.1›,if_neg hp1] at H'
      exact H'.2
    · exact hU.le
  have hvV (i : ι) : v i≤V := by
    unfold v renMassPart
    split
    · have H' := hlabel i
      rw [‹label i=p.2›,if_neg hp2] at H'
      exact H'.2
    · exact hV.le
  have Hu : renCollisionMass u x h 0≤5*U := renSeparated_collision_weight_ceiling u x hu hh hU.le huU hm1 hsep
  have Hv : renCollisionMass v x h 0≤5*V := renSeparated_collision_weight_ceiling v x hv hh hV.le hvV hn1 hsep
  have HUs : η*E≤25*U := by
    apply H1'.trans
    have Hn' : n^2≤1 := hn2.trans hn1
    exact (mul_le_mul (mul_le_mul_of_nonneg_left Hu (by norm_num)) Hn' (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have HVs : η*E≤5*D*V := by
    apply H2'.trans
    have Hm' : m^2≤1 := hm2.trans hm1
    exact (mul_le_mul (mul_le_mul_of_nonneg_left Hv hD.le) Hm' (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hUM := (renDyadicWeight_class_upper w x hw ht J label hlabel p.1 hp1 hh.le).1
  have hVN := (renDyadicWeight_class_upper w x hw ht J label hlabel p.2 hp2 hh.le).1
  change U*M≤2 at hUM
  change V*N≤2 at hVN
  refine ⟨Hm,Hn,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right HUs (by positivity : 0≤M)).trans (by nlinarith [hUM])
  · exact (mul_le_mul_of_nonneg_right HVs (by positivity : 0≤N)).trans (by nlinarith [mul_le_mul_of_nonneg_left hVN (by positivity : 0≤5*D)])

end
end Falconer
