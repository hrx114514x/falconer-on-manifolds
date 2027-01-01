import Falconer.RenScalarDyadicGood
import Falconer.RenScalarRealBSG

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators Pointwise
open Classical
set_option maxHeartbeats 2000000
variable {ι : Type*} [Fintype ι]

theorem renDyadicClass_mask_BSG (w x : ι→ℝ) (hw : ∀i,0≤w i) (ht : ∑i,w i=1)
    (J : ℕ) (label : ι→Fin (J+1))
    (hlabel : ∀i,if (label i).val=J then w i≤renDyadicWeightFloor J
      else renDyadicWeightFloor ((label i).val+1)<w i ∧ w i≤renDyadicWeightFloor (label i).val)
    (p : Fin (J+1)×Fin (J+1)) (hp1 : p.1.val≠J) (hp2 : p.2.val≠J)
    [Nonempty {i : ι // label i=p.1}] [Nonempty {j : ι // label j=p.2}]
    {h η y b : ℝ} (hh : 0<h) (hη : 0<η) (hη16 : η≤16)
    (hC : 0<renCollisionMass w x h 0)
    (hb : 0<b) (hb1 : b≤1) (hy : b≤|y|)
    (hsep : ∀i j,i≠j→h≤|x i-x j|)
    (H : η*renCollisionMass w x h 0≤
      renCollisionMass (renPairMassPart w label p) (renPairAffine x y) h 0) :
    let K := 16/η
    let D : ℝ := ((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)
    ∃ I : Finset {i : ι // label i=p.1}, ∃ J' : Finset {j : ι // label j=p.2},
      (Fintype.card {i : ι // label i=p.1}:ℝ)/(16*(2*K*D)^2)≤I.card ∧
      (Fintype.card {j : ι // label j=p.2}:ℝ)/(16*(2*K*D)^2)≤J'.card ∧
      (renBSGBallNum h ((I.image (fun i : {i : ι // label i=p.1}=>x (i:ι)):Set ℝ)+y • (J'.image (fun i : {i : ι // label i=p.2}=>x (i:ι)):Set ℝ)):ℝ)≤
        4096*(2*K*D)^8*Real.sqrt ((Fintype.card {i : ι // label i=p.1}:ℝ)*Fintype.card {j : ι // label j=p.2}) := by
  dsimp only
  let K := 16/η
  let h' := b*h/2
  let C' := 2/b
  have hh' : 0<h' := by positivity
  have hK : 1≤K := (le_div_iff₀ hη).mpr (by linarith)
  have hh2 : 2*h'≤h := by dsimp [h']; nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hh.le]
  have hx' : ∀i j : {i : ι // label i=p.1},i≠j→h'≤|x i-x j| := by
    intro i j hij
    apply le_trans (show h'≤h by linarith)
    apply hsep
    exact fun he=>hij (Subtype.ext he)
  have hy' : ∀i j : {i : ι // label i=p.2},i≠j→h'≤|y*x i-y*x j| := by
    intro i j hij
    rw [←mul_sub,abs_mul]
    apply le_trans (show h'≤b*h by dsimp [h']; nlinarith [mul_pos hb hh])
    exact mul_le_mul hy (hsep _ _ (fun he=>hij (Subtype.ext he))) hh.le (abs_nonneg y)
  have H' := renDyadicCollision_unweighted w x hw ht J label hlabel p hp1 hp2 hh hη hC H
  have hch : C'*h'=h := by dsimp [C',h']; field_simp [hb.ne']; ring
  have HE : (((Fintype.card {i : ι // label i=p.1}:ℝ)*
      Fintype.card {j : ι // label j=p.2})^(3/2:ℝ))/K ≤
      renCollisionMass (fun _ : ({i : ι // label i=p.1}×{j : ι // label j=p.2})=>1)
        (fun q=>x q.1+y*x q.2) (C'*h') 0 := by
    rw [hch]
    have e (z : ℝ) : z/K=η/16*z := by dsimp [K]; field_simp [hη.ne']; ring
    rw [e]
    exact H'
  obtain ⟨I,J',hI,hJ,hS⟩ := renApproxAddEnergy_realBSG
    (fun i : {i : ι // label i=p.1}=>x i) (fun j : {j : ι // label j=p.2}=>y*x j)
    hh' hh2 (show 0≤C' by positivity) hK hx' hy' HE
  refine ⟨I,J',hI,hJ,?_⟩
  have hcover : (J'.image (fun j : {j : ι // label j=p.2}=>y*x (j:ι)):Set ℝ)=y • (J'.image (fun j : {j : ι // label j=p.2}=>x (j:ι)):Set ℝ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact ⟨x j,mem_image.mpr ⟨j,hj,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := Set.mem_smul_set.mp hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨j,hj,rfl⟩
  rw [←hcover]
  exact hS

end
end Falconer
