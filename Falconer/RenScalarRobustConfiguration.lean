import Falconer.RenScalarRobustClassGraph
import Falconer.RenScalarLiConfiguration

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000
variable {ι ω : Type*} [Fintype ι] [Fintype ω]

/-- A genuine high weighted affine collision produces a robust
projection obstruction, using only the original occupied point
labels and coefficient law. Every good original slope has its own
large graph with small physical projection. No BSG, common rectangle,
ratio selection, or Li growth premise occurs here. -/
theorem renRobustCollision_configuration (w x : ι → ℝ) (u y : ω → ℝ)
    (hw : ∀i,0 ≤ w i) (ht : ∑i,w i=1) (hu : ∀j,0 ≤ u j) (hut : ∑j,u j ≤ 1)
    (J : ℕ) {h η b B κ F : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hη1 : η ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hκ : 0 < κ) (hF : 0 < F)
    (hy : ∀j,b ≤ |y j| ∧ |y j| ≤ B)
    (hsep : ∀i j,i≠j → h ≤ |x i-x j|)
    (hFrostX : ∀r≥h,∀c,renFiniteBallMass w x r c ≤ F*r^κ)
    (hFrostA : ∀r≥h,∀c,renFiniteBallMass u y r c ≤ F*r^κ)
    (hE : 0 < renCollisionMass w x h 0)
    (hTail : ((Fintype.card ι:ℝ)*renDyadicWeightFloor J)^2  <
      renLiCollisionLambda η J*renCollisionMass w x h 0)
    (Hbad : η*renCollisionMass w x h 0  ≤
      ∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0) :
    ∃ (label : ι → Fin (J+1)) (p : Fin (J+1)×Fin (J+1)) (T : Finset ω),
      let E := renCollisionMass w x h 0
      let lam := renLiCollisionLambda η J
      let D := renLiCollisionD b
      let Dg : ℝ := ((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)
      let I := {i : ι // label i=p.1}
      let L := {i : ι // label i=p.2}
      let M := (Fintype.card I:ℝ)
      let N := (Fintype.card L:ℝ)
      let mass := ∑j∈T,u j
      T.Nonempty ∧ lam/5 ≤ mass ∧ 0 < mass ∧
      lam^2/(4*D^2*E) ≤ M ∧ M ≤ 50/(lam*E) ∧
      lam^2/(100*E) ≤ N ∧ N ≤ 10*D/(lam*E) ∧
      (∀r≥h,∀c,((Finset.univ.filter (fun i : I=>|x (i:ι)-c| ≤ r)).card:ℝ)
         ≤  (2*D/lam)*F*r^κ*M) ∧
      (∀r≥h,∀c,((Finset.univ.filter (fun i : L=>|x (i:ι)-c| ≤ r)).card:ℝ)
         ≤  (10/lam)*F*r^κ*N) ∧
      (∀r≥h,∀c,renFiniteBallMass (fun j : ↥T=>u j/mass) (fun j=>y j) r c
         ≤  (5/lam)*F*r^κ) ∧
      ∀ j∈T, ∃ G : Finset (I×L),
        (lam/(32*Dg))*M*N ≤ G.card ∧
        (renBSGBallNum h (G.image (fun q=>x q.1+y j*x q.2):Set ℝ):ℝ) ≤
          (32*Dg/lam)*Real.sqrt (M*N) := by
  let E := renCollisionMass w x h 0
  let lam := renLiCollisionLambda η J
  let D := renLiCollisionD b
  let Dg : ℝ := ((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)
  have hlam : 0 < lam := by unfold lam renLiCollisionLambda; positivity
  have hlam16 : lam ≤ 16 := by
    unfold lam renLiCollisionLambda
    have hJ : 1 ≤ (J+1:ℝ) := by exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have HH := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hJ 4
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [HH,hη1]
  have hD : 0 < D := by
    unfold D renLiCollisionD
    have H := Int.ceil_nonneg (inv_nonneg.mpr hb.le)
    exact_mod_cast (show 0 < (2*⌈b⁻¹⌉+3).toNat by omega)
  have hDg : 0 < Dg := by
    unfold Dg
    have H := Int.ceil_nonneg (show 0 ≤ 2*(2/b+2) by positivity)
    exact_mod_cast (show 0 < (2*⌈2*(2/b+2)⌉+3).toNat by omega)
  obtain ⟨label,hlabel⟩ := renDyadicWeight_partition w hw ht J
  obtain ⟨p,hp1,hp2,hTmass⟩ := renDyadicCollision_good w x u y hw ht hu hut J label hlabel hh hη hE
    (by simpa [renLiCollisionLambda,div_mul_eq_mul_div] using hTail) Hbad
  let T := Finset.univ.filter (fun j=>lam*E ≤ renCollisionMass (renPairMassPart w label p) (renPairAffine x (y j)) h 0)
  have hTmass' : lam/5 ≤ ∑j∈T,u j := by
    have he : lam/5=η/(110*(J+1:ℝ)^4) := by unfold lam renLiCollisionLambda; rw [div_div]; congr 1; ring
    rw [he]
    simpa only [T,lam,E,renLiCollisionLambda,div_mul_eq_mul_div] using hTmass
  let mass := ∑j∈T,u j
  have hmass : 0 < mass := (by positivity : 0 < lam/5).trans_le hTmass'
  have hTn : T.Nonempty := by
    by_contra H
    have he := Finset.not_nonempty_iff_eq_empty.mp H
    unfold mass at hmass
    rw [he,Finset.sum_empty] at hmass
    exact (lt_irrefl _ hmass)
  obtain ⟨j₀,hj₀⟩ := hTn
  have Hbad₀ : lam*E ≤ renCollisionMass (renPairMassPart w label p) (renPairAffine x (y j₀)) h 0 :=
    (mem_filter.mp hj₀).2
  let I := {i : ι // label i=p.1}
  let L := {i : ι // label i=p.2}
  let M := (Fintype.card I:ℝ)
  let N := (Fintype.card L:ℝ)
  obtain ⟨hmassX,hmassY,_,_⟩ := renDyadicClass_mass_size w x hw ht J label hlabel p hp1 hp2
    hh hlam hb (hy j₀).1 hE hsep Hbad₀
  obtain ⟨hMlow,hMhi,hNlow,hNhi⟩ := renDyadicClass_size_two_sided w x hw ht J label hlabel p hp1 hp2
    hh hlam hb (hy j₀).1 hE hsep Hbad₀
  change lam^2/(4*D^2*E) ≤ M at hMlow
  change M ≤ 50/(lam*E) at hMhi
  change lam^2/(100*E) ≤ N at hNlow
  change N ≤ 10*D/(lam*E) at hNhi
  have hMpos : 0 < M := (by positivity : 0 < lam^2/(4*D^2*E)).trans_le hMlow
  have hNpos : 0 < N := (by positivity : 0 < lam^2/(100*E)).trans_le hNlow
  letI : Nonempty I := Fintype.card_pos_iff.mp (by change (0:ℝ) < Fintype.card I at hMpos; exact_mod_cast hMpos)
  letI : Nonempty L := Fintype.card_pos_iff.mp (by change (0:ℝ) < Fintype.card L at hNpos; exact_mod_cast hNpos)
  refine ⟨label,p,T,⟨j₀,hj₀⟩,hTmass',hmass,hMlow,hMhi,hNlow,hNhi,?_,?_,?_,?_⟩
  · intro r hr c
    have H := renDyadicClass_relative_ball w x hw J label hlabel p.1 hp1
      (m:=lam/D) (by positivity) (mul_nonneg hF.le (Real.rpow_nonneg (hh.le.trans hr) _)) hmassX (hFrostX r hr) c
    apply H.trans_eq
    field_simp [hD.ne',hlam.ne']
    ring
  · intro r hr c
    have H := renDyadicClass_relative_ball w x hw J label hlabel p.2 hp2
      (m:=lam/5) (by positivity) (mul_nonneg hF.le (Real.rpow_nonneg (hh.le.trans hr) _)) hmassY (hFrostX r hr) c
    apply H.trans_eq
    field_simp [hlam.ne']
    ring
  · intro r hr c
    have H := renRestrictedIndexBallMass u y hu T hmass (hFrostA r hr) c
    apply H.trans
    calc
      _  ≤  F*r^κ/(lam/5) := div_le_div_of_nonneg_left (mul_nonneg hF.le (Real.rpow_nonneg (hh.le.trans hr) _)) (by positivity) hTmass'
      _ = _ := by field_simp [hlam.ne']; ring
  · intro j hj
    obtain ⟨G,hG,hN⟩ := renDyadicClass_mask_popularGraph w x hw ht J label hlabel p hp1 hp2
      hh hlam hlam16 hE hb hb1 (hy j).1 hsep (mem_filter.mp hj).2
    refine ⟨G,?_,?_⟩
    · have he : lam/(32*Dg)*M*N=M*N/(2*(16/lam)*Dg) := by
        field_simp [hDg.ne',hlam.ne']; ring
      rw [he]
      exact hG
    · apply hN.trans_eq
      field_simp [hlam.ne']
      ring

end
end Falconer
