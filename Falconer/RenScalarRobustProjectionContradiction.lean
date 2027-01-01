import Falconer.RenScalarPlanarProduct
import Falconer.RenHePlanarRobustHook
import Falconer.RenScalarRobustConfiguration

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 250000
local notation "E2" => EuclideanSpace ℝ (Fin 2)
universe u v
variable {ι : Type u} {ω : Type v} [Fintype ι] [Fintype ω]

/-- Actual robust projection contradiction against the original weighted
high-collision hypothesis. Everything except the explicitly independent
uniform rank-one projection statement is elementary geometry, finite
weighted extraction, or an exact numerical budget. -/
theorem renRobustCollision_contradiction (w x : ι → ℝ) (u y : ω → ℝ)
    (hw : ∀i,0 ≤ w i) (ht : ∑i,w i=1) (hu : ∀j,0 ≤ u j) (hut : ∑j,u j ≤ 1)
    (J : ℕ) {h η b B R S κ F αmin αmax ε : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hη1 : η ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hB : 1 ≤ B) (hS : 0 < S) (hRS : 2*R ≤ S) (hκ : 0 < κ) (hF : 0 < F) (hε : 0 < ε)
    (hy : ∀j,b ≤ |y j| ∧ |y j| ≤ B) (hx : ∀i,|x i| ≤ R)
    (hsep : ∀i j,i≠j → h ≤ |x i-x j|)
    (hFrostX : ∀r≥h,∀c,renFiniteBallMass w x r c ≤ F*r^κ)
    (hFrostA : ∀r≥h,∀c,renFiniteBallMass u y r c ≤ F*r^κ)
    (hE : 0 < renCollisionMass w x h 0)
    (hTail : ((Fintype.card ι:ℝ)*renDyadicWeightFloor J)^2  <
      renLiCollisionLambda η J*renCollisionMass w x h 0)
    (Hbad : η*renCollisionMass w x h 0  ≤
      ∑j,u j*renCollisionMass (renPairWeight w) (renPairAffine x (y j)) h 0)
    (hLower : let δ:=h/(4*S)
      let lam:=renLiCollisionLambda η J
      let D:=renLiCollisionD b
      δ^(-αmin) ≤ (lam/(2*D*F*h^κ))*(lam/(10*F*h^κ)))
    (hUpper : let δ:=h/(4*S)
      let lam:=renLiCollisionLambda η J
      let D:=renLiCollisionD b
      let E:=renCollisionMass w x h 0
      (50/(lam*E))*(10*D/(lam*E)) ≤ δ^(-αmax))
    (hPointCap : (2*renLiCollisionD b/renLiCollisionLambda η J)*F*(4*S)^κ  ≤  (h/(4*S))^(-ε))
    (hDirectionCap : (5/renLiCollisionLambda η J)*F*(renPlanarSchubertCost B+4*S)^κ  ≤  (h/(4*S))^(-ε))
    (hGraph : 128*((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)/renLiCollisionLambda η J  <  (h/(4*S))^(-ε))
    (hProjection : let δ:=h/(4*S)
      ∀ (K : Finset E2) (ω' : Type v) [Fintype ω'] (v : ω' → E2) (u' : ω' → ℝ),
      (∀ p∈K,‖p‖ ≤ 1)  →  (∀j,‖v j‖=1)  →  (∀j,0 ≤ u' j)  →  (∑j,u' j=1)  →
      δ^(-αmin) ≤ (renBSGBallNum δ (K:Set E2):ℝ)  →
      (renBSGBallNum δ (K:Set E2):ℝ) ≤ δ^(-αmax)  →
      (∀ r≥δ,∀c:E2,
        (renBSGBallNum δ (↑(K.filter (fun p=>dist p c ≤ r)):Set E2):ℝ) ≤
          δ^(-ε)*r^κ*renBSGBallNum δ (K:Set E2))  →
      (∀ r≥δ,∀ v':E2,‖v'‖=1  →
        (∑j,if |renPlanarDet (v j) v'| ≤ r then u' j else 0) ≤ δ^(-ε)*r^κ)  →
      ∃ j : ω', ∀ G⊆K,
        δ^ε*(renBSGBallNum δ (K:Set E2):ℝ) ≤ renBSGBallNum δ (G:Set E2)  →
        δ^(-ε)*Real.sqrt (renBSGBallNum δ (K:Set E2):ℝ) ≤
          (renBSGBallNum δ (G.image (renPlanarProjection (v j)):Set ℝ):ℝ)) : False := by
  let δ:=h/(4*S)
  let E:=renCollisionMass w x h 0
  let lam:=renLiCollisionLambda η J
  let D:=renLiCollisionD b
  let Dg : ℝ := ((2*⌈2*(2/b+2)⌉+3).toNat:ℝ)
  have hδ : 0 < δ := by positivity
  have hlam : 0 < lam := by unfold lam renLiCollisionLambda; positivity
  have hD : 0 < D := by
    unfold D renLiCollisionD
    have H := Int.ceil_nonneg (inv_nonneg.mpr hb.le)
    exact_mod_cast (show 0<(2*⌈b⁻¹⌉+3).toNat by omega)
  have hDg : 0 < Dg := by
    unfold Dg
    have H := Int.ceil_nonneg (show 0 ≤ 2*(2/b+2) by positivity)
    exact_mod_cast (show 0 < (2*⌈2*(2/b+2)⌉+3).toNat by omega)
  obtain ⟨label,p,T,H⟩ := renRobustCollision_configuration w x u y hw ht hu hut J hh hη hη1 hb hb1
    hκ hF hy hsep hFrostX hFrostA hE hTail Hbad
  obtain ⟨hTn,hTmass,hmass,hMlow,hMhi,hNlow,hNhi,hXcap,hYcap,hUcap,hG⟩ := H
  let I := {i : ι // label i=p.1}
  let L := {i : ι // label i=p.2}
  let M := (Fintype.card I:ℝ)
  let N := (Fintype.card L:ℝ)
  let mass := ∑j∈T,u j
  let X : I → ℝ := fun i=>x i
  let Y : L → ℝ := fun i=>x i
  have hMpos : 0 < M := (by positivity : 0 < lam^2/(4*D^2*E)).trans_le hMlow
  have hNpos : 0 < N := (by positivity : 0 < lam^2/(100*E)).trans_le hNlow
  letI : Nonempty I := Fintype.card_pos_iff.mp (by change (0:ℝ) < Fintype.card I at hMpos; exact_mod_cast hMpos)
  letI : Nonempty L := Fintype.card_pos_iff.mp (by change (0:ℝ) < Fintype.card L at hNpos; exact_mod_cast hNpos)
  let i₀ : I := Classical.choice inferInstance
  let j₀ : L := Classical.choice inferInstance
  have hXsep : ∀i j : I,i≠j → h ≤ |X i-X j| := fun i j hne=>hsep _ _ (fun he=>hne (Subtype.ext he))
  have hYsep : ∀i j : L,i≠j → h ≤ |Y i-Y j| := fun i j hne=>hsep _ _ (fun he=>hne (Subtype.ext he))
  have hM' : lam/(2*D*F*h^κ) ≤ M := by
    have H' := hXcap h le_rfl (X i₀)
    have Hcount : (1:ℝ) ≤ ((Finset.univ.filter (fun i : I=>|X i-X i₀| ≤ h)).card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i₀,mem_filter.mpr ⟨mem_univ _,by simpa using hh.le⟩⟩
    have H'' := Hcount.trans H'
    change 1 ≤ (2*D/lam)*F*h^κ*M at H''
    apply (div_le_iff₀ (by positivity)).mpr
    have Hmul := mul_le_mul_of_nonneg_left H'' hlam.le
    rw [mul_one] at Hmul
    exact Hmul.trans_eq (by field_simp [hlam.ne']; ring)
  have hN' : lam/(10*F*h^κ) ≤ N := by
    have H' := hYcap h le_rfl (Y j₀)
    have Hcount : (1:ℝ) ≤ ((Finset.univ.filter (fun i : L=>|Y i-Y j₀| ≤ h)).card:ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨j₀,mem_filter.mpr ⟨mem_univ _,by simpa using hh.le⟩⟩
    have H'' := Hcount.trans H'
    change 1 ≤ (10/lam)*F*h^κ*N at H''
    apply (div_le_iff₀ (by positivity)).mpr
    have Hmul := mul_le_mul_of_nonneg_left H'' hlam.le
    field_simp [hlam.ne'] at Hmul
    nlinarith
  let K := (Finset.univ : Finset (I×L)).image (renPlanarProductPoint S X Y)
  let v := fun j : ↥T=>renPlanarSlopeAxis (y j)
  let u' := fun j : ↥T=>u j/mass
  have hu' : ∀j,0 ≤ u' j := fun j=>div_nonneg (hu _) hmass.le
  have hut' : ∑j,u' j=1 := by
    unfold u'
    rw [←Finset.sum_div]
    change (∑j∈T.attach,u (j:ω))/mass=1
    rw [Finset.sum_attach,div_self hmass.ne']
  have hKcard : (renBSGBallNum δ (K:Set E2):ℝ)=M*N := by
    unfold K δ
    rw [renPlanarProduct_cover_eq hS hh X Y hXsep hYsep,Finset.card_univ,Fintype.card_prod,Nat.cast_mul]
  have hKnorm (p : E2) (hp : p∈K) : ‖p‖ ≤ 1 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact renPlanarProductPoint_norm hS hRS X Y (fun i=>hx i) (fun i=>hx i) q
  have hKlo : δ^(-αmin) ≤ (renBSGBallNum δ (K:Set E2):ℝ) := by
    rw [hKcard]
    exact hLower.trans (mul_le_mul hM' hN' (by positivity) hMpos.le)
  have hKhi : (renBSGBallNum δ (K:Set E2):ℝ) ≤ δ^(-αmax) := by
    rw [hKcard]
    exact (mul_le_mul hMhi hNhi hNpos.le (by positivity)).trans hUpper
  have hKcap (r : ℝ) (hr : δ ≤ r) (c : E2) :
      (renBSGBallNum δ (↑(K.filter (fun p=>dist p c ≤ r)):Set E2):ℝ)
         ≤ δ^(-ε)*r^κ*renBSGBallNum δ (K:Set E2) := by
    have H := renPlanarProduct_ball_cap hS hh X Y hXsep hYsep
      (C:=(2*D/lam)*F) (α:=κ) (fun r hr c=>by simpa [mul_assoc] using hXcap r hr c) r hr c
    rw [hKcard]
    apply H.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPointCap
      (Real.rpow_nonneg (hδ.le.trans hr) _)) (by positivity)
  have hVcap (r : ℝ) (hr : δ ≤ r) (c : E2) (hc : ‖c‖=1) :
      (∑j,if |renPlanarDet (v j) c| ≤ r then u' j else 0) ≤ δ^(-ε)*r^κ := by
    have H := renPlanarSchubert_probability u' (fun j : ↥T=>y j) hu' hB hS hh
      (F:=5/lam*F) (α:=κ) (by positivity) (fun j=>(hy j).2)
      (fun r hr c=>hUcap r hr c) r hr c hc
    exact H.trans (mul_le_mul_of_nonneg_right hDirectionCap (Real.rpow_nonneg (hδ.le.trans hr) _))
  obtain ⟨j,hj⟩ := hProjection K ↥T v u' hKnorm (fun j=>renPlanarSlopeAxis_unit _) hu' hut'
    hKlo hKhi hKcap hVcap
  obtain ⟨G,hGcard,hGproj⟩ := hG j j.property
  let P := G.image (renPlanarProductPoint S X Y)
  have hPsub : P⊆K := Finset.image_subset_image (Finset.subset_univ G)
  have hPcard : (renBSGBallNum δ (P:Set E2):ℝ)=G.card := by exact_mod_cast renPlanarProduct_cover_eq hS hh X Y hXsep hYsep G
  have hGraph' : 128*Dg/lam  <  δ^(-ε) := hGraph
  have hGdensity : δ^ε ≤ lam/(32*Dg) := by
    have Hsmall : 32*Dg/lam≤δ^(-ε) := (div_le_div_of_nonneg_right (by linarith) hlam.le).trans hGraph'.le
    rw [Real.rpow_neg hδ.le] at Hsmall
    have H := inv_anti₀ (show 0<32*Dg/lam by positivity) Hsmall
    rw [inv_inv,inv_div] at H
    exact H
  have hPsize : δ^ε*(renBSGBallNum δ (K:Set E2):ℝ) ≤ renBSGBallNum δ (P:Set E2) := by
    rw [hKcard,hPcard]
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGdensity hMpos.le) hNpos.le).trans hGcard
  have Hlow := hj P hPsub hPsize
  rw [hKcard] at Hlow
  have Hup := renPlanarProduct_projection (a:=y j) hS hh X Y G
  have Hup' : (renBSGBallNum δ (P.image (renPlanarProjection (v j)):Set ℝ):ℝ) ≤
      4*((32*Dg/lam)*Real.sqrt (M*N)) := by
    apply (show (renBSGBallNum δ (P.image (renPlanarProjection (v j)):Set ℝ):ℝ) ≤
      4*renBSGBallNum h (G.image (fun q=>X q.1+y j*Y q.2):Set ℝ) by exact_mod_cast Hup).trans
    exact mul_le_mul_of_nonneg_left hGproj (by norm_num)
  have H := Hlow.trans Hup'
  have Hlt := mul_lt_mul_of_pos_right hGraph' (Real.sqrt_pos.mpr (mul_pos hMpos hNpos))
  change δ^(-ε)*Real.sqrt (M*N)≤4*((32*Dg/lam)*Real.sqrt (M*N)) at H
  rw [show 4*(32*Dg/lam*Real.sqrt (M*N))=128*Dg/lam*Real.sqrt (M*N) by ring] at H
  exact (not_lt_of_ge H) Hlt

end
end Falconer
