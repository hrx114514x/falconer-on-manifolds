import Falconer.RenBranchNormalizedProfile
import Falconer.RenOriginalUniformParentRetain
import Falconer.RenGraphTwoScaleActual

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2500000 in
/-- One actual original branch scale step. Both coarse and deeper
zoom configuration retain quantitative fractions of their own raw
original branch subtree, while the true graph degree ratio pays the
product of the two retained configurations. This is the reusable
same-original-label induction step for the general Ren chain. -/
theorem renGraphBranch_actual_step
    (basis : OrthonormalBasis (Fin d) ℝ Euc)
    (G : Finset (Fin d→ℤ)) (T m a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) (hbm : b ≤ m)
    (br : ℕ→ℕ)
    (hbr : ∀ n < m, ∀ q∈G.image (renBranchAddr T (n+1)),
      2^(br n) ≤ (renBranchDescendants G T n (n+1) q).card ∧
      (renBranchDescendants G T n (n+1) q).card ≤ 2^(br n+1))
    (q : Fin d→ℤ) (qB qC K : ℝ) (hB : 0 ≤ qB) (hC : 0 ≤ qC) (hK : 1 ≤ K)
    (P : Finset (Fin d→ℤ)) (S : Finset (RenGraphNetTube d))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry basis (renDepthRadius (T*(b-a))) qB qC 0 P S F D)
    (hsub : P⊆renBranchNormalizedDescendants G T a b q)
    (hsize : ((renBranchNormalizedDescendants G T a b q).card:ℝ) ≤ K*P.card) :
    let N := T*(b-a)
    let n := T*(b-c)
    let δ := renDepthRadius N
    let Δ := renDepthRadius n
    let δ' := renDepthRadius (T*(c-a))
    let Jp := ((Nat.log 2 P.card+1:ℕ):ℝ)
    let J₀ := ((Nat.log 2 S.card+1:ℕ):ℝ)
    let J₁ := ((Nat.log 2 (P.card*S.card)+1:ℕ):ℝ)
    let A₀ : ℝ := 1+2*(d:ℝ)*(qC+1)+4*d+4*((d:ℝ)*(3*qB+qC))*d
    let A₁ : ℝ := 1+(d:ℝ)*(5+qC)+(2*(d:ℝ)*(qB+1)+(d:ℝ)*(3*qB+qC)+1)*(1+2*d)+d+2*d*(qC+1)
    let Kc := K*Jp*(2:ℝ)^(c-a)*J₀^2
    let Kz := 2*K*Jp*(2:ℝ)^(c-a)*(16*J₀^5*J₁)
    ∃ (Pc : Finset (Fin d→ℤ)) (Sc : Finset (RenGraphNetTube d))
      (Fc : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (Dc : ℕ)
      (z : Fin d→ℤ) (Pz : Finset (Fin d→ℤ)) (Sz : Finset (RenGraphNetTube d))
      (Fz : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (Dz : ℕ),
      renGraphNiceGeometry basis Δ (qB+d*Δ) (qC+qB+5) 0 Pc Sc Fc Dc ∧
      renGraphNiceGeometry basis δ' d (qC+2) 0 Pz Sz Fz Dz ∧
      Pc⊆renBranchNormalizedDescendants G T c b q ∧
      ((renBranchNormalizedDescendants G T c b q).card:ℝ) ≤ Kc*Pc.card ∧
      z∈renBranchDescendants G T c b q ∧
      Pz⊆renBranchNormalizedDescendants G T a c z ∧
      ((renBranchNormalizedDescendants G T a c z).card:ℝ) ≤ Kz*Pz.card ∧
      Sc.card ≤ S.card ∧ Sz.card ≤ S.card ∧ Pc.card ≤ P.card ∧ Pz.card ≤ P.card ∧
      (Sc.card:ℝ)*Sz.card*D ≤ 512*J₀^3*J₁*S.card*Dc*Dz ∧
      (∀ k : ℕ,∀ s Kt : ℝ,0 ≤ s → 1 ≤ Kt →
        renGraphPlateProfile basis δ qC P F D k Kt s →
        renGraphPlateProfile basis Δ (qC+qB+5) Pc Fc Dc k (8*J₀*J₁*Kt*A₀^s) s ∧
        renGraphPlateProfile basis δ' (qC+2) Pz Fz Dz k (64*J₀^3*J₁*Kt*A₁^s) s) := by
  dsimp only
  let N := T*(b-a)
  let n := T*(b-c)
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let δ' := renDepthRadius (T*(c-a))
  let Jp := ((Nat.log 2 P.card+1:ℕ):ℝ)
  let J₀ := ((Nat.log 2 S.card+1:ℕ):ℝ)
  let J₁ := ((Nat.log 2 (P.card*S.card)+1:ℕ):ℝ)
  let G' := renBranchNormalizedDescendants G T a b q
  let π := RenGraphNetTube.coarsePoint (d:=d) 0 δ Δ
  let Rc := renBranchNormalizedDescendants G T c b q
  let L := ((2:ℕ)^(∑ i∈Finset.range (c-a),br (a+i)):ℝ)
  let U := L*(2:ℝ)^(c-a)
  have hL : 0<L := by unfold L; positivity
  have hn : n ≤ N := Nat.mul_le_mul_left T (by omega)
  have hdepth : N-n=T*(c-a) := by unfold N n; rw [←Nat.mul_sub]; congr 1; omega
  have hRc : G'.image π=Rc := by
    simpa [π,G',Rc,δ,Δ,N,n] using renBranchNormalizedDescendants_coarse G T a c b hac hcb q (fun _=>0)
  have hUniform (Q : Fin d→ℤ) (hQ : Q∈G'.image π) :
      L ≤ ((G'.filter fun p=>π p=Q).card:ℝ) ∧ ((G'.filter fun p=>π p=Q).card:ℝ) ≤ U := by
    rw [hRc] at hQ
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hQ
    have hh := renBranchNormalized_fibre_card G T a c b hac hcb q z hz
    dsimp only at hh
    change (G'.filter fun p=>π p=renBranchNormalize T c b q z).card=_ at hh
    rw [hh]
    have hz' : z∈G.image (renBranchAddr T c) := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
    have hCnt := renBranchDescendants_bounds G T m br hbr a (c-a) (by omega)
    rw [Nat.add_sub_of_le hac] at hCnt
    obtain ⟨hl,hu⟩ := hCnt z hz'
    refine ⟨by unfold L; exact_mod_cast hl,?_⟩
    unfold U L
    push_cast
    rw [←pow_add]
    exact_mod_cast hu
  have hG' : G'.Nonempty := hgeom.1.mono hsub
  obtain ⟨P',hPsub,hPn,hPsize,hParentSize,hParentFibre⟩ := renOriginal_uniform_parent_retain G' P π hG' hgeom.1 hsub K L U hK hL hsize hUniform
  have hUL : U/L=(2:ℝ)^(c-a) := by unfold U; field_simp [hL.ne']
  rw [hUL,hRc] at hParentSize
  have hGeom' : renGraphNiceGeometry basis δ qB qC 0 P' S F D :=
    ⟨hPn,hgeom.2.1,fun p hp=>hgeom.2.2.1 p (hPsub hp),hgeom.2.2.2.1,
      fun p hp=>hgeom.2.2.2.2 p (hPsub hp)⟩
  obtain ⟨Pc,Sc,Fc,Dc,Pz,Sz,Fz,Dz,hGc,hPcsub,hScsub,hPcsize,hWitness,hLoc,hPcprof,hPzprof,hPlate⟩ :=
    renGraph_two_scale_actual_zoom basis N n hn qB qC hB hC 0 P' S F D hGeom'
  obtain ⟨Q,hQ⟩ := hGc.1
  have hQraw : Q∈Rc := by rw [←hRc]; exact Finset.image_subset_image (hPsub.trans hsub) (hPcsub hQ)
  obtain ⟨z,hz,hzQ⟩ := Finset.mem_image.mp hQraw
  have hLoc' := hLoc Q hQ
  obtain ⟨hGz,hPzsub,hSzsub,hPzsize,hProduct,hZwit⟩ := hLoc'
  have hRawZoom := renBranchNormalizedDescendants_zoom_fibre G T a c b hac hcb q z 0 hz
  dsimp only at hRawZoom
  rw [hzQ] at hRawZoom
  have hQsub : Pc⊆Rc := by rw [←hRc]; exact hPcsub.trans (Finset.image_subset_image (hPsub.trans hsub))
  have hZsub : Pz Q⊆renBranchNormalizedDescendants G T a c z := by
    rw [←hRawZoom]
    exact hPzsub.trans (Finset.image_subset_image (Finset.filter_subset_filter _ (hPsub.trans hsub)))
  have hrawZ : ((renBranchNormalizedDescendants G T a c z).card:ℝ) ≤ (2*K*Jp*(2:ℝ)^(c-a))*((P'.filter fun p=>π p=Q).card:ℝ) := by
    have hh := hParentFibre Q (hPcsub hQ)
    rw [hUL] at hh
    have hEq : (renBranchNormalizedDescendants G T a c z).card=(G'.filter fun p=>π p=Q).card := by
      rw [←hRawZoom,Finset.card_image_of_injective _ (RenGraphNetTube.zoomPoint_injective _ _ _)]
    rw [hEq]
    exact hh
  have hJ₁ : ((Nat.log 2 (P'.card*S.card)+1:ℕ):ℝ) ≤ J₁ := by
    unfold J₁
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (Finset.card_le_card hPsub))) 1
  have hJ₀ : 0 ≤ J₀ := by positivity
  have hJp : 0 ≤ Jp := by positivity
  have hK0 : 0 ≤ K := by linarith
  have hPc' : (Rc.card:ℝ) ≤ K*Jp*(2:ℝ)^(c-a)*J₀^2*Pc.card := by
    exact hParentSize.trans ((mul_le_mul_of_nonneg_left hPcsize (by positivity)).trans_eq (by ring))
  have hPz' : ((renBranchNormalizedDescendants G T a c z).card:ℝ) ≤ 2*K*Jp*(2:ℝ)^(c-a)*(16*J₀^5*J₁)*(Pz Q).card := by
    exact hrawZ.trans ((mul_le_mul_of_nonneg_left (hPzsize.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ₁ (by positivity)) (Nat.cast_nonneg _)))
      (by positivity)).trans_eq (by ring))
  have hGc' : renGraphNiceGeometry basis Δ (qB+d*Δ) (qC+qB+5) 0 Pc Sc Fc Dc := hGc
  have hGz' : renGraphNiceGeometry basis δ' d (qC+2) 0 (Pz Q) (Sz Q) (Fz Q) (Dz Q) := by
    change renGraphNiceGeometry basis (renDepthRadius (T*(c-a))) d (qC+2) 0 (Pz Q) (Sz Q) (Fz Q) (Dz Q)
    rw [←hdepth]
    exact hGz
  refine ⟨Pc,Sc,Fc,Dc,z,Pz Q,Sz Q,Fz Q,Dz Q,hGc',hGz',hQsub,hPc',hz,hZsub,hPz',?_,?_,?_,?_,?_,?_⟩
  · exact (Finset.card_le_card hScsub).trans Finset.card_image_le
  · exact (Finset.card_le_card hSzsub).trans Finset.card_image_le
  · exact (Finset.card_le_card hPcsub).trans (Finset.card_image_le.trans (Finset.card_le_card hPsub))
  · exact (Finset.card_le_card hPzsub).trans (Finset.card_image_le.trans
      ((Finset.card_filter_le _ _).trans (Finset.card_le_card hPsub)))
  · apply hProduct.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ₁ (by positivity)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · intro k s Kt hs hKt hPlate'
    have hh := hPlate k s Kt hs hKt (fun p hp=>hPlate' p (hPsub hp))
    constructor
    · intro p hp u W hW r hr hr1
      apply (hh.1 p hp u W hW r hr hr1).trans
      gcongr
      exact Real.rpow_nonneg ((renDepthRadius_pos n).le.trans hr) _
    · rw [←hdepth]
      intro p hp u W hW r hr hr1
      apply (hh.2 Q hQ p hp u W hW r hr hr1).trans
      gcongr
      exact Real.rpow_nonneg ((renDepthRadius_pos (N-n)).le.trans hr) _

end
end Falconer
