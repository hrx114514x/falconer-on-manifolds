import Falconer.RenGraphZoomPlate
import Falconer.RenGraphZoomPointCounts
import Falconer.RenParentZoomRatio
import Falconer.RenGraphDualNice

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1800000 in
/-- True local zoom, charging merged tube tags and transporting
all actual retained point and tube profiles on the same family. -/
theorem renGraph_zoom_local_nice
    (b : OrthonormalBasis (Fin d) ℝ E) (N n : ℕ) (hn : n≤N)
    (o : Fin d → ℝ) (Q : Fin d → ℤ) (P : Finset (Fin d → ℤ))
    (T : Finset (RenGraphNetTube d)) (F : (Fin d → ℤ) → Finset (RenGraphNetTube d))
    (D : ℕ) (hD : 0<D) (hP : P.Nonempty)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hparent : ∀ p∈P, RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n) p=Q)
    (hbound : ∀ p∈P, ‖renSampleCellCorner b o (renDepthRadius N) p‖≤B)
    (hcanon : ∀ u∈T, u.canonical ∧ ∀ i, |u.sl (renDepthRadius N) i|≤2)
    (hhit : ∀ p∈P, F p⊆T ∧ (F p).card=D ∧
      ∀ u∈F p, u.hit (renDepthRadius N) (C*renDepthRadius N)
        (RenGraphNetTube.gridPoint o (renDepthRadius N) p)) :
    let δ := renDepthRadius N
    let Δ := renDepthRadius n
    let δ' := renDepthRadius (N-n)
    let a := RenGraphNetTube.gridPoint o Δ Q
    let J : ℝ := (Nat.log 2 T.card+1:ℕ)
    let A : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
    ∃ (Pz : Finset (Fin d → ℤ)) (Tz : Finset (RenGraphNetTube d))
      (Fz : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (Dz : ℕ),
      Pz.Nonempty ∧ 0<Dz ∧ Pz⊆P.image (RenGraphNetTube.zoomPoint N n Q) ∧
      Tz⊆T.image (RenGraphNetTube.zoomTag δ Δ a) ∧
      (P.card:ℝ)≤2*J^2*Pz.card ∧
      ((Tz.card:ℝ)*D≤16*J^2*T.card*Dz) ∧
      (∀ p∈Pz, ‖renSampleCellCorner b 0 δ' p‖≤d) ∧
      (∀ u∈Tz, u.canonical ∧ ∀ i, |u.sl δ' i|≤2) ∧
      (∀ p∈Pz, Fz p⊆Tz ∧ (Fz p).card=Dz ∧
        ∀ u∈Fz p, u.hit δ' ((C+2)*δ') (RenGraphNetTube.gridPoint 0 δ' p) ∧
          ∃ z∈P, ∃ v∈F z, RenGraphNetTube.zoomPoint N n Q z=p ∧
             RenGraphNetTube.zoomTag δ Δ a v=u) ∧
      (∀ s K : ℝ, 0≤s → 1≤K →
        (∀ c r, δ≤r → r≤Δ → (renGraphPointCubeCount b o δ P c r:ℝ)≤K*P.card*(r/Δ)^s) →
        ∀ c r, δ'≤r → r≤1 → (renGraphPointCubeCount b 0 δ' Pz c r:ℝ)≤2*J^2*K*Pz.card*r^s) ∧
      (∀ (m : ℕ) (s K : ℝ), 0≤s → 1≤K →
        (∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
          ∀ r, δ≤r → r≤1 →
          ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(C+1))*δ) c W r (F p)).card:ℝ)≤K*D*r^s) →
        ∀ p∈Pz, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
        ∀ r, δ'≤r →
          ((renGraphLocalPlateTest b δ' ((2*(d:ℝ)*(C+3))*δ') c W r (Fz p)).card:ℝ)≤8*J^2*K*A^s*Dz*r^s) := by
  dsimp only
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let δ' := renDepthRadius (N-n)
  let a := RenGraphNetTube.gridPoint o Δ Q
  let ψ := RenGraphNetTube.zoomPoint N n Q
  let τ := RenGraphNetTube.zoomTag (d:=d) δ Δ a
  let J : ℝ := (Nat.log 2 T.card+1:ℕ)
  let A : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  have hδ : 0<δ := renDepthRadius_pos N
  have hΔ : 0<Δ := renDepthRadius_pos n
  have hδ' : 0<δ' := renDepthRadius_pos (N-n)
  have hΔ1 : Δ≤1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδ'1 : δ'≤1 := by unfold δ' renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hratio : δ/Δ=δ' := RenGraphNetTube.renDepthRadius_ratio N n hn
  have hδe : Δ*δ'=δ := by rw [←hratio]; field_simp [hΔ.ne']
  have hδδ' : δ≤δ' := by rw [←hδe]; simpa using mul_le_mul_of_nonneg_right hΔ1 hδ'.le
  have hA : 1≤A := by dsimp [A]; nlinarith [show 0≤(d:ℝ)*(5+C) by positivity,
    show 0≤(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d) by positivity,
    show 0≤2*(d:ℝ)*(C+1) by positivity,show 0≤(d:ℝ) by positivity]
  have hJ : 1≤J := by dsimp only [J]; push_cast; linarith [show 0≤(Nat.log 2 T.card:ℝ) by positivity]
  have hcoord (p : Fin d → ℤ) (hp : p∈P) : ∀ i, |RenGraphNetTube.gridPoint o δ p i|≤B := by
    intro i
    have hh := abs_real_inner_le_norm (b i) (renSampleCellCorner b o δ p)
    rw [b.norm_eq_one,one_mul,←b.repr_apply_apply] at hh
    exact (by simpa [renSampleCellCorner,renGraphLift_coord] using hh :
      |RenGraphNetTube.gridPoint o δ p i|≤‖renSampleCellCorner b o δ p‖).trans (hbound p hp)
  have hcell (p : Fin d → ℤ) (hp : p∈P) (i : Fin d) :
      a i≤RenGraphNetTube.gridPoint o δ p i ∧ RenGraphNetTube.gridPoint o δ p i<a i+Δ := by
    have hh := renBushAddress_coordinate hΔ o (RenGraphNetTube.gridPoint o δ p) i
    change RenGraphNetTube.gridPoint o Δ (RenGraphNetTube.coarsePoint o δ Δ p) i≤
      RenGraphNetTube.gridPoint o δ p i ∧ RenGraphNetTube.gridPoint o δ p i<
        RenGraphNetTube.gridPoint o Δ (RenGraphNetTube.coarsePoint o δ Δ p) i+Δ at hh
    rw [hparent p hp] at hh
    exact hh
  have hzoomCoord (p : Fin d → ℤ) (hp : p∈P) (i : Fin d) :
      |RenGraphNetTube.gridPoint 0 δ' (ψ p) i|≤1 := by
    rw [RenGraphNetTube.zoomPoint_grid_identity N n hn o Q p i]
    obtain ⟨hl,hu⟩ := hcell p hp i
    change |(RenGraphNetTube.gridPoint o δ p i-a i)/Δ|≤1
    rw [abs_div,abs_of_pos hΔ,div_le_iff₀ hΔ,one_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  have ha : ∀ i, |a i|≤B+1 := by
    obtain ⟨p,hp⟩ := hP
    intro i
    obtain ⟨hl,hu⟩ := hcell p hp i
    have h2 : |a i-RenGraphNetTube.gridPoint o δ p i|≤Δ := by apply abs_le.mpr; constructor <;> linarith
    have h3 := abs_add_le (a i-RenGraphNetTube.gridPoint o δ p i) (RenGraphNetTube.gridPoint o δ p i)
    rw [sub_add_cancel] at h3
    linarith [hcoord p hp i]
  obtain ⟨P',Tz,F',Dz,hP',hDz,hPsub,hTzsub,hPsize,hF',hratioCount,hprof⟩ :=
    ren_parent_zoom_ratio P T F τ D hP hD (fun p hp=>⟨(hhit p hp).1,(hhit p hp).2.1⟩)
  let Pz := P'.image ψ
  have hPz : Pz.Nonempty := hP'.image _
  have hPzcard : Pz.card=P'.card := Finset.card_image_of_injective _ (RenGraphNetTube.zoomPoint_injective N n Q)
  have hrepex (p : Fin d → ℤ) : ∃ z : Fin d → ℤ, p∈Pz → z∈P' ∧ ψ z=p := by
    by_cases hp : p∈Pz
    · obtain ⟨z,hz,h⟩ := Finset.mem_image.mp hp
      exact ⟨z,fun _ => ⟨hz,h⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose rep hrep using hrepex
  let Fz := fun p => F' (rep p)
  refine ⟨Pz,Tz,Fz,Dz,hPz,hDz,?_,hTzsub,?_,hratioCount,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image_of_mem _ (hPsub hz)
  · rw [hPzcard]
    exact hPsize
  · intro p hp
    obtain ⟨hz,he⟩ := hrep p hp
    rw [←he]
    simpa [renSampleCellCorner] using renGraphLift_coord_bound b _ (by norm_num) (hzoomCoord (rep p) (hPsub hz))
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hTzsub hu)
    exact ⟨RenGraphNetTube.zoomTag_canonical δ Δ a v,
      RenGraphNetTube.zoomTag_dyadic_sl_bound N n hn a v (hcanon v hv).2⟩
  · intro p hp
    have hz := (hrep p hp).1
    have he := (hrep p hp).2
    have hf := hF' (rep p) hz
    refine ⟨hf.1,hf.2.1,?_⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hf.2.2 hu)
    have hzP := hPsub hz
    constructor
    · rw [←he]
      exact RenGraphNetTube.zoomTag_zoomPoint_hit N n hn o Q (rep p) v C (hparent _ hzP)
        ((hhit _ hzP).2.2 v hv)
    · exact ⟨rep p,hzP,v,hv,he,rfl⟩
  · intro s K hs hK hpoint c r hr hr1
    change (renGraphPointCubeCount b 0 δ' (P'.image ψ) c r:ℝ)≤_
    rw [renGraph_zoom_cube_count b N n hn o Q P' c r]
    have hsub : (renGraphPointCubeCount b o δ P' (fun i=>a i+Δ*c i) (Δ*r):ℝ)≤
        renGraphPointCubeCount b o δ P (fun i=>a i+Δ*c i) (Δ*r) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hPsub)
    have hrδ : δ≤Δ*r := by rw [←hδe]; exact mul_le_mul_of_nonneg_left hr hΔ.le
    have hrΔ : Δ*r≤Δ := by simpa using mul_le_mul_of_nonneg_left hr1 hΔ.le
    have hh := hpoint (fun i=>a i+Δ*c i) (Δ*r) hrδ hrΔ
    rw [show Δ*r/Δ=r by field_simp] at hh
    have hrpos := hδ'.trans_le hr
    calc
      _ ≤ _ := hsub
      _ ≤ _ := hh
      _ ≤ K*(2*J^2*P'.card)*r^s := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPsize (by linarith)) (Real.rpow_nonneg hrpos.le _)
      _ = _ := by rw [hPzcard]; ring
  · intro m s K hs hK hplate p hp c W hW r hr
    let z := rep p
    have hz := (hrep p hp).1
    have hzP := hPsub hz
    have hzδ : δ≤r := hδδ'.trans hr
    have hrpos := hδ'.trans_le hr
    let V := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b δ')
      (u.physicalAxis b δ') (2*(d:ℝ)*(C+3)*δ') Wᗮ.orthogonalProjection c r
    let H := fun v : RenGraphNetTube d => renPlateTubeInside (v.physicalPerpAnchor b δ)
      (v.physicalAxis b δ) (2*(d:ℝ)*(C+1)*δ) Wᗮ.orthogonalProjection
      (renGraphLift b a+Δ • c) (A*r)
    have hpull : ∀ v∈F z, V (τ v) → H v := by
      intro v hv hV
      have hAf := RenGraphNetTube.anchor_norm_from_hit b hδ hB hC v
        (RenGraphNetTube.gridPoint o δ z) (hcoord z hzP) (hcanon v ((hhit z hzP).1 hv)).2
        ((hhit z hzP).2.2 v hv)
      have hAf' : ‖v.physicalAnchor b δ‖≤(d:ℝ)*(3*B+C) := hAf.trans
        (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hδ1 hC]) (Nat.cast_nonneg _))
      have hvhit := RenGraphNetTube.zoomTag_zoomPoint_hit N n hn o Q z v C (hparent z hzP)
        ((hhit z hzP).2.2 v hv)
      have hZ := RenGraphNetTube.anchor_norm_from_hit b hδ' (by norm_num : 0≤(1:ℝ)) (by positivity : 0≤C+2)
        (τ v) (RenGraphNetTube.gridPoint 0 δ' (ψ z)) (hzoomCoord z hzP)
        (RenGraphNetTube.zoomTag_dyadic_sl_bound N n hn a v (hcanon v ((hhit z hzP).1 hv)).2) hvhit
      have hZ' : ‖(τ v).physicalAnchor b δ'‖≤(d:ℝ)*(5+C) :=
        hZ.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hδ'1 (by positivity : 0≤C+2)]) (Nat.cast_nonneg _))
      change renPlateTubeInside ((τ v).physicalPerpAnchor b δ') ((τ v).physicalAxis b δ')
        (2*(d:ℝ)*(C+3)*δ') Wᗮ.orthogonalProjection c r at hV
      rw [←hratio] at hZ' hV
      exact RenGraphNetTube.zoomTag_plate_pullback b hδ hΔ hΔ1 (by rwa [hratio])
        (B:=B+1) (Bf:=(d:ℝ)*(3*B+C)) (Bz:=(d:ℝ)*(5+C))
        (Cf:=2*(d:ℝ)*(C+1)) (ez:=2*(d:ℝ)*(C+3)*(δ/Δ))
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        a v (ha _) (hcanon v ((hhit z hzP).1 hv)).2 hAf' hZ' c W hV
    have hcount : (((F z).filter H).card:ℝ)≤(K*(A*r)^s)*D := by
      have hAr : r≤A*r := by simpa using mul_le_mul_of_nonneg_right hA hrpos.le
      by_cases hsmall : A*r≤1
      · have hh := hplate z hzP (renGraphLift b a+Δ • c) W hW (A*r) (hzδ.trans hAr) hsmall
        change (((F z).filter H).card:ℝ)≤_ at hh
        exact hh.trans_eq (by ring)
      · have hh : (((F z).filter H).card:ℝ)≤D := by
          rw [←(hhit z hzP).2.1]
          exact_mod_cast Finset.card_filter_le (F z) H
        have hK' : 1≤K*(A*r)^s := one_le_mul_of_one_le_of_one_le hK
          (Real.one_le_rpow (le_of_not_ge hsmall) hs)
        exact hh.trans (by simpa using (mul_le_mul_of_nonneg_right hK' (Nat.cast_nonneg D)))
    have hh := hprof z hz V H (K*(A*r)^s) (by positivity) hpull hcount
    change ((renGraphLocalPlateTest b δ' (2*(d:ℝ)*(C+3)*δ') c W r (Fz p)).card:ℝ)≤_ at hh
    exact hh.trans_eq (by rw [Real.mul_rpow (by linarith : 0≤A) hrpos.le]; ring)

end
end Falconer
