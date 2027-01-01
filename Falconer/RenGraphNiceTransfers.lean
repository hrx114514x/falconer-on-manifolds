import Falconer.RenGraphCoarsePlate
import Falconer.RenGraphDualNice

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Separate the exact geometry of a graph nice configuration from
its quantitatively chosen Frostman profiles. -/
def renGraphNiceGeometry (b : OrthonormalBasis (Fin d) ℝ E)
    (δ B C : ℝ) (o : Fin d → ℝ) (P : Finset (Fin d → ℤ))
    (T : Finset (RenGraphNetTube d)) (F : (Fin d → ℤ) → Finset (RenGraphNetTube d))
    (D : ℕ) : Prop :=
    P.Nonempty ∧ 0<D ∧
    (∀ p∈P, ‖renSampleCellCorner b o δ p‖≤B) ∧
    (∀ u∈T, u.canonical ∧ ∀ i, |u.sl δ i|≤2) ∧
    ∀ p∈P, F p⊆T ∧ (F p).card=D ∧
      ∀ u∈F p, u.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p)

def renGraphPointProfile (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (K s : ℝ) : Prop :=
  ∀ c r, δ≤r → r≤1 → (renGraphPointCubeCount b o δ P c r:ℝ)≤K*P.card*r^s

def renGraphPlateProfile (b : OrthonormalBasis (Fin d) ℝ E) (δ C : ℝ)
    (P : Finset (Fin d → ℤ)) (F : (Fin d → ℤ) → Finset (RenGraphNetTube d))
    (D rank : ℕ) (K s : ℝ) : Prop :=
  ∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=rank →
    ∀ r, δ≤r → r≤1 →
    ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(C+1))*δ) c W r (F p)).card:ℝ)≤K*D*r^s

theorem renGraph_pointProfile_sub (b : OrthonormalBasis (Fin d) ℝ E)
    (δ : ℝ) (o : Fin d → ℝ) (P P' : Finset (Fin d → ℤ)) (K s L : ℝ)
    (hδ : 0<δ) (hK : 0≤K) (hsub : P'⊆P) (hsize : (P.card:ℝ)≤L*P'.card)
    (hprofile : renGraphPointProfile b δ o P K s) :
    renGraphPointProfile b δ o P' (K*L) s := by
  intro c r hr hr1
  have hcount : (renGraphPointCubeCount b o δ P' c r:ℝ)≤renGraphPointCubeCount b o δ P c r := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  calc
    _ ≤ _ := hcount
    _ ≤ _ := hprofile c r hr hr1
    _ ≤ K*(L*P'.card)*r^s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsize hK) (Real.rpow_nonneg (hδ.le.trans hr) _)
    _ = _ := by ring

/-- The original fine graph geometric input gives all physical
coarse geometry on any true image-incidence subconfiguration. -/
theorem renGraph_coarse_geometry_transfer
    (b : OrthonormalBasis (Fin d) ℝ E) (N n : ℕ) (hn : n≤N)
    (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D)
    (Pc : Finset (Fin d → ℤ)) (Tc : Finset (RenGraphNetTube d))
    (Fc : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (Dc : ℕ)
    (hPc : Pc.Nonempty) (hDc : 0<Dc)
    (hPcsub : Pc⊆P.image (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n)))
    (hTcsub : Tc⊆T.image (RenGraphNetTube.coarseTag (renDepthRadius N) (renDepthRadius n)))
    (hFc : ∀ p∈Pc, Fc p⊆Tc ∧ (Fc p).card=Dc ∧
      ∀ u∈Fc p, ∃ z∈P, ∃ v∈F z,
        RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius n) z=p ∧
        RenGraphNetTube.coarseTag (renDepthRadius N) (renDepthRadius n) v=u) :
    renGraphNiceGeometry b (renDepthRadius n) (B+(d:ℝ)*renDepthRadius n) (C+B+5)
      o Pc Tc Fc Dc := by
  obtain ⟨hP,hD,hbound,hcanon,hhit⟩ := hgeom
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  have hδ : 0<δ := renDepthRadius_pos N
  have hΔ : 0<Δ := renDepthRadius_pos n
  have hδΔ : δ≤Δ := by unfold δ Δ renDepthRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hΔ1 : Δ≤1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hcoord (p : Fin d → ℤ) (hp : p∈P) (i : Fin d) : |RenGraphNetTube.gridPoint o δ p i|≤B := by
    have h := abs_real_inner_le_norm (b i) (renSampleCellCorner b o δ p)
    rw [b.norm_eq_one,one_mul,←b.repr_apply_apply] at h
    exact (by simpa [renSampleCellCorner,renGraphLift_coord] using h :
      |RenGraphNetTube.gridPoint o δ p i|≤‖renSampleCellCorner b o δ p‖).trans (hbound p hp)
  refine ⟨hPc,hDc,?_,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hPcsub hp)
    have hh := renGraphLift_coord_bound b
      (RenGraphNetTube.gridPoint o Δ (RenGraphNetTube.coarsePoint o δ Δ z)-RenGraphNetTube.gridPoint o δ z)
      hΔ.le (RenGraphNetTube.coarsePoint_near (δ:=δ) hΔ o z)
    rw [renGraphLift_sub] at hh
    change ‖renSampleCellCorner b o Δ (RenGraphNetTube.coarsePoint o δ Δ z)-renSampleCellCorner b o δ z‖≤(d:ℝ)*Δ at hh
    calc
      _ ≤ ‖renSampleCellCorner b o Δ (RenGraphNetTube.coarsePoint o δ Δ z)-renSampleCellCorner b o δ z‖+
          ‖renSampleCellCorner b o δ z‖ := by
        simpa using norm_add_le
          (renSampleCellCorner b o Δ (RenGraphNetTube.coarsePoint o δ Δ z)-renSampleCellCorner b o δ z)
          (renSampleCellCorner b o δ z)
      _ ≤ _ := by linarith [hbound z hz]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hTcsub hu)
    exact ⟨RenGraphNetTube.coarseTag_canonical δ Δ v,
      RenGraphNetTube.coarseTag_dyadic_sl_bound δ n v (hcanon v hv).2⟩
  · intro p hp
    refine ⟨(hFc p hp).1,(hFc p hp).2.1,?_⟩
    intro u hu
    obtain ⟨z,hz,v,hv,hzp,rfl⟩ := (hFc p hp).2.2 u hu
    rw [←hzp]
    exact RenGraphNetTube.coarseTag_coarsePoint_hit hδ hδΔ hΔ1 hC hB v o z
      (hcoord z hz _) (hcanon v ((hhit z hz).1 hv)).2 ((hhit z hz).2.2 v hv)

/-- The geometric pullback required by the same-selection coarse
profile transfer, with actual original anchor bounds from incidence. -/
theorem renGraph_coarse_plate_profile_pull
    (b : OrthonormalBasis (Fin d) ℝ E) {δ Δ B C : ℝ}
    (hδ : 0<δ) (hδΔ : δ≤Δ) (hΔ1 : Δ≤1) (hB : 0≤B) (hC : 0≤C)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b δ B C o P T F D)
    (m : ℕ) (s K : ℝ) (hs : 0≤s) (hK : 1≤K)
    (hprof : renGraphPlateProfile b δ C P F D m K s)
    (c : E) (W : Submodule ℝ E) (hW : Module.finrank ℝ W=m)
    (r : ℝ) (hr : Δ≤r) :
    let A := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
    let V := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b Δ)
      (u.physicalAxis b Δ) ((2*(d:ℝ)*(C+B+6))*Δ) Wᗮ.orthogonalProjection c r
    let H := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b δ)
      (u.physicalAxis b δ) ((2*(d:ℝ)*(C+1))*δ) Wᗮ.orthogonalProjection c (A*r)
    (∀ p∈P, ∀ u∈F p, V (u.coarseTag δ Δ) → H u) ∧
    (∀ p∈P, (((F p).filter H).card:ℝ)≤(K*A^s*r^s)*D) := by
  dsimp only
  obtain ⟨hP,hD,hbound,hcanon,hhit⟩ := hgeom
  let A : ℝ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let V := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b Δ)
      (u.physicalAxis b Δ) ((2*(d:ℝ)*(C+B+6))*Δ) Wᗮ.orthogonalProjection c r
  let H := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b δ)
      (u.physicalAxis b δ) ((2*(d:ℝ)*(C+1))*δ) Wᗮ.orthogonalProjection c (A*r)
  have hA : 1≤A := by dsimp [A]; nlinarith [show 0≤2*(d:ℝ)*(C+1) by positivity,
    show 0≤4*((d:ℝ)*(3*B+C))*d by positivity,show 0≤(d:ℝ) by positivity]
  have hrpos : 0<r := hδ.trans_le (hδΔ.trans hr)
  have hδ1 : δ≤1 := hδΔ.trans hΔ1
  have hΔ : 0<Δ := hδ.trans_le hδΔ
  have hcoord (p : Fin d → ℤ) (hp : p∈P) (i : Fin d) : |RenGraphNetTube.gridPoint o δ p i|≤B := by
    have h := abs_real_inner_le_norm (b i) (renSampleCellCorner b o δ p)
    rw [b.norm_eq_one,one_mul,←b.repr_apply_apply] at h
    exact (by simpa [renSampleCellCorner,renGraphLift_coord] using h :
      |RenGraphNetTube.gridPoint o δ p i|≤‖renSampleCellCorner b o δ p‖).trans (hbound p hp)
  constructor
  · intro p hp u hu hV
    have ha := RenGraphNetTube.anchor_norm_from_hit b hδ hB hC u
      (RenGraphNetTube.gridPoint o δ p) (hcoord p hp) (hcanon u ((hhit p hp).1 hu)).2
      ((hhit p hp).2.2 u hu)
    have ha' : ‖u.physicalAnchor b δ‖≤(d:ℝ)*(3*B+C) := ha.trans
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hδ1 hC]) (Nat.cast_nonneg _))
    have hh := RenGraphNetTube.coarseTag_plate_pullback b (ef:=2*(d:ℝ)*(C+1)*δ)
      (hδ.trans_le hδΔ) (by positivity : 0≤2*(d:ℝ)*(C+B+6)*Δ) u ha' c W hV
    apply renPlateTubeInside_mono _ _ _ _ _ ?_ hh
    dsimp [A]
    have h1 := mul_le_mul_of_nonneg_left (hδΔ.trans hr) (by positivity : 0≤2*(d:ℝ)*(C+1))
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : 0≤4*(d:ℝ)+4*((d:ℝ)*(3*B+C))*d)
    linarith
  · intro p hp
    have hAr : r≤A*r := by simpa using mul_le_mul_of_nonneg_right hA hrpos.le
    have hsmall : (((F p).filter H).card:ℝ)≤K*D*(A*r)^s := by
      by_cases h : A*r≤1
      · exact hprof p hp c W hW (A*r) ((hδΔ.trans hr).trans hAr) h
      · have hh : (((F p).filter H).card:ℝ)≤D := by
          rw [←(hhit p hp).2.1]
          exact_mod_cast Finset.card_filter_le (F p) H
        have hh' := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow (le_of_not_ge h) hs)
        exact hh.trans (by rw [mul_comm K D,mul_assoc]; simpa using mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg D))
    exact hsmall.trans_eq (by rw [Real.mul_rpow (by linarith : 0≤A) hrpos.le]; ring)

end
end Falconer
