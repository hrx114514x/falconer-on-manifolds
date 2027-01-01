import Falconer.RenGraphCoarsePointCounts
import Falconer.RenGraphCoarseAllPlateCounts
import Falconer.RenGraphCoarseImage

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1200000 in
/-- The original fine incidence graph has an actual equal-degree
coarse graph, with both independent affine plate tests inherited on
the same retained labels. The point and tube log losses are explicit.
This is the coarse-nice part of Prop. 2.13, not the fine zoom/product
ratio part. -/
theorem renGraph_coarse_nice_prepare
    (b : OrthonormalBasis (Fin d) ℝ E) (N n M : ℕ) (hn : n≤N)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d))
    (D : ℕ) (hD : 0<D) (hP : P.Nonempty)
    (B C K q t κ : ℝ) (hB : 0≤B) (hC : 0≤C) (hK : 1≤K)
    (hq : 0≤q) (ht : 0≤t) (hκ : 0≤κ)
    (hbound : ∀ p∈P, ‖renSampleCellCorner b o (renDepthRadius N) p‖≤B)
    (hcanon : ∀ u∈T, u.canonical ∧ ∀ i, |u.sl (renDepthRadius N) i|≤2)
    (hhit : ∀ p∈P, F p⊆T ∧ (F p).card=D ∧
      ∀ u∈F p, u.hit (renDepthRadius N) (C*renDepthRadius N)
        (RenGraphNetTube.gridPoint o (renDepthRadius N) p))
    (hpoint : ∀ c r, renDepthRadius N≤r → r≤1 →
      (renGraphPointCubeCount b o (renDepthRadius N) P c r:ℝ)≤K*P.card*r^t)
    (hplate1 : ∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=1 →
      ∀ r, renDepthRadius N≤r → r≤1 →
      ((renGraphLocalPlateTest b (renDepthRadius N) ((2*(d:ℝ)*(C+1))*renDepthRadius N)
        c W r (F p)).card:ℝ)≤K*D*r^q)
    (hplateM : ∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=M →
      ∀ r, renDepthRadius N≤r → r≤1 →
      ((renGraphLocalPlateTest b (renDepthRadius N) ((2*(d:ℝ)*(C+1))*renDepthRadius N)
        c W r (F p)).card:ℝ)≤K*D*r^κ) :
    let δ := renDepthRadius N
    let Δ := renDepthRadius n
    let C' := C+B+5
    let A := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
    let Lp : ℝ := 2*(Nat.log 2 P.card+1:ℕ)*K*3^t*(Nat.log 2 T.card+1:ℕ)
    let Lt := fun s : ℝ => 4*(Nat.log 2 D+1:ℕ)*K*A^s
    ∃ (Pc : Finset (Fin d → ℤ)) (Tc : Finset (RenGraphNetTube d))
      (Fc : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (Dc : ℕ),
      Pc.Nonempty ∧ 0<Dc ∧ Pc⊆P.image (RenGraphNetTube.coarsePoint o δ Δ) ∧
      Tc⊆T.image (RenGraphNetTube.coarseTag δ Δ) ∧
      (∀ p∈Pc, ‖renSampleCellCorner b o Δ p‖≤B+(d:ℝ)*Δ) ∧
      (∀ u∈Tc, u.canonical ∧ ∀ i, |u.sl Δ i|≤2) ∧
      (∀ p∈Pc, Fc p⊆Tc ∧ (Fc p).card=Dc ∧
        ∀ u∈Fc p, u.hit Δ (C'*Δ) (RenGraphNetTube.gridPoint o Δ p) ∧
          ∃ z∈P, ∃ v∈F z, RenGraphNetTube.coarsePoint o δ Δ z=p ∧
             RenGraphNetTube.coarseTag δ Δ v=u) ∧
      (∀ c r, Δ≤r → (renGraphPointCubeCount b o Δ Pc c r:ℝ)≤Lp*Pc.card*r^t) ∧
      (∀ p∈Pc, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=1 →
        ∀ r, Δ≤r → ((renGraphLocalPlateTest b Δ ((2*(d:ℝ)*(C'+1))*Δ)
          c W r (Fc p)).card:ℝ)≤Lt q*Dc*r^q) ∧
      (∀ p∈Pc, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=M →
        ∀ r, Δ≤r → ((renGraphLocalPlateTest b Δ ((2*(d:ℝ)*(C'+1))*Δ)
          c W r (Fc p)).card:ℝ)≤Lt κ*Dc*r^κ) := by
  dsimp only
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let C' := C+B+5
  let A := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let π := RenGraphNetTube.coarsePoint o δ Δ
  let τ := RenGraphNetTube.coarseTag (d:=d) δ Δ
  have hδ : 0<δ := renDepthRadius_pos N
  have hΔ : 0<Δ := renDepthRadius_pos n
  have hδΔ : δ≤Δ := by unfold δ Δ renDepthRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hΔ1 : Δ≤1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδ1 : δ≤1 := hδΔ.trans hΔ1
  have hcoord (p : Fin d → ℤ) (hp : p∈P) : ∀ i, |RenGraphNetTube.gridPoint o δ p i|≤B := by
    intro i
    have hh := abs_real_inner_le_norm (b i) (renSampleCellCorner b o δ p)
    rw [b.norm_eq_one,one_mul,←b.repr_apply_apply] at hh
    exact (by simpa [renSampleCellCorner,renGraphLift_coord] using hh :
      |RenGraphNetTube.gridPoint o δ p i|≤‖renSampleCellCorner b o δ p‖).trans (hbound p hp)
  obtain ⟨P₁,hP₁sub,L,hP₁,hL,hPsize,hPbin,hPtest⟩ :=
    renGraph_coarse_weighted_point_family b o hδ hδΔ P hP
  let Q := P₁.image π
  have hQ : Q.Nonempty := hP₁.image _
  have hrep : ∀ p∈Q, ∃ z∈P₁, π z=p := fun p hp => Finset.mem_image.mp hp
  have hrepex (p : Fin d → ℤ) : ∃ z : Fin d → ℤ, p∈Q → z∈P₁ ∧ π z=p := by
    by_cases hp : p∈Q
    · obtain ⟨z,hz,he⟩ := hrep p hp
      exact ⟨z,fun _ => ⟨hz,he⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose rep hrep using hrepex
  have hrepP (p : Fin d → ℤ) (hp : p∈Q) : rep p∈P := hP₁sub (hrep p hp).1
  let T₀ := T.image τ
  let plateGood := fun p (G : Finset (RenGraphNetTube d)) =>
      G⊆F (rep p) ∧ G.Nonempty ∧
      ∀ (m : ℕ) (s : ℝ), 0≤s →
        (∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
          ∀ r, δ≤r → r≤1 →
          ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(C+1))*δ) c W r (F (rep p))).card:ℝ)≤K*D*r^s) →
        ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
          ∀ r, Δ≤r →
          ((renGraphLocalPlateTest b Δ ((2*(d:ℝ)*(C'+1))*Δ) c W r (G.image τ)).card:ℝ)≤
          (2*(Nat.log 2 D+1:ℕ)*K*A^s)*(G.image τ).card*r^s
  have hex (p : Fin d → ℤ) : ∃ G : Finset (RenGraphNetTube d), p∈Q → plateGood p G := by
    by_cases hp : p∈Q
    · have hp0 := hrepP p hp
      have hnon : (F (rep p)).Nonempty := Finset.card_pos.mp (by rw [(hhit _ hp0).2.1]; exact hD)
      have hanc : ∀ u∈F (rep p), ‖u.physicalAnchor b δ‖≤(d:ℝ)*(3*B+C) := by
        intro u hu
        have hh := RenGraphNetTube.anchor_norm_from_hit b hδ hB hC u
          (RenGraphNetTube.gridPoint o δ (rep p)) (hcoord _ hp0)
          (hcanon _ ((hhit _ hp0).1 hu)).2 ((hhit _ hp0).2.2 u hu)
        exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hδ1 hC]) (Nat.cast_nonneg _))
      obtain ⟨G,hsub,L',hG,hL',hsize,hbin,hall⟩ :=
        renGraph_coarse_weighted_all_plate_family b hδ hδΔ (B:=(d:ℝ)*(3*B+C))
          (Cf:=2*(d:ℝ)*(C+1)) (Cc:=2*(d:ℝ)*(C'+1))
          (by positivity) (by positivity) (by dsimp [C']; positivity) _ hnon hanc
      refine ⟨G,fun _ => ⟨hsub,hG,?_⟩⟩
      intro m s hs htest c W hW r hr
      have hh := hall m s K hs hK (by rw [(hhit _ hp0).2.1]; exact htest) c W hW r hr
      rw [(hhit _ hp0).2.1] at hh
      exact hh
    · exact ⟨∅,fun h => (hp h).elim⟩
  choose G hG using hex
  let F₀ := fun p => (G p).image τ
  have hF₀ (p : Fin d → ℤ) (hp : p∈Q) : (F₀ p).Nonempty ∧ F₀ p⊆T₀ := by
    refine ⟨(hG p hp).2.1.image _,?_⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨v,(hhit _ (hrepP p hp)).1 ((hG p hp).1 hv),rfl⟩
  obtain ⟨Pc,Fc,Dc,hPc,hPcsub,hDc,hPcsize,hFc,hTcsub,hTcc⟩ :=
    ren_nice_dyadic_degree Q T₀ F₀ hQ hF₀
  let Tc := Pc.biUnion Fc
  have hT₀card : T₀.card≤T.card := Finset.card_image_le
  have hPcsize' : (Q.card:ℝ)≤(Nat.log 2 T.card+1:ℕ)*Pc.card := by
    exact_mod_cast hPcsize.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_mono_right hT₀card)))
  refine ⟨Pc,Tc,Fc,Dc,hPc,hDc,?_,hTcsub,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hPcsub hp)
    exact Finset.mem_image.mpr ⟨z,hP₁sub hz,rfl⟩
  · intro p hp
    let z := rep p
    have hz := hrepP p (hPcsub hp)
    have he := (hrep p (hPcsub hp)).2
    rw [←he]
    have h := renGraphLift_coord_bound b
      (RenGraphNetTube.gridPoint o Δ (π z)-RenGraphNetTube.gridPoint o δ z) hΔ.le
      (RenGraphNetTube.coarsePoint_near (δ:=δ) hΔ o z)
    rw [renGraphLift_sub] at h
    change ‖renSampleCellCorner b o Δ (π z)-renSampleCellCorner b o δ z‖≤(d:ℝ)*Δ at h
    calc
      _ ≤ ‖renSampleCellCorner b o Δ (π z)-renSampleCellCorner b o δ z‖+
          ‖renSampleCellCorner b o δ z‖ := by
            simpa using norm_add_le (renSampleCellCorner b o Δ (π z)-renSampleCellCorner b o δ z) (renSampleCellCorner b o δ z)
      _ ≤ _ := by linarith [hbound z hz,h]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hTcsub hu)
    exact ⟨RenGraphNetTube.coarseTag_canonical δ Δ v,RenGraphNetTube.coarseTag_dyadic_sl_bound δ n v (hcanon v hv).2⟩
  · intro p hp
    refine ⟨hTcc p hp,(hFc p hp).2.1,?_⟩
    intro u hu
    have hpQ := hPcsub hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ((hFc p hp).1 hu)
    have hvF := (hG p hpQ).1 hv
    have hzp := hrepP p hpQ
    have he := (hrep p hpQ).2
    constructor
    · rw [←he]
      exact RenGraphNetTube.coarseTag_coarsePoint_hit hδ hδΔ hΔ1 hC hB v o (rep p)
        (hcoord _ hzp _) ((hcanon v ((hhit _ hzp).1 hvF)).2) ((hhit _ hzp).2.2 v hvF)
    · exact ⟨rep p,hzp,v,hvF,he,rfl⟩
  · intro c r hr
    have hh := hPtest t K ht hK hpoint c r hr
    have hsub' : (renGraphPointCubeCount b o Δ Pc c r:ℝ)≤renGraphPointCubeCount b o Δ Q c r := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hPcsub)
    calc
      _ ≤ _ := hsub'
      _ ≤ _ := hh
      _ ≤ (2*(Nat.log 2 P.card+1:ℕ)*K*3^t)*((Nat.log 2 T.card+1:ℕ)*Pc.card)*r^t := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPcsize' (by positivity)) (Real.rpow_nonneg (hΔ.le.trans hr) _)
      _ = _ := by ring
  all_goals
    have haux (m : ℕ) (s : ℝ) (hs : 0≤s)
      (hpl : ∀ p∈P, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
        ∀ r, δ≤r → r≤1 →
        ((renGraphLocalPlateTest b δ ((2*(d:ℝ)*(C+1))*δ) c W r (F p)).card:ℝ)≤K*D*r^s) :
      ∀ p∈Pc, ∀ c : E, ∀ W : Submodule ℝ E, Module.finrank ℝ W=m →
        ∀ r, Δ≤r → ((renGraphLocalPlateTest b Δ ((2*(d:ℝ)*(C'+1))*Δ)
          c W r (Fc p)).card:ℝ)≤(4*(Nat.log 2 D+1:ℕ)*K*A^s)*Dc*r^s := by
      intro p hp c W hW r hr
      have hpQ := hPcsub hp
      have hh := (hG p hpQ).2.2 m s hs (hpl _ (hrepP p hpQ)) c W hW r hr
      have hsub' : ((renGraphLocalPlateTest b Δ ((2*(d:ℝ)*(C'+1))*Δ) c W r (Fc p)).card:ℝ)≤
          ((renGraphLocalPlateTest b Δ ((2*(d:ℝ)*(C'+1))*Δ) c W r (F₀ p)).card:ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hFc p hp).1)
      have hFsize : (F₀ p).card≤2*Dc := (hFc p hp).2.2.le
      calc
        _ ≤ _ := hsub'
        _ ≤ _ := hh
        _ ≤ (2*(Nat.log 2 D+1:ℕ)*K*A^s)*(2*(Dc:ℝ))*r^s := by
          have hA : 0≤A := by dsimp [A]; positivity
          have hsize' : ((G p).image τ).card≤2*Dc := hFsize
          have hsize'' : (((G p).image τ).card:ℝ)≤2*(Dc:ℝ) := by exact_mod_cast hsize'
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize'' (by positivity)) (Real.rpow_nonneg (hΔ.le.trans hr) _)
        _ = _ := by ring
    first
    | exact haux 1 q hq hplate1
    | exact haux M κ hκ hplateM

end
end Falconer
