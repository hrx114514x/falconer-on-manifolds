import Falconer.RenGraphNiceTransfers
import Falconer.RenGraphZoomLocalNice
import Falconer.RenParentMultiscaleRich

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 2500000 in
/-- Actual two-scale multiscale refinement and zoom for one geometric
nice graph. Both coarse and fine configurations are selected from the
same original fine incidence relation, and the product ratio includes
the many-to-one fine tube zoom. Point branching profiles are supplied
on the original coarse occupied set and original local point cells;
all tube profiles are inherited from the original fine graph. -/
theorem renGraph_two_scale_actual_zoom_rich
    (b : OrthonormalBasis (Fin d) ℝ E) (N n : ℕ) (hn : n≤N)
    (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (o : Fin d → ℝ) (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D) :
    let δ := renDepthRadius N
    let Δ := renDepthRadius n
    let δ' := renDepthRadius (N-n)
    let π := RenGraphNetTube.coarsePoint o δ Δ
    let τ := RenGraphNetTube.coarseTag (d:=d) δ Δ
    let ψ := RenGraphNetTube.zoomPoint (d:=d) N n
    let θ := fun Q => RenGraphNetTube.zoomTag (d:=d) δ Δ (RenGraphNetTube.gridPoint o Δ Q)
    let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
    let J₁ : ℝ := (Nat.log 2 (P.card*T.card)+1:ℕ)
    let A₀ : ℝ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
    let A₁ : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
    ∃ (Pc : Finset (Fin d → ℤ)) (Tc : Finset (RenGraphNetTube d))
      (Fc : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (Dc : ℕ)
      (Pz : (Fin d → ℤ) → Finset (Fin d → ℤ))
      (Tz : (Fin d → ℤ) → Finset (RenGraphNetTube d))
      (Fz : (Fin d → ℤ) → (Fin d → ℤ) → Finset (RenGraphNetTube d))
      (Dz : (Fin d → ℤ) → ℕ),
      renGraphNiceGeometry b Δ (B+d*Δ) (C+B+5) o Pc Tc Fc Dc ∧
      Pc⊆P.image π ∧ Tc⊆T.image τ ∧
      ((P.image π).card:ℝ)≤J₀^2*Pc.card ∧
      (∀ Q∈Pc, ∀ u∈Fc Q, ∃ p∈P, ∃ v∈F p, π p=Q ∧ τ v=u) ∧
      (∀ Q∈Pc, renGraphNiceGeometry b δ' d (C+2) 0 (Pz Q) (Tz Q) (Fz Q) (Dz Q) ∧
        Pz Q⊆(P.filter fun p => π p=Q).image (ψ Q) ∧ Tz Q⊆T.image (θ Q) ∧
        (((P.filter fun p => π p=Q).card:ℝ))≤16*J₀^5*J₁*(Pz Q).card ∧
        ((Tc.card:ℝ)*(Tz Q).card*D≤512*J₀^3*J₁*T.card*Dc*(Dz Q)) ∧
        (∀ p∈Pz Q, ∀ u∈Fz Q p, ∃ z∈P, ∃ v∈F z, π z=Q ∧ ψ Q z=p ∧ θ Q v=u)) ∧
      (∀ s K : ℝ, 0≤K → renGraphPointProfile b Δ o (P.image π) K s →
        renGraphPointProfile b Δ o Pc (J₀^2*K) s) ∧
      (∀ Q∈Pc, ∀ s K : ℝ, 0≤s → 1≤K →
        (∀ c r, δ≤r → r≤Δ →
          (renGraphPointCubeCount b o δ (P.filter fun p=>π p=Q) c r:ℝ)≤
          K*(P.filter fun p=>π p=Q).card*(r/Δ)^s) →
        renGraphPointProfile b δ' 0 (Pz Q) (16*J₀^5*J₁*K) s) ∧
      (∀ m : ℕ, ∀ s K : ℝ, 0≤s → 1≤K → renGraphPlateProfile b δ C P F D m K s →
        renGraphPlateProfile b Δ (C+B+5) Pc Fc Dc m (8*J₀*J₁*K*A₀^s) s ∧
        ∀ Q∈Pc, renGraphPlateProfile b δ' (C+2) (Pz Q) (Fz Q) (Dz Q) m
          (64*J₀^3*J₁*K*A₁^s) s) ∧
      (∀ u∈Tc, (renParentFibre T τ u).card*Tc.card≤2*T.card) ∧
      (∀ Q∈Pc, ∀ u∈Fc Q,
        (D:ℝ)*(P.filter fun p=>π p=Q).card≤16*J₀^2*J₁*Dc*
          (renParentFibre (renParentEdges (P.filter fun p=>π p=Q) T F) (fun z=>τ z.2) u).card) := by
  dsimp only
  let δ := renDepthRadius N
  let Δ := renDepthRadius n
  let δ' := renDepthRadius (N-n)
  let π := RenGraphNetTube.coarsePoint o δ Δ
  let τ := RenGraphNetTube.coarseTag (d:=d) δ Δ
  let ψ := RenGraphNetTube.zoomPoint (d:=d) N n
  let θ := fun Q => RenGraphNetTube.zoomTag (d:=d) δ Δ (RenGraphNetTube.gridPoint o Δ Q)
  let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
  let J₁ : ℝ := (Nat.log 2 (P.card*T.card)+1:ℕ)
  let A₀ : ℝ := 1+2*(d:ℝ)*(C+1)+4*d+4*((d:ℝ)*(3*B+C))*d
  let A₁ : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  have hδ : 0<δ := renDepthRadius_pos N
  have hΔ : 0<Δ := renDepthRadius_pos n
  have hδ' : 0<δ' := renDepthRadius_pos (N-n)
  have hδΔ : δ≤Δ := by unfold δ Δ renDepthRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hΔ1 : Δ≤1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hJ₀ : 1≤J₀ := by dsimp only [J₀]; push_cast; linarith [show 0≤(Nat.log 2 T.card:ℝ) by positivity]
  have hJ₁ : 1≤J₁ := by dsimp only [J₁]; push_cast; linarith [show 0≤(Nat.log 2 (P.card*T.card):ℝ) by positivity]
  have hA₀ : 0≤A₀ := by dsimp [A₀]; positivity
  have hA₁ : 0≤A₁ := by dsimp [A₁]; positivity
  have hgeom' := hgeom
  obtain ⟨hP,hD,hbound,hcanon,hhit⟩ := hgeom'
  obtain ⟨Pc,Tc,Fc,Dc,Pf,Tf,Ff,Df,hPc,hDc,hPcsub,hTcsub,hFc,hPf,hPcsize,hPfsize,
    hprod,hcoarseprof,hfineprof,hcapacity,hmass⟩ :=
    ren_parent_multiscale_rich P T F π τ D hP hD (fun p hp=>⟨(hhit p hp).1,(hhit p hp).2.1⟩)
  have hcoarseGeom := renGraph_coarse_geometry_transfer b N n hn B C hB hC o P T F D hgeom
    Pc Tc Fc Dc hPc hDc hPcsub hTcsub hFc
  have hTfsub (Q : Fin d → ℤ) (hQ : Q∈Pc) : Tf Q⊆T := by
    intro v hv
    rw [(hPf Q hQ).2.2.1] at hv
    obtain ⟨p,hp,hv⟩ := Finset.mem_biUnion.mp hv
    have hh := (hPf Q hQ).2.2.2 p hp
    exact (hhit p hh.1).1 (hh.2.2.1 hv)
  have hPfsub (Q : Fin d → ℤ) (hQ : Q∈Pc) : Pf Q⊆P.filter fun p=>π p=Q := by
    intro p hp
    have hh := (hPf Q hQ).2.2.2 p hp
    exact Finset.mem_filter.mpr ⟨hh.1,hh.2.1⟩
  let good := fun Q Pz Tz Fz Dz =>
      renGraphNiceGeometry b δ' d (C+2) 0 Pz Tz Fz Dz ∧
      Pz⊆(Pf Q).image (ψ Q) ∧ Tz⊆(Tf Q).image (θ Q) ∧
      ((Pf Q).card:ℝ)≤2*J₀^2*Pz.card ∧
      ((Tz.card:ℝ)*Df Q≤16*J₀^2*(Tf Q).card*Dz) ∧
      (∀ p∈Pz, ∀ u∈Fz p, ∃ z∈Pf Q, ∃ v∈Ff Q z, ψ Q z=p ∧ θ Q v=u) ∧
      (∀ s K : ℝ, 0≤s → 1≤K →
        (∀ c r, δ≤r → r≤Δ → (renGraphPointCubeCount b o δ (Pf Q) c r:ℝ)≤K*(Pf Q).card*(r/Δ)^s) →
        renGraphPointProfile b δ' 0 Pz (2*J₀^2*K) s) ∧
      (∀ m : ℕ, ∀ s K : ℝ, 0≤s → 1≤K →
        renGraphPlateProfile b δ C (Pf Q) (Ff Q) (Df Q) m K s →
        renGraphPlateProfile b δ' (C+2) Pz Fz Dz m (8*J₀^2*K*A₁^s) s)
  have hex (Q : Fin d → ℤ) : ∃ Pz Tz Fz Dz, Q∈Pc → good Q Pz Tz Fz Dz := by
    by_cases hQ : Q∈Pc
    · have hh := hPf Q hQ
      have hfbound : ∀ p∈Pf Q, ‖renSampleCellCorner b o δ p‖≤B :=
        fun p hp => hbound p (hh.2.2.2 p hp).1
      have hfcanon : ∀ u∈Tf Q, u.canonical ∧ ∀ i, |u.sl δ i|≤2 :=
        fun u hu => hcanon u (hTfsub Q hQ hu)
      have hfhit : ∀ p∈Pf Q, Ff Q p⊆Tf Q ∧ (Ff Q p).card=Df Q ∧
        ∀ u∈Ff Q p, u.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p) := by
        intro p hp
        have hf := hh.2.2.2 p hp
        refine ⟨?_,hf.2.2.2,fun u hu => (hhit p hf.1).2.2 u (hf.2.2.1 hu)⟩
        intro u hu
        rw [hh.2.2.1]
        exact Finset.mem_biUnion.mpr ⟨p,hp,hu⟩
      obtain ⟨Pz,Tz,Fz,Dz,hPz,hDz,hPzsub,hTzsub,hPzsize,hzratio,hzbound,hzcanon,hzhit,hzpoint,hzplate⟩ :=
        renGraph_zoom_local_nice b N n hn o Q (Pf Q) (Tf Q) (Ff Q) (Df Q) hh.2.1 hh.1 hB hC
          (fun p hp => (hh.2.2.2 p hp).2.1) hfbound hfcanon hfhit
      let Jz : ℝ := (Nat.log 2 (Tf Q).card+1:ℕ)
      have hJz : Jz≤J₀ := by
        dsimp only [Jz,J₀]
        exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (Finset.card_le_card (hTfsub Q hQ)))
      have hJz0 : 0≤Jz := by positivity
      refine ⟨Pz,Tz,Fz,Dz,fun _ => ⟨⟨hPz,hDz,hzbound,hzcanon,
        fun p hp=>⟨(hzhit p hp).1,(hzhit p hp).2.1,fun u hu=>(hzhit p hp).2.2 u hu |>.1⟩⟩,
        hPzsub,hTzsub,?_,?_,?_,?_,?_⟩⟩
      · exact hPzsize.trans (by change 2*Jz^2*Pz.card≤_; gcongr)
      · exact hzratio.trans (by change 16*Jz^2*(Tf Q).card*Dz≤_; gcongr)
      · intro p hp u hu
        exact ((hzhit p hp).2.2 u hu).2
      · intro s K hs hK ht c r hr hr1
        have hrpos : 0<r := hδ'.trans_le hr
        have hK0 : 0≤K := by linarith
        exact (hzpoint s K hs hK ht c r hr hr1).trans (by
          change 2*Jz^2*K*Pz.card*r^s≤2*J₀^2*K*Pz.card*r^s
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJz0 hJz 2) (by norm_num)) hK0)
              (Nat.cast_nonneg _)) (Real.rpow_nonneg hrpos.le _))
      · intro m s K hs hK ht p hp c W hW r hr hr1
        have hrpos : 0<r := hδ'.trans_le hr
        have hK0 : 0≤K := by linarith
        change ((renGraphLocalPlateTest b δ' ((2*(d:ℝ)*(C+2+1))*δ') c W r (Fz p)).card:ℝ)≤_
        rw [show C+2+1=C+3 by ring]
        exact (hzplate m s K hs hK ht p hp c W hW r hr).trans (by
          change 8*Jz^2*K*A₁^s*Dz*r^s≤8*J₀^2*K*A₁^s*Dz*r^s
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJz0 hJz 2) (by norm_num)) hK0)
              (Real.rpow_nonneg hA₁ _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg hrpos.le _))
    · exact ⟨∅,∅,fun _=>∅,0,fun h => (hQ h).elim⟩
  choose Pz Tz Fz Dz hzgood using hex
  refine ⟨Pc,Tc,Fc,Dc,Pz,Tz,Fz,Dz,hcoarseGeom,hPcsub,hTcsub,hPcsize,?_,?_,?_,?_,?_,hcapacity,hmass⟩
  · intro Q hQ u hu
    exact (hFc Q hQ).2.2 u hu
  · intro Q hQ
    have hz := hzgood Q hQ
    refine ⟨hz.1,?_,?_,?_,?_,?_⟩
    · intro p hp
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp (hz.2.1 hp)
      exact Finset.mem_image_of_mem _ (hPfsub Q hQ hz')
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (hz.2.2.1 hu)
      exact Finset.mem_image_of_mem _ (hTfsub Q hQ hv)
    · calc
        _ ≤ 8*J₀^3*J₁*(Pf Q).card := hPfsize Q hQ
        _ ≤ 8*J₀^3*J₁*(2*J₀^2*(Pz Q).card) := mul_le_mul_of_nonneg_left hz.2.2.2.1 (by positivity)
        _ = _ := by ring
    · have hDf : 0<(Df Q:ℝ) := by exact_mod_cast (hPf Q hQ).2.1
      apply le_of_mul_le_mul_right _ hDf
      calc
        _ = (Tc.card:ℝ)*D*((Tz Q).card*Df Q) := by ring
        _ ≤ (Tc.card:ℝ)*D*(16*J₀^2*(Tf Q).card*Dz Q) :=
          mul_le_mul_of_nonneg_left hz.2.2.2.2.1 (by positivity)
        _ = (16*J₀^2*Dz Q)*((Tc.card:ℝ)*(Tf Q).card*D) := by ring
        _ ≤ (16*J₀^2*Dz Q)*(32*J₀*J₁*T.card*Dc*Df Q) :=
          mul_le_mul_of_nonneg_left (hprod Q hQ) (by positivity)
        _ = _ := by ring
    · intro p hp u hu
      obtain ⟨z,hz',v,hv,he,hf⟩ := hz.2.2.2.2.2.1 p hp u hu
      have hh := (hPf Q hQ).2.2.2 z hz'
      exact ⟨z,hh.1,v,hh.2.2.1 hv,hh.2.1,he,hf⟩
  · intro s K hK ht
    have hh := renGraph_pointProfile_sub b Δ o (P.image π) Pc K s (J₀^2) hΔ hK hPcsub hPcsize ht
    change renGraphPointProfile b Δ o Pc (J₀^2*K) s
    rw [mul_comm]
    exact hh
  · intro Q hQ s K hs hK ht
    have hz := hzgood Q hQ
    let K' := 8*J₀^3*J₁*K
    have hK' : 1≤K' := by
      dsimp [K']
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ₀)) hJ₁) hK
    have ht' : ∀ c r, δ≤r → r≤Δ → (renGraphPointCubeCount b o δ (Pf Q) c r:ℝ)≤K'*(Pf Q).card*(r/Δ)^s := by
      intro c r hr hr1
      have hh : (renGraphPointCubeCount b o δ (Pf Q) c r:ℝ)≤renGraphPointCubeCount b o δ (P.filter fun p=>π p=Q) c r := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hPfsub Q hQ))
      calc
        _ ≤ _ := hh
        _ ≤ _ := ht c r hr hr1
        _ ≤ K*(8*J₀^3*J₁*(Pf Q).card)*(r/Δ)^s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPfsize Q hQ) (by linarith)) (Real.rpow_nonneg (div_nonneg (hδ.le.trans hr) hΔ.le) _)
        _ = _ := by dsimp [K']; ring
    have hh := hz.2.2.2.2.2.2.1 s K' hs hK' ht'
    intro c r hr hr1
    exact (hh c r hr hr1).trans_eq (by dsimp [K']; ring)
  · intro m s K hs hK ht
    constructor
    · intro p hp c W hW r hr hr1
      obtain ⟨hpull,hcount⟩ := renGraph_coarse_plate_profile_pull b hδ hδΔ hΔ1 hB hC o P T F D hgeom
        m s K hs hK ht c W hW r hr
      have hrpos : 0<r := hΔ.trans_le hr
      have hK0 : 0≤K := by linarith
      let V := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b Δ)
        (u.physicalAxis b Δ) (2*(d:ℝ)*(C+B+6)*Δ) Wᗮ.orthogonalProjection c r
      let H := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b δ)
        (u.physicalAxis b δ) (2*(d:ℝ)*(C+1)*δ) Wᗮ.orthogonalProjection c (A₀*r)
      have hh := hcoarseprof p hp V H (K*A₀^s*r^s) (by positivity)
        (fun z hz _ u hu => hpull z hz u hu) (fun z hz _=>hcount z hz)
      change ((renGraphLocalPlateTest b Δ (2*(d:ℝ)*(C+B+6)*Δ) c W r (Fc p)).card:ℝ)≤_ at hh
      change ((renGraphLocalPlateTest b Δ (2*(d:ℝ)*(C+B+5+1)*Δ) c W r (Fc p)).card:ℝ)≤(8*J₀*J₁*K*A₀^s)*Dc*r^s
      rw [show C+B+5+1=C+B+6 by ring]
      exact hh.trans_eq (by dsimp only [J₀,J₁]; ring)
    · intro Q hQ
      let K' := 8*J₀*J₁*K
      have hK' : 1≤K' := by
        dsimp [K']
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by norm_num) hJ₀) hJ₁) hK
      have ht' : renGraphPlateProfile b δ C (Pf Q) (Ff Q) (Df Q) m K' s := by
        intro p hp c W hW r hr hr1
        have hrpos : 0<r := hδ.trans_le hr
        have hK0 : 0≤K := by linarith
        let H := fun u : RenGraphNetTube d => renPlateTubeInside (u.physicalPerpAnchor b δ)
          (u.physicalAxis b δ) (2*(d:ℝ)*(C+1)*δ) Wᗮ.orthogonalProjection c r
        have hct : (((F p).filter H).card:ℝ)≤K*r^s*D := by
          have hh := ht p ((hPf Q hQ).2.2.2 p hp).1 c W hW r hr hr1
          change (((F p).filter H).card:ℝ)≤_ at hh
          exact hh.trans_eq (by ring)
        have hh := hfineprof Q hQ p hp H (K*r^s) (by positivity) hct
        change ((renGraphLocalPlateTest b δ (2*(d:ℝ)*(C+1)*δ) c W r (Ff Q p)).card:ℝ)≤_ at hh
        exact hh.trans_eq (by dsimp [K']; ring)
      have hh := (hzgood Q hQ).2.2.2.2.2.2.2 m s K' hs hK' ht'
      intro p hp c W hW r hr hr1
      exact (hh p hp c W hW r hr hr1).trans_eq (by dsimp [K']; ring)

end
end Falconer
