import Falconer.RenBranchInitialFibre
import Falconer.RenBranchGraphState
import Falconer.RenBranchForwardPath

namespace Falconer
noncomputable section
open Classical Finset Set
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {d:ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- The whole selected normalized zero-root tree is exactly its actual
original G; no missing leaves or translated addresses. -/
theorem renBranchInitial_zero_root_full (G : Finset (Fin d→ℤ)) (T m : ℕ)
    (hroot : ∀ p∈G,renBranchAddr T m p=0) :
    renBranchNormalizedDescendants G T 0 m 0=G := by
  unfold renBranchNormalizedDescendants renBranchDescendants
  rw [Finset.filter_eq_self.mpr hroot]
  have haddr : renBranchAddr (d:=d) T 0=id := funext (renBranchAddr_zero T)
  have hnorm : renBranchNormalize (d:=d) T 0 m 0=id := by
    funext p i
    simp [renBranchNormalize]
  rw [haddr,hnorm,Finset.image_id,Finset.image_id]

/-- Complete initial arbitrary-origin/depth normalization: discard
only a largest original coarse remainder fibre, perform true local
graph zoom, choose the original uniform branching leaf class, and
produce the initial valid branch state with original ratio, exact
point/plate profile losses, and a genuine forward prefix bound. -/
theorem renBranch_initial_state
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (N T rank : ℕ) (hT : 0 < T)
    (o : Fin d→ℝ) (P : Finset (Fin d→ℤ))
    (S : Finset (RenGraphNetTube d)) (F : (Fin d→ℤ)→Finset (RenGraphNetTube d))
    (D:ℕ) (B C K Kt s q κ J:ℝ)
    (hB:0 ≤ B) (hC:0 ≤ C) (hK:1 ≤ K) (hKt:1 ≤ Kt) (hs:0 ≤ s) (hq:0 ≤ q) (hκ:0 ≤ κ)
    (hGeom : renGraphNiceGeometry basis (renDepthRadius N) B C o P S F D)
    (hpoint : renGraphPointProfile basis (renDepthRadius N) o P K s)
    (hPlateq : renGraphPlateProfile basis (renDepthRadius N) C P F D 1 Kt q)
    (hPlateκ : renGraphPlateProfile basis (renDepthRadius N) C P F D rank Kt κ)
    (hlog : (⟨0,N,0,P,S,F,D,B,C,1,Kt⟩ : RenBranchGraphState d).logBound J) :
    let m := N/T
    let r := N%T
    let L := (renBranchInitialFibreLoss d T B:ℝ)
    let Kinit := (2*J^2*K*L)*(((d*T+1:ℕ)^m:ℕ):ℝ)
    let A : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
    ∃ G : Finset (Fin d→ℤ), ∃ br:ℕ→ℕ, ∃ X : RenBranchGraphState d,
      G.Nonempty ∧ X.lo=0 ∧ X.hi=m ∧ X.parent=0 ∧ X.P=G ∧ X.B=d ∧ X.C=C+2 ∧ X.Kp=1 ∧
      X.Kt=8*J^2*Kt*max (A^q) (A^κ) ∧
      X.Valid basis G T m rank q κ ∧ X.logBound J ∧
      X.ratio ≤ 16*J^2*((S.card:ℝ)/D) ∧
      (∃ Q∈P.image (RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius r)),
        let P₀ := P.filter (fun p=>RenGraphNetTube.coarsePoint o (renDepthRadius N) (renDepthRadius r) p=Q)
        let ψ := RenGraphNetTube.zoomPoint N r Q
        let τ := RenGraphNetTube.zoomTag (renDepthRadius N) (renDepthRadius r)
          (RenGraphNetTube.gridPoint o (renDepthRadius r) Q)
        G⊆P₀.image ψ ∧ X.S⊆S.image τ ∧ ∀ p∈G,∀ u∈X.F p,
          ∃ z∈P₀, ∃ w∈F z, ψ z=p ∧ τ w=u) ∧
      (∀ p∈G,renBranchAddr T m p=0) ∧
      (∀ n < m,br n ≤ d*T ∧ ∀ z∈G.image (renBranchAddr T (n+1)),
        2^(br n) ≤ (renBranchDescendants G T n (n+1) z).card ∧
        (renBranchDescendants G T n (n+1) z).card ≤ 2^(br n+1)) ∧
      renGraphPointProfile basis (renDepthRadius (T*m)) 0 G Kinit s ∧
      (∀ E : ℝ, Kinit ≤ (2:ℝ)^E → ∀ i ≤ m,
        s*(i:ℝ)-(E+(i:ℝ))/(T:ℝ) ≤ renBranchForwardPath br m T i) := by
  dsimp only
  let m := N/T
  let r := N%T
  let L := (renBranchInitialFibreLoss d T B:ℝ)
  let δ := renDepthRadius N
  let Δ := renDepthRadius r
  let J₀ : ℝ := (Nat.log 2 S.card+1:ℕ)
  let A : ℝ := 1+(d:ℝ)*(5+C)+(2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d)+d+2*d*(C+1)
  let Kinit := (2*J^2*K*L)*(((d*T+1)^m:ℕ):ℝ)
  have hrN : r ≤ N := Nat.mod_le _ _
  have hrT : r ≤ T := (Nat.mod_lt _ hT).le
  have hdepth : N-r=T*m := by unfold r m; have H := Nat.div_add_mod N T; omega
  have hδ : 0<δ := renDepthRadius_pos N
  have hΔ : 0<Δ := renDepthRadius_pos r
  have hΔ1 : Δ ≤ 1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hL : 1 ≤ L := by
    have H := renBranchInitialFibreLoss_pos d T hB
    unfold L
    exact_mod_cast (show 1 ≤ renBranchInitialFibreLoss d T B by omega)
  have hJ1 : 1 ≤ J := hlog.1
  have hJ₀ : 1 ≤ J₀ := by unfold J₀; exact_mod_cast (show 1 ≤ Nat.log 2 S.card+1 by omega)
  have hJJ : J₀ ≤ J := hlog.2.2.1
  have hA : 1 ≤ A := by unfold A; nlinarith [show 0 ≤ (d:ℝ)*(5+C) by positivity,
    show 0 ≤ (2*(d:ℝ)*(B+1)+(d:ℝ)*(3*B+C)+1)*(1+2*d) by positivity,
    show 0 ≤ 2*(d:ℝ)*(C+1) by positivity,show 0 ≤ (d:ℝ) by positivity]
  obtain ⟨hPn,hD,hbound,hcanon,hhit⟩ := hGeom
  obtain ⟨Q,hQ,hP0,hPsize⟩ := renBranchInitial_largest_fibre basis o P hPn N r T hrN hrT hB hbound
  let P₀ := P.filter (fun p=>RenGraphNetTube.coarsePoint o δ Δ p=Q)
  have hP0sub : P₀⊆P := Finset.filter_subset _ _
  have hPsize' : (P.card:ℝ) ≤ L*P₀.card := by unfold L; exact_mod_cast hPsize
  have hP0profile := renGraph_pointProfile_sub basis δ o P P₀ K s L hδ (by linarith) hP0sub hPsize' hpoint
  have hKL : 1 ≤ K*L := one_le_mul_of_one_le_of_one_le hK hL
  have hLocal : ∀ c ρ,δ ≤ ρ → ρ ≤ Δ →
      (renGraphPointCubeCount basis o δ P₀ c ρ:ℝ) ≤ (K*L)*P₀.card*(ρ/Δ)^s := by
    intro c ρ hρ hρΔ
    have H := hP0profile c ρ hρ (hρΔ.trans hΔ1)
    exact H.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hδ.le.trans hρ) (le_div_self (hδ.le.trans hρ) hΔ hΔ1) hs)
      (by positivity))
  obtain ⟨Pz,Sz,Fz,Dz,hPz,hDz,hPzsub,hSzsub,hPzsize,hRatio,hBound,hCanon,hHit,hPoint,hPlate⟩ :=
    renGraph_zoom_local_nice basis N r hrN o Q P₀ S F D hD hP0 hB hC
      (fun p hp=>(Finset.mem_filter.mp hp).2) (fun p hp=>hbound p (hP0sub hp))
      hcanon (fun p hp=>hhit p (hP0sub hp))
  have hRootPz : ∀ p∈Pz,renBranchAddr T m p=0 := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hPzsub hp)
    exact (renBranchInitial_zoom_root o N T m r hrN hdepth Q z (Finset.mem_filter.mp hz).2).2
  obtain ⟨G,hGsub,hGn,hGsize,br,hbr⟩ := renBranchAddr_uniform_select T m Pz hPz
  have hroot : ∀ p∈G,renBranchAddr T m p=0 := fun p hp=>hRootPz p (hGsub hp)
  have hbr' : ∀ n < m,br n ≤ d*T ∧ ∀ z∈G.image (renBranchAddr T (n+1)),
        2^(br n) ≤ (renBranchDescendants G T n (n+1) z).card ∧
        (renBranchDescendants G T n (n+1) z).card ≤ 2^(br n+1) := by
    intro n hn
    refine ⟨(hbr n hn).1,?_⟩
    intro z hz
    exact ⟨((hbr n hn).2 z hz).1,((hbr n hn).2 z hz).2.le⟩
  let Knew := 8*J^2*Kt*max (A^q) (A^κ)
  have hKnew : 1 ≤ Knew := by
    unfold Knew
    have hmax : 1 ≤ max (A^q) (A^κ) := (Real.one_le_rpow hA hq).trans (le_max_left _ _)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ1)) hKt) hmax
  let X : RenBranchGraphState d := ⟨0,m,0,G,Sz,Fz,Dz,d,C+2,1,Knew⟩
  have hXgeom : renGraphNiceGeometry basis (renDepthRadius (T*m)) d (C+2) 0 G Sz Fz Dz := by
    rw [←hdepth]
    exact ⟨hGn,hDz,fun p hp=>hBound p (hGsub hp),hCanon,
      fun p hp=>⟨(hHit p (hGsub hp)).1,(hHit p (hGsub hp)).2.1,
        fun u hu=>((hHit p (hGsub hp)).2.2 u hu).1⟩⟩
  have hstate : X.Valid basis G T m rank q κ := by
    refine ⟨Nat.zero_le _,le_rfl,Nat.cast_nonneg _,by positivity,le_rfl,hKnew,?_,?_,?_,?_,?_⟩
    · simpa [X] using hXgeom
    · change G⊆renBranchNormalizedDescendants G T 0 m 0
      rw [renBranchInitial_zero_root_full G T m hroot]
    · change ((renBranchNormalizedDescendants G T 0 m 0).card:ℝ) ≤ (1:ℝ)*G.card
      rw [renBranchInitial_zero_root_full G T m hroot,one_mul]
    · intro p hp c W hW ρ hρ hρ1
      have H := hPlate 1 q Kt hq hKt (fun p hp=>hPlateq p (hP0sub hp)) p (hGsub hp) c W hW ρ (by simpa [X,hdepth] using hρ)
      rw [hdepth] at H
      simp only [X,Nat.sub_zero]
      rw [show C+2+1=C+3 by ring]
      apply H.trans
      change 8*J₀^2*Kt*A^q*Dz*ρ^q ≤ Knew*Dz*ρ^q
      unfold Knew
      have hh : 0≤ρ^q := Real.rpow_nonneg ((renDepthRadius_pos _).le.trans hρ) _
      gcongr
      exact le_max_left _ _
    · intro p hp c W hW ρ hρ hρ1
      have H := hPlate rank κ Kt hκ hKt (fun p hp=>hPlateκ p (hP0sub hp)) p (hGsub hp) c W hW ρ (by simpa [X,hdepth] using hρ)
      rw [hdepth] at H
      simp only [X,Nat.sub_zero]
      rw [show C+2+1=C+3 by ring]
      apply H.trans
      change 8*J₀^2*Kt*A^κ*Dz*ρ^κ ≤ Knew*Dz*ρ^κ
      unfold Knew
      have hh : 0≤ρ^κ := Real.rpow_nonneg ((renDepthRadius_pos _).le.trans hρ) _
      gcongr
      exact le_max_right _ _
  have hPzcard : Pz.card ≤ P.card :=
    (Finset.card_le_card hPzsub).trans
      (Finset.card_image_le.trans (Finset.card_le_card hP0sub))
  have hSzcard : Sz.card ≤ S.card := (Finset.card_le_card hSzsub).trans Finset.card_image_le
  have hXlog : X.logBound J :=
    RenBranchGraphState.logBound_sub _ X J hlog
      ((Finset.card_le_card hGsub).trans hPzcard) hSzcard
  have hXratio : X.ratio ≤ 16*J^2*((S.card:ℝ)/D) := by
    have hDR : 0<(D:ℝ) := by exact_mod_cast hD
    have hDzR : 0<(Dz:ℝ) := by exact_mod_cast hDz
    unfold RenBranchGraphState.ratio
    change (Sz.card:ℝ)/Dz ≤ _
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hDzR hDR).mpr
    apply hRatio.trans
    gcongr
  have hK' : renGraphPointProfile basis (renDepthRadius (T*m)) 0 Pz (2*J^2*K*L) s := by
    intro c ρ hρ hρ1
    have H := hPoint s (K*L) hs hKL hLocal c ρ (by rwa [hdepth]) hρ1
    rw [hdepth] at H
    change (renGraphPointCubeCount basis 0 (renDepthRadius (T*m)) Pz c ρ:ℝ) ≤ 2*J₀^2*(K*L)*Pz.card*ρ^s at H
    calc
      _ ≤ _ := H
      _ ≤ 2*J^2*(K*L)*Pz.card*ρ^s := by
        have hh : 0≤ρ^s := Real.rpow_nonneg ((renDepthRadius_pos _).le.trans hρ) _
        gcongr
      _ = _ := by ring
  have hGsize' : (Pz.card:ℝ) ≤ (((d*T+1)^m:ℕ):ℝ)*G.card := by exact_mod_cast hGsize
  have hProfG : renGraphPointProfile basis (renDepthRadius (T*m)) 0 G Kinit s :=
    renGraph_pointProfile_sub basis _ 0 Pz G _ s _ (renDepthRadius_pos _)
      (by positivity) hGsub hGsize' hK'
  have hKinit : 1 ≤ Kinit := by
    unfold Kinit
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hJ1)) hK) hL)
      (by exact_mod_cast (show 1 ≤ (d*T+1)^m from Nat.one_le_pow _ _ (by omega)))
  refine ⟨G,br,X,hGn,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hstate,hXlog,hXratio,?_,hroot,hbr',hProfG,?_⟩
  · refine ⟨Q,hQ,hGsub.trans hPzsub,hSzsub,?_⟩
    intro p hp u hu
    exact ((hHit p (hGsub hp)).2.2 u hu).2
  · intro E hE
    exact renBranchForwardPath_prefix basis 0 G hGn m T hT br
      (fun n hn z hz=>(hbr' n hn).2 z hz) 0 hroot Kinit s E hKinit hs hE hProfG

end
end Falconer
