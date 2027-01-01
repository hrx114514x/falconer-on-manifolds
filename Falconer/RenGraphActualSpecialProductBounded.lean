import Falconer.RenGraphGoodOriginalLocals
import Falconer.RenGraphSpecialGoodParent
import Falconer.RenGraphRichLocalProduct
import Falconer.RenGraphProductActualGeometry

namespace Falconer
noncomputable section
open Classical
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option maxHeartbeats 1200000 in
/-- Actual geometric finite product ready configuration: all
longitudinal and transverse profiles and original witness incidences
are attached to the same selected original special parent tube.
The remaining slicing contradiction is explicitly separate. -/
theorem renGraph_actual_special_product_bounded
    (b : OrthonormalBasis (Fin d) ℝ E) (n k : ℕ) (hk : k+1  ≤  d)
    (o : Fin d → ℝ) (P Pc : Finset (Fin d → ℤ)) (T Tc : Finset (RenGraphNetTube d))
    (F Fc : (Fin d → ℤ) → Finset (RenGraphNetTube d)) (D Dc : ℕ)
    (B C Bc Cc q t κ β Kpc Kpz Kt Ktc KtM H₀ : ℝ)
    (hB : 0  ≤  B) (hC : 0  ≤  C) (hBc : 0  ≤  Bc) (hCc : 0  ≤  Cc)
    (hq : 0  ≤  q) (hqt : q  ≤  t) (hβ : 0<β) (hβt : β  ≤  t-(k:ℝ)) (hβκ : β  ≤  κ)
    (hKpc : 1  ≤  Kpc) (hKpz : 1  ≤  Kpz) (hKt : 1  ≤  Kt) (hKtc : 1  ≤  Ktc) (hKtM : 1  ≤  KtM) (hH₀ : 0<H₀)
    (hgeom : renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D)
    (hgeomc : renGraphNiceGeometry b (renDepthRadius n) Bc Cc o Pc Tc Fc Dc)
    (hplate : renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q)
    (hpc : renGraphPointProfile b (renDepthRadius n) o Pc Kpc t)
    (htc1 : renGraphPlateProfile b (renDepthRadius n) Cc Pc Fc Dc 1 Ktc q)
    (htcM : renGraphPlateProfile b (renDepthRadius n) Cc Pc Fc Dc (k+1) KtM κ)
    (hPc : Pc⊆P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) (renDepthRadius n)))
    (hlocal : ∀ Q∈Pc,∀ c r,renDepthRadius (2*n)  ≤  r  → r  ≤  renDepthRadius n  →
      (renGraphPointCubeCount b o (renDepthRadius (2*n)) (renOriginalCoarseFibre n o P Q) c r:ℝ)  ≤
        Kpz*(renOriginalCoarseFibre n o P Q).card*(r/renDepthRadius n)^t)
    (hcap : ∀ U∈Tc,(renParentFibre T (RenGraphNetTube.coarseTag (renDepthRadius (2*n)) (renDepthRadius n)) U).card*Tc.card  ≤  2*T.card)
    (hmass : ∀ Q∈Pc,∀ U∈Fc Q,
      let P₀ := renOriginalCoarseFibre n o P Q
      let τ := RenGraphNetTube.coarseTag (d:=d) (renDepthRadius (2*n)) (renDepthRadius n)
      (D:ℝ)*P₀.card  ≤  H₀*Dc*(renParentFibre (renParentEdges P₀ T F) (fun e=>τ e.2) U).card) :
    let δ := renDepthRadius (2*n)
    let Δ := renDepthRadius n
    let M := (Ktc*(renGraphPairPlateCost d Bc Cc)^q*Dc*Δ^q)*((1+(n+1:ℕ)*2^t)*(Kpc*4^t))
    let Λ := 128*M^2*(Pc.card:ℝ)^2/(Dc:ℝ)^2
    let L₀ : ℝ := ((2*⌈2*Cc⌉₊+1)^(d-1):ℕ)
    let R := max 1 (2*(d:ℝ))
    let A := renGraphAxisBandCost d Bc Cc
    let Cq := (1+(n+1:ℕ)*2^q)^2*(Kpz*4^t)*(Ktc*A^q)
    let Cp := (2*R+1)^k*2^t*(Kpz*4^t)
    let Cβ := (1+(n+1:ℕ)*2^β)^(k+2)*Cp^(k+1)*(KtM*A^κ)
    let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
    let L := renOriginalFineParentDegreeCost d B C Kt q*D*Δ^q
    let a := (D:ℝ)/(2*H₀*Dc*L)
    let κ' := (β/2)/((k+2:ℕ):ℝ)
    let Kq := (16*Cq/a^2)*2^q
    let Kκ := max 1 (((4*Cβ*(2/a)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
    let J : ℝ := (Nat.log 2 P.card+1:ℕ)
    let A₀ := max 1 (d:ℝ)
    ∃ U∈Tc, ∃ Q₀ : Finset (Fin d → ℤ),∃ Y : Finset ℤ,∃ X : ℤ → Finset (Fin d → ℤ),
      let T₀ := T.filter fun t=>t.coarseTag δ Δ=U
      let T' := T₀.image (RenGraphNetTube.anisotropicTag (2*n) n U)
      let Z := Y.biUnion fun y=>(X y).image (U.productPoint y)
      ∃ G : (Fin d → ℤ) → Finset (RenGraphNetTube d),
        Q₀.Nonempty ∧ Y.Nonempty ∧
        (Dc:ℝ)*Pc.card  ≤  8*Tc.card*Q₀.card ∧ (Q₀.card:ℝ)  ≤  2*L₀*Y.card ∧
        (∀ y∈Y,|o U.chart+Δ*(y:ℝ)|  ≤  Bc) ∧
        (∀ c r,Δ  ≤  r  →  ((Y.filter fun y:ℤ=>|o U.chart+Δ*(y:ℝ)-c|  ≤  r).card:ℝ)  ≤
          ((4*Λ/(Q₀.card:ℝ)^2)*L₀*(4*Cc+4)^(t-q))*Y.card*r^(t-q)) ∧
        (∀ y∈Y, (X y).Nonempty ∧ 1  ≤  Kq*A₀^q*Δ^q*J*(X y).card ∧
          (∀ w∈X y,w U.chart=0 ∧ ‖renSampleCellCorner b 0 Δ w‖  ≤  (d:ℝ)*(Bc+C+3)) ∧
          (∀ c:E,∀ r ≥ Δ,(((X y).filter fun w=>‖renSampleCellCorner b 0 Δ w-c‖  ≤  r).card:ℝ)  ≤
            2*J*Kq*((d:ℝ)+1)^q*(X y).card*r^q) ∧
          (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ Δ,
            (((X y).filter fun w=>‖Wᗮ.orthogonalProjection (renSampleCellCorner b 0 Δ w-c)‖  ≤  r).card:ℝ)  ≤
            2*J*Kκ*((d:ℝ)+1)^κ'*(X y).card*r^κ')) ∧
        T'.card*Tc.card  ≤  2*T.card ∧
        (∀ t∈T',t.canonical ∧ t.chart=U.chart ∧∀ i,|t.sl Δ i|  ≤  1 ∧ |t.it Δ i|  ≤  1) ∧
        (∀ p∈Z,G p⊆T' ∧ D/(2*H₀*Dc)  ≤  ((G p).card:ℝ) ∧
          ∀ t∈G p,t.hit Δ ((C+2)*Δ) (RenGraphNetTube.gridPoint (U.productOrigin o) Δ p)) := by
  dsimp only
  let δ := renDepthRadius (2*n)
  let Δ := renDepthRadius n
  let M := (Ktc*(renGraphPairPlateCost d Bc Cc)^q*Dc*Δ^q)*((1+(n+1:ℕ)*2^t)*(Kpc*4^t))
  let Λ := 128*M^2*(Pc.card:ℝ)^2/(Dc:ℝ)^2
  let L₀ : ℝ := ((2*⌈2*Cc⌉₊+1)^(d-1):ℕ)
  let R := max 1 (2*(d:ℝ))
  let A := renGraphAxisBandCost d Bc Cc
  let Cq : ℝ := (1+(n+1:ℕ)*(2:ℝ)^q)^2*(Kpz*4^t)*(Ktc*A^q)
  let Cp : ℝ := (2*R+1)^k*(2:ℝ)^t*(Kpz*4^t)
  let Cβ : ℝ := (1+(n+1:ℕ)*(2:ℝ)^β)^(k+2)*Cp^(k+1)*(KtM*A^κ)
  let H := max 1 (Real.sqrt ((R^2)^(k+1)*((Nat.factorial (k+1):ℝ)*((k+1:ℕ):ℝ)*(4/R))))
  let L := renOriginalFineParentDegreeCost d B C Kt q*D*Δ^q
  let a := (D:ℝ)/(2*H₀*Dc*L)
  let κ' := (β/2)/((k+2:ℕ):ℝ)
  let Kq := (16*Cq/a^2)*2^q
  let Kκ := max 1 (((4*Cβ*(2/a)^(k+2))*H^β)^(1/((k+2:ℕ):ℝ)))
  let J : ℝ := (Nat.log 2 P.card+1:ℕ)
  let A₀ := max 1 (d:ℝ)
  have hΔ := renDepthRadius_pos n
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hgeom.2.1
  have hDc0 : 0<(Dc:ℝ) := by exact_mod_cast hgeomc.2.1
  have hA : 0<A := by dsimp [A,renGraphAxisBandCost]; positivity
  have hCq : 0<Cq := by dsimp [Cq]; positivity
  have hCβ : 0  ≤  Cβ := by dsimp [Cβ,Cp]; positivity
  have hH : 0  ≤  H := by dsimp [H]; positivity
  have hL : 0<L := by dsimp [L,renOriginalFineParentDegreeCost]; positivity
  have ha : 0<a := by dsimp [a]; positivity
  have hκ' : 0  ≤  κ' := by dsimp [κ']; positivity
  have hKq : 0<Kq := by dsimp [Kq]; positivity
  have hKκ : 0  ≤  Kκ := by dsimp [Kκ]; positivity
  obtain ⟨G₀,hG₀,hgood⟩ := renGraph_good_original_locals b n k hk q t κ β Bc Cc Kpz Ktc KtM
    hq hqt hβ hβt hβκ hBc hCc hKpz hKtc hKtM o P Pc Tc Fc Dc hgeomc hPc hlocal htc1 htcM
  obtain ⟨U,hU,Q₀,Q₁,Y,Q,hQ₀,hQ₁sub,hQ₀sub,hQsize,hQ₁size,hYsize,hY,hQ,hYprofile⟩ :=
    renGraph_special_good_parent b n Bc Cc Kpc Ktc q t hBc hCc hKpc hKtc hq hqt o Pc Tc Fc G₀ Dc
      hgeomc hpc htc1 hG₀
  have hYnon : Y.Nonempty := by
    rw [hY]
    apply Finset.Nonempty.image
    apply Finset.card_pos.mp
    by_contra! h
    have hh := Nat.le_zero.mp h
    rw [hh,Nat.cast_zero,mul_zero] at hQ₁size
    exact (not_lt_of_ge hQ₁size) (by exact_mod_cast hQ₀.card_pos)
  let good := fun y (Z : Finset (Fin d → ℤ)) (rep : (Fin d → ℤ) → Fin d → ℤ) =>
    y∈Y  →  Z.Nonempty ∧ 1  ≤  Kq*A₀^q*Δ^q*J*Z.card ∧
      (∀ w∈Z,w U.chart=0 ∧ rep w∈renOriginalCoarseFibre n o P (Q y) ∧
        D/(2*H₀*Dc)  ≤  (((F (rep w)).filter fun t=>t.coarseTag δ Δ=U).card:ℝ) ∧
        ∀ i≠U.chart,|RenGraphNetTube.gridPoint 0 Δ w i-
          U.anisotropicPoint Δ (RenGraphNetTube.gridPoint o δ (rep w)) i|  ≤  Δ) ∧
      (∀ c:E,∀ r ≥ Δ,((Z.filter fun w=>‖renSampleCellCorner b 0 Δ w-c‖  ≤  r).card:ℝ)  ≤
        2*J*Kq*((d:ℝ)+1)^q*Z.card*r^q) ∧
      (∀ c:E,∀ W:Submodule ℝ E,Module.finrank ℝ W=k  → ∀ r ≥ Δ,
        ((Z.filter fun w=>‖Wᗮ.orthogonalProjection (renSampleCellCorner b 0 Δ w-c)‖  ≤  r).card:ℝ)  ≤
        2*J*Kκ*((d:ℝ)+1)^κ'*Z.card*r^κ')
  have hex (y : ℤ) : ∃ Z rep, good y Z rep := by
    by_cases hy : y∈Y
    · obtain ⟨hQ₁,hyQ,hUG⟩ := hQ y hy
      have hQc := hQ₀sub (hQ₁sub hQ₁)
      have hUF := (hG₀ (Q y) hQc).1 hUG
      let P₀ := renOriginalCoarseFibre n o P (Q y)
      have hP₀ : P₀.Nonempty := by
        obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (hPc hQc)
        exact ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
      have hPsub : P₀⊆P := Finset.filter_subset _ _
      obtain ⟨Z,rep,hZ,hsize,hrep,hb,ht⟩ :=
        renGraph_rich_local_product b n k (by omega) o (Q y) U P T F D Dc B C Kt q β H₀ Cq Cβ H
          hB hC hKt hq hβ hH₀ hgeomc.2.1 hCq hCβ hH hgeom hplate hP₀ (hmass (Q y) hQc U hUF)
          (hgood (Q y) hQc U hUG)
      let J₀ : ℝ := (Nat.log 2 P₀.card+1:ℕ)
      have hJ : J₀  ≤  J := by dsimp [J₀,J]; exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (Finset.card_le_card hPsub)) 1
      refine ⟨Z,rep,fun _=>⟨hZ,hsize.trans ?_,hrep,?_,?_⟩⟩
      · gcongr
      · intro c r hr
        exact (hb c r hr).trans (by gcongr; exact Real.rpow_nonneg (hΔ.le.trans hr) _)
      · intro c W hW r hr
        exact (ht c W hW r hr).trans (by gcongr; exact Real.rpow_nonneg (hΔ.le.trans hr) _)
    · exact ⟨∅,fun _=>0,fun h=>(hy h).elim⟩
  choose X rep hgoodX using hex
  have hrep : ∀ y∈Y,∀ z∈X y,rep y z∈P ∧
      RenGraphNetTube.coarsePoint o δ Δ (rep y z)=Q y ∧
      (∀ i≠U.chart,|RenGraphNetTube.gridPoint 0 Δ z i-
        U.anisotropicPoint Δ (RenGraphNetTube.gridPoint o δ (rep y z)) i|  ≤  Δ) ∧
      D/(2*H₀*Dc)  ≤  (((F (rep y z)).filter fun t=>t.coarseTag δ Δ=U).card:ℝ) := by
    intro y hy z hz
    obtain ⟨h0,hp,hdeg,htrans⟩ := (hgoodX y hy).2.2.1 z hz
    exact ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,htrans,hdeg⟩
  obtain ⟨G,hT'card,hcanon,hGgeom,hGdeg⟩ :=
    renGraph_product_actual_geometry n U C hC o P T F Y X Q rep ((D:ℝ)/(2*H₀*Dc)) (by positivity)
      (fun y hy=>(hQ y hy).2.1) (fun y hy z hz=>((hgoodX y hy).2.2.1 z hz).1) hrep
      (fun p hp=>⟨(hgeom.2.2.2.2 p hp).1,(hgeom.2.2.2.2 p hp).2.2⟩)
      (fun t ht=>(hgeom.2.2.2.1 t ht).1) (hgeomc.2.2.2.1 U hU).1
  have hYs : (Q₀.card:ℝ) ≤ 2*L₀*Y.card := hQ₁size.trans ((mul_le_mul_of_nonneg_left hYsize (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  have hyBound (y : ℤ) (hy : y∈Y) : |o U.chart+Δ*(y:ℝ)| ≤ Bc := by
    have hQc := hQ₀sub (hQ₁sub (hQ y hy).1)
    have hh := (PiLp.norm_apply_le (b.repr (renSampleCellCorner b o Δ (Q y))) U.chart).trans_eq
      (b.repr.norm_map (renSampleCellCorner b o Δ (Q y)))
    have he : b.repr (renSampleCellCorner b o Δ (Q y)) U.chart=o U.chart+Δ*(y:ℝ) := by
      unfold renSampleCellCorner
      rw [renGraphLift_coord]
      simp [RenGraphNetTube.gridPoint,(hQ y hy).2.1]
    rw [he,Real.norm_eq_abs] at hh
    exact hh.trans (hgeomc.2.2.1 (Q y) hQc)
  let T₀ := T.filter fun t=>t.coarseTag δ Δ=U
  let T' := T₀.image (RenGraphNetTube.anisotropicTag (2*n) n U)
  have hTbounds (t : RenGraphNetTube d) (ht : t∈T') :
      t.canonical ∧ t.chart=U.chart ∧∀ i,|t.sl Δ i| ≤ 1 ∧ |t.it Δ i| ≤ 1 := by
    have hts := hcanon t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    have hvU := (Finset.mem_filter.mp hv).2
    have hc : v.chart=U.chart := by simpa [RenGraphNetTube.coarseTag] using congrArg RenGraphNetTube.chart hvU
    have ⟨hs,hi⟩ := RenGraphNetTube.anisotropicTag_parent_bounds (2*n) n (by omega) U v hvU
    rw [show 2*n-n=n by omega] at hi
    exact ⟨hts.1,hc,fun i=>⟨hts.2 i,hi i⟩⟩
  have hXbound (y : ℤ) (hy : y∈Y) (w : Fin d→ℤ) (hw : w∈X y) :
      ‖renSampleCellCorner b 0 Δ w‖ ≤ (d:ℝ)*(Bc+C+3) := by
    let p := U.productPoint y w
    let Z := Y.biUnion fun y=>(X y).image (U.productPoint y)
    have hp : p∈Z := Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image_of_mem _ hw⟩
    obtain ⟨hsub,hdeg,hhit⟩ := hGgeom p hp
    have hF : (G p).Nonempty := Finset.card_pos.mp (by
      have hh : 0<(D:ℝ)/(2*H₀*Dc) := by positivity
      exact_mod_cast hh.trans_le hdeg)
    obtain ⟨t,ht⟩ := hF
    obtain ⟨htcanon,htchart,htbound⟩ := hTbounds t (hsub ht)
    let x := RenGraphNetTube.gridPoint (U.productOrigin o) Δ p
    have hlong : |x t.chart| ≤ Bc := by simpa [x,p,htchart,RenGraphNetTube.productOrigin,RenGraphNetTube.productPoint,RenGraphNetTube.gridPoint] using hyBound y hy
    have hcoord (i : Fin d) : |x i| ≤ Bc+C+3 := by
      have h := hhit t ht i
      have h1 := abs_add_le (x i-(t.sl Δ i*x t.chart+t.it Δ i)) (t.sl Δ i*x t.chart+t.it Δ i)
      rw [sub_add_cancel] at h1
      have h2 := abs_add_le (t.sl Δ i*x t.chart) (t.it Δ i)
      have h3 : |t.sl Δ i*x t.chart| ≤ Bc := by rw [abs_mul]; exact (mul_le_mul (htbound i).1 hlong (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      have hΔ1 : Δ ≤ 1 := by unfold Δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
      exact h1.trans (by linarith [h, (htbound i).2,mul_le_mul_of_nonneg_left hΔ1 (show 0 ≤ C+2 by linarith)])
    change ‖renGraphLift b (RenGraphNetTube.gridPoint 0 Δ w)‖ ≤ _
    apply renGraphLift_coord_bound b _ (by linarith)
    intro i
    by_cases hi : i=U.chart
    · subst i
      have he := ((hgoodX y hy).2.2.1 w hw).1
      simp [RenGraphNetTube.gridPoint,he,hBc,hC]
      linarith
    · simpa [x,p,RenGraphNetTube.productOrigin,RenGraphNetTube.productPoint,hi,RenGraphNetTube.gridPoint] using hcoord i
  refine ⟨U,hU,Q₀,Y,X,G,hQ₀,hYnon,hQsize,hYs,hyBound,hYprofile,?_,?_,hTbounds,hGgeom⟩
  · intro y hy
    obtain ⟨h1,h2,h3,h4,h5⟩ := hgoodX y hy
    exact ⟨h1,h2,fun z hz=>⟨(h3 z hz).1,hXbound y hy z hz⟩,h4,h5⟩
  · rw [hT'card]
    exact hcap U hU

end
end Falconer
