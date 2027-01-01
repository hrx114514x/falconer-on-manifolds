import Falconer.RadialActualSelectedBad
import Falconer.RadialMiddleRenNonintegerBad
import Falconer.RadialActualContactChoices
import Falconer.PlateAmbientSwap
import Falconer.RadialActualLossParameters

/-! The two actual outer contact factors are paid on the selected fixed
mesh tree. Their profile bounds follow from the actual retained class
representative, rather than extra assumed inequalities. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

set_option maxHeartbeats 2000000 in
theorem PlateAmbientFamily.coordinate_prepared_of_noninteger_dual
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hroot : (μ.map coord) C.carrier = 1)
    (Log : E × E → E) (rel : Set (E×E)) (m : ℕ) (omegaVal bandExp : ℝ)
    (Fam : PlateAmbientFamily C D coord μ ν Log rel m omegaVal bandExp)
    (O Orev : Set (E × E)) (P Z : Set E)
    (hO : IsOpen O) (hOrev : IsOpen Orev)
    (hLog : ContDiffOn ℝ ∞ Log O) (hLogrev : ContDiffOn ℝ ∞ Log Orev)
    (hn : ∀ p∈O, Log p≠0) (hnrev : ∀ p∈Orev, Log p≠0)
    (hPm : MeasurableSet P)
    (hD : ∀ y ∈ D.carrier, coord.symm y ∈ P)
    (hZP : Z ×ˢ P ⊆ Orev)
    (hC : ∀ x ∈ C.carrier, coord.symm x ∈ Z) (hPZ : P ×ˢ Z ⊆ O)
    (hsep : Disjoint P Z) (x₀ : E) {δ K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hP : P ⊆ closedBall x₀ δ) (hZ : Z ⊆ closedBall x₀ δ)
    (hgeo : ∀ x ∈ closedBall x₀ δ, ∀ x' ∈ closedBall x₀ δ, ∀ y ∈ closedBall x₀ δ,
      x ≠ x' → y ≠ x → y ≠ x' → ∀ r ≥ 0,
      ‖radialLogDirection Log y x-radialLogDirection Log y x'‖ ≤ r →
        ‖radialLogDirection Log x x'-radialLogDirection Log x y‖ ≤ K*r/dist x x' ∨
        ‖radialLogDirection Log x x'-(-radialLogDirection Log x y)‖ ≤ K*r/dist x x')
    {c h lam err ε q s t : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlam : 0 < lam) (hlamθ : lam ≤ (c*h/20)/400)
    (herr : err ≤ (c*h/20)/32) (hε : 0 ≤ ε)
    (hεθ : ε ≤ (c*h/20)/16) (hq : 0 ≤ q)
    {Ldir : ℝ} (hLdir : 0 ≤ Ldir)
    (hradius : L = 2+Ldir*C.side)
    (hLip : ∀ p, ∀ z ∈ C.carrier, ∀ z' ∈ C.carrier,
      dist (radialLogBoxBorel Log O P (p,coord.symm z))
        (radialLogBoxBorel Log O P (p,coord.symm z')) ≤ Ldir*dist z z')
    (Kbox : Set (E×E)) (hPK : P ×ˢ Z ⊆ Kbox)
    {u H : ℝ} (hu : 0<u) (hH : 0≤H)
    (hgeom : ∀ p ∈ Kbox, ∀ v : E,
      let e := radialLogDirection Log p.2 p.1
      let D := fderiv ℝ (radialLogDirection Log p.1) p.2
      ‖e‖ = 1 ∧ D e = 0 ∧ (⟪e,v⟫_ℝ = 0 → u*‖v‖ ≤ ‖D v‖))
    (hTaylor : ∀ x z₀ : E, ∀ V : Set E, ∀ r : ℝ,
      Convex ℝ V → (x,z₀) ∈ Kbox → (∀ y ∈ V, (x,y) ∈ Kbox) →
      V ⊆ closedBall z₀ r →
      ∀ y ∈ V, ∀ z ∈ V,
        ‖radialLogDirection Log x y-radialLogDirection Log x z-
          fderiv ℝ (radialLogDirection Log x) z₀ (y-z)‖ ≤ H*r*‖y-z‖)
    (vol : Measure E) [vol.IsAddHaarMeasure]
    (iso : E ≃ₗᵢ[ℝ] RenGraphSampleSpace d) (hd : 0<d)
    (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
    (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
    (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
    (hsmall : ‖coord.symm.toContinuousLinearMap‖*C.side<1)
    {Kfrost t' η η' uLoss εRen β : ℝ}
    (hKfrost : 0≤Kfrost)
    (hF : ∀ y r, 0<r → (μ.map coord) (closedBall y r) ≤ ENNReal.ofReal (Kfrost*r^s))
    (hqt : q<t) (hts : t<s) (hsd : s≤d)
    (herr0 : 0<err) (herr' : err≤(s-t)/4)
    (hhH : h<radialContactH s t q d)
    (ht' : 0≤t') (htt' : t'≤t) (ℓ : ℕ) (hqlo : (ℓ:ℝ)<q) (hqhi : q<(ℓ+1:ℕ))
    (hη : 0<η) (hηgap : η<η') (hηu : η'≤uLoss) (hcu : c≤uLoss) (huLoss : 0<uLoss)
    (hεRen : 10*uLoss<εRen)
    (hβ : 0<β) (hβtrim : β≤lam/2) (hloss1 : 11*lam≤η*h/4) (hloss2 : ε+β≤η*h/4)
    (ND : ℕ)
    (hdeep : ∀ n≥ND,
      renGraphDualNiceLowerAt basis n (ℓ+1) q t' (q-(ℓ:ℝ)) εRen 1
        (2*(4*((L+2*(H*(‖coord.symm.toContinuousLinearMap‖*C.side)^2))/u)+2)+5)) :
    ∃ N₀ : ℕ, ∀ N≥N₀, ∀ G ⊆ Fam.ΓN N, MeasurableSet G →
      radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log)
        (radialLogDirection Log)) G q ε N →
      Nonempty (RadialActualIndependentPrepared (μ.map coord) ν
        ((Prod.map coord.symm id) ⁻¹' G)
        (fun p => radialLogBoxBorel Log O P (p.1,coord.symm p.2))
        ((2:ℝ)^N) q c h (radialDepthRadius N) β 2 (List ℕ) (RadialGridNode d)) := by
  classical
  haveI : IsProbabilityMeasure (μ.map coord) := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hspos : 0<s-t := sub_pos.mpr hts
  have hA : 0<radialContactA s t d := by unfold radialContactA; positivity
  let W := 4*((L+2*(H*(‖coord.symm.toContinuousLinearMap‖*C.side)^2))/u)+2
  have hW : 0≤W := by dsimp [W]; positivity
  have ht : 0≤t := ht'.trans htt'
  obtain ⟨M,hM,Nc,hchoice⟩ := C.radialFixedMesh_choices_eventual (μ.map coord) hroot
    hKfrost hq hqt hts hsd herr0 herr' hlam hβtrim hh hhH hA hF
  obtain ⟨Nb,hbadonly⟩ := C.radialActualMesh_selected_bad_eventual coord (μ.map coord) ν hroot
    Log O P Z hC hPZ hsep x₀ hK hL hP hZ hgeo hc hh hlam hlamθ herr hε hεθ hq
    hLdir hradius hLip Kbox hPK hu hH hgeom hTaylor vol (s:=s) (t:=t)
  obtain ⟨Nr,hren⟩ := Fam.coordinate_middle_bad_fibre_of_noninteger_dual C D coord iso hd basis volE volP μ ν hroot
    Log rel m omegaVal bandExp hsmall ℓ hqlo hqhi ht' hη.le hηgap hc.le hηu hcu huLoss hεRen hW (Cwidth:=W)
  let A := C.side/max 1 ‖coord.toContinuousLinearMap‖
  have hA0 : 0<A := div_pos C.pos (zero_lt_one.trans_le (le_max_left _ _))
  let Cnum := max ((7:ℝ)^d*2^t*(max 1 A/A)^t) (max 1 Fam.cap_const)
  have hCnum : 0≤Cnum := (by positivity : 0≤(7:ℝ)^d*2^t*(max 1 A/A)^t).trans (le_max_left _ _)
  obtain ⟨Nnum,hnum⟩ := eventually_atTop.1 (radialMiddle_numeric_eventual_fixed hCnum ht hh hη)
  obtain ⟨Ng,hNg⟩ := exists_nat_gt (((max Nr ND:ℕ):ℝ)/h)
  refine ⟨max (max Nc Nb) (max Nnum Ng),?_⟩
  intro N hN G hG hGm hcap
  have hNc := (le_max_left Nc Nb).trans ((le_max_left _ _).trans hN)
  have hNb := (le_max_right Nc Nb).trans ((le_max_left _ _).trans hN)
  have hNnum := (le_max_left Nnum Ng).trans ((le_max_right _ _).trans hN)
  have hNg' := (le_max_right Nnum Ng).trans ((le_max_right _ _).trans hN)
  obtain ⟨hNpos,hgap,hmesh,hcontact,hAmesh,htrim,ref,a,b,hcert,hab⟩ := hchoice N hNc
  let Γ := (Prod.map coord.symm id) ⁻¹' G
  have hΓm : MeasurableSet Γ := hGm.preimage (coord.symm.continuous.measurable.prodMap measurable_id)
  have hbox := Fam.subset_box C D coord μ ν Log rel m omegaVal bandExp Z P hC hD N
  have hΓbox : Γ ⊆ C.carrier ×ˢ P := by
    intro p hp
    have hpG : (coord.symm p.1,p.2) ∈ G := hp
    have hpFam := hG hpG
    have hpTab : (coord (coord.symm p.1),coord p.2) ∈ plateCoarseSet C D Fam.grid omegaVal N := by
      simpa only [Fam.ΓN_exact N,plateAmbientCoarse,mem_preimage,Prod.map] using hpFam
    obtain ⟨aa,bb,hab,ha,hb⟩ := (plateTable_mem C D _ _ _).mp hpTab
    exact ⟨by simpa using C.descend_subset aa ha,(hbox hpFam).2⟩
  have hπ : Measurable (fun p : E×(Fin d→ℝ) => radialLogBoxBorel Log O P (p.1,coord.symm p.2)) :=
    (radialLogBoxBorel_measurable Log O P hO hLog hn hPm).comp
      (measurable_id.prodMap coord.symm.continuous.measurable)
  let rev := fun p : (Fin d→ℝ)×E => radialLogBorel Log Orev (coord.symm p.1,p.2)
  have hrev : Measurable rev := (radialLogBorel_measurable Log Orev hOrev hLogrev hnrev).comp
    (coord.symm.continuous.measurable.prodMap measurable_id)
  have hrevActual : ∀ p∈Γ, rev p=radialLogDirection Log (coord.symm p.1) p.2 :=
    fun p hp => radialLogBorel_eq Log Orev _ (hZP ⟨hC _ (hΓbox hp).1,(hΓbox hp).2⟩)
  have hcapΓ (z : Fin d→ℝ) (v : E) (r : ℝ) (hr : radialDepthRadius N≤r) (hr1 : r≤1) :
      (ν.restrict (Prod.mk z ⁻¹' Γ)) ((fun p => radialLogDirection Log (coord.symm z) p) ⁻¹' closedBall v r)
        ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^q) := by
    rw [Measure.restrict_apply' (hΓm.preimage measurable_prodMk_left),inter_comm]
    have hh := hcap (Sum.inl (coord.symm z,v)) r hr hr1
    change ν ({y | (coord.symm z,y)∈G} ∩ (radialLogDirection Log (coord.symm z)) ⁻¹' closedBall v r) ≤ _ at hh
    have he : ((2:ℝ)^N)^ε = (2:ℝ)^(ε*N) := by
      rw [← Real.rpow_natCast 2 N,← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),mul_comm]
    rw [he]
    exact hh
  obtain ⟨grid,hgridCount,hgridBound,hgridCover,hpred⟩ := hbadonly N hNb M hM hgap β hqt hts hsd herr'
    hcontact hAmesh Γ hΓm hΓbox htrim hπ hcapΓ rev hrev hrevActual ref a b hcert hab
  apply hpred
  dsimp only
  intro l hl n hn'
  let Rn := (2:ℝ)^N
  let Lvs := C.radialRetainedLeaves (μ.map coord) (ENNReal.ofReal (Rn^(-lam))) N
  let Ql := C.radialOriginalClass (μ.map coord) Rn lam (radialFixedDepthMesh N M) Lvs l
  let tree := radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
  let Γ₀ := Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad (μ.map coord) lam N M)
  have hv := (hcert l hl).2.2
  have hrel : h ≤ (b l:ℝ)/N-(a l:ℝ)/N := hcontact.trans hv.2.2.2.1.le
  have hrel' : h ≤ ((b l-a l:ℕ):ℝ)/N := by rw [Nat.cast_sub (hab l).1]; convert hrel using 1 <;> ring
  have hdepth : max Nr ND ≤ b l-a l := by
    have hNreal : (0:ℝ)<N := by exact_mod_cast hNpos
    have h1 := (le_div_iff₀ hNreal).mp hrel'
    have hNge : (Ng:ℝ)≤N := by exact_mod_cast hNg'
    have h2 := (div_lt_iff₀ hh).mp (hNg.trans_le hNge)
    apply Nat.le_of_lt
    exact_mod_cast (show ((max Nr ND:ℕ):ℝ)<(b l-a l:ℕ) by nlinarith)
  have hNR := (le_max_left Nr ND).trans hdepth
  have hND := (le_max_right Nr ND).trans hdepth
  have hn'' : n∈radialGridParents (radialFrostmanContactLevels (a l) (b l) N) 1 := hn'
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn''
  obtain ⟨v,hvlen,rfl⟩ := (FrostmanCube.frontier_spec _).mp hp
  have hp' : p.length=a l := hvlen
  have hvalid : radialGridValid (radialFrostmanContactLevels (a l) (b l) N) (2,p) := ⟨by norm_num,hp'⟩
  have hcell : tree.cell (2,p) = (C.descend p).carrier := by
    change radialGridCell C (radialFrostmanContactLevels (a l) (b l) N) (2,p) = _
    simp [radialGridCell,hvalid]
  have hclass : C.radialFixedLabelClass (μ.map coord) lam N M (ref l)=Ql := by
    unfold radialFixedLabelClass Ql
    dsimp only
    rw [(hcert l hl).2.1]
  have hΓ₀ : MeasurableSet Γ₀ := hΓm.diff
    ((C.radialFixedMeshBad_measurable (μ.map coord) lam N M).preimage measurable_fst)
  have htrim₀ : Γ₀ ⊆ Prod.fst ⁻¹' (C.radialFixedLabelDensityBad (μ.map coord) lam N M)ᶜ :=
    fun p hp h => hp.2 (Or.inr h)
  have hcap₀ (z : Fin d→ℝ) (v : E) (r : ℝ) (hr : radialMiddleDelta (a l) (b l)≤r) (hr1 : r≤1) :
      (ν.restrict (Prod.mk z ⁻¹' Γ₀)) {p | radialLogDirection Log (coord.symm z) p ∈ closedBall v r} ≤
        ENNReal.ofReal (Rn^ε*r^q) := by
    apply (Measure.restrict_mono (preimage_mono (show Γ₀⊆Γ from diff_subset)) le_rfl _).trans
    have he : radialDepthRadius N=(radialMiddleR N)⁻¹ := by
      unfold radialDepthRadius radialMiddleR
      rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
    exact hcapΓ z v r (by rw [he]; exact ((radialMiddle_numeric_delta (j:=a l) (hab l).2).2.2.trans hr)) hr1
  have hcnum := (hnum N hNnum).2.1
  have htN := (hnum N hNnum).2.2
  have hpointbudget (r : ℝ) (hr : radialMiddleDelta (a l) (b l)≤r) (hr1 : r≤1) :
      A*radialMiddleDelta (a l) (b l) ≤ max 1 A*r ∧
      (7:ℝ)^d*(radialMiddleR N)^(t/N+11*lam)*2^t*((max 1 A*r)/A)^t ≤
        (radialMiddleDelta (a l) (b l))^(-η)*r^t' :=
    radialMiddle_numeric_point_radius hNpos (hab l).2 hA0 ht htt' hh.le hη.le hrel'
      ((le_max_left _ _).trans hcnum) htN hloss1 hr hr1
  have hCb : Fam.cap_const ≤ (radialMiddleR N)^(η*h/4) :=
    (le_max_right 1 Fam.cap_const).trans ((le_max_right _ _).trans hcnum)
  have hcapbudget : (radialMiddleR N)^(ε+β)≤(radialMiddleDelta (a l) (b l))^(-η) := by
    have hh := radialMiddle_numeric_angular_loss (j:=a l) (k:=b l) hNpos hh.le hη.le hrel'
      ((le_max_left 1 Fam.cap_const).trans ((le_max_right _ _).trans hcnum)) hloss2
    simpa only [one_mul] using hh
  have hβ' : β≤η*h/4 := by linarith
  have hbad := hren hlam N M hNpos hM hgap (ref l) (hcert l hl).1 s t err ht (a l) (b l) hv hNR
    (hdeep _ hND) p hp' Γ₀ hΓ₀
    (fun z p hz => hG hz.1)
    htrim₀ Orev hOrev hLogrev hnrev
    (fun z p hz => hZP ⟨hC _ (hΓbox hz.1).1,(hΓbox hz.1).2⟩)
    hβ' hh.le hη.le hrel' hCb hcapbudget hcap₀ hpointbudget (grid l)
  dsimp only at hbad
  have hδeq := radialMiddleDelta_contact_identity N (a l) (b l) hNpos (hab l).1
  have hδeq' : Rn^((a l:ℝ)/N-(b l:ℝ)/N)=radialMiddleDelta (a l) (b l) := by
    rw [hδeq]
    unfold Rn radialMiddleR
    congr 1
    ring
  have hmEq : (⌊(Rn^(-((b l:ℝ)/N-(a l:ℝ)/N)))^(-q-c/2)⌋₊:ℕ) =
      ⌊(radialMiddleDelta (a l) (b l))^(-q-c/2)⌋₊ := by rw [hδeq]; rfl
  -- The same selected bad set and the same original fibre law.
  rw [hclass] at hbad
  simpa [tree,hcell,Ql,Γ₀,Rn,rev,W,hδeq',← hδeq,radialMiddleR,add_mul,mul_assoc] using hbad

end
end FrostmanCube
end Falconer
