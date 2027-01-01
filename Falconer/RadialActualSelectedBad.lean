import Falconer.RadialActualSelectedMiddle
import Falconer.RadialActualSelectedPrune
import Falconer.RadialMiddleParentPayment

/-! The two actual outer contact factors are paid on the selected fixed
mesh tree. Their profile bounds follow from the actual retained class
representative, rather than extra assumed inequalities. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radialActualMesh_selected_bad_eventual
    (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (μ : Measure (Fin d → ℝ)) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hroot : μ C.carrier = 1)
    (Log : E × E → E) (O : Set (E × E)) (P Z : Set E)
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
    (vol : Measure E) [vol.IsAddHaarMeasure] :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (M : ℕ), 0 < M →
      (d:ℝ)*(1/(M:ℝ)+1/(N:ℝ)) ≤ lam →
      ∀ (β : ℝ) (hqt : q<t) (hts : t<s) (hsd : s≤d)
      (herr' : err ≤ (s-t)/4),
      h ≤ radialContactH s t q d-1/(N:ℝ) →
      2/(N:ℝ) ≤ radialContactA s t d/2 →
      ∀ Γ : Set ((Fin d → ℝ) × E), MeasurableSet Γ → Γ ⊆ C.carrier ×ˢ P →
      μ (C.radialFixedMeshBad μ lam N M) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-β)) →
      let π := fun p : E × (Fin d → ℝ) => radialLogBoxBorel Log O P (p.1,coord.symm p.2)
      Measurable π →
      (∀ z v r, radialDepthRadius N ≤ r → r ≤ 1 →
        (ν.restrict (Prod.mk z ⁻¹' Γ))
          ((fun p => radialLogDirection Log (coord.symm z) p) ⁻¹' closedBall v r) ≤
          ENNReal.ofReal (((2:ℝ)^N)^ε*r^q)) →
      ∀ (rev : ((Fin d → ℝ)×E) → E), Measurable rev →
      (∀ p ∈ Γ, rev p = radialLogDirection Log (coord.symm p.1) p.2) →
      ∀ (ref : List ℕ → List (Fin d → Bool)) (a b : List ℕ → ℕ)
      (hcert : let R := (2:ℝ)^N
        let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
        let label := C.radialOriginalLabel μ R lam (radialFixedDepthMesh N M)
        ∀ l ∈ P.image label, ref l ∈ P ∧ label (ref l)=l ∧
          C.radialFixedContactValid μ lam N (ref l) s t q err (a l) (b l))
      (hab : ∀ l, a l ≤ b l ∧ b l ≤ N),
      let R := (2:ℝ)^N
      let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
      let depths := radialFixedDepthMesh N M
      let label := C.radialOriginalLabel μ R lam depths
      let S := P.image label
      let Q := C.radialOriginalClass μ R lam depths P
      let tree := fun l => radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
      let G₀ := Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N M)
      let e := fun l => R^((a l:ℝ)/N-(b l:ℝ)/N)
      ∃ grid : List ℕ → Finset E,
      (∀ l, (grid l).card ≤ (2*(‖coord.symm.toContinuousLinearMap‖*C.side)/(e l)+1)^Module.finrank ℝ E) ∧
      (∀ l, ∀ v ∈ grid l, ‖v‖ ≤ ‖coord.symm.toContinuousLinearMap‖*C.side) ∧
      (∀ l, ∀ p : List (Fin d → Bool), p.length=a l → ∀ z ∈ (C.descend p).carrier,
        ∃ v ∈ grid l, ‖C.radialMiddleScale coord p (a l) z-v‖ ≤ e l) ∧
      let Bad := fun l (n : RadialGridNode d) => renBadDirections
        (Measure.map (C.radialMiddleScale coord n.2 (a l)) (radialActualParentLaw μ (Q l) (C.descend n.2).carrier))
        (grid l) ⌊(R^(-((b l:ℝ)/N-(a l:ℝ)/N)))^(-q-c/2)⌋₊
        (4*(((L+2*(H*(‖coord.symm.toContinuousLinearMap‖*C.side)^2))/u)*(e l))+2*(e l))
        (ENNReal.ofReal ((R^(-((b l:ℝ)/N-(a l:ℝ)/N)))^c))
      (∀ l ∈ S, ∀ n ∈ (tree l).parents 1,
        ∀ᵐ z ∂μ.restrict (Q l∩(tree l).cell n),
          (ν.restrict (Prod.mk z ⁻¹' G₀)) {p | rev (z,p) ∈ Bad l n} ≤
            ENNReal.ofReal (R^(-β))) →
        Nonempty (RadialActualIndependentPrepared μ ν Γ π R q c h
          (radialDepthRadius N) β 2 (List ℕ) (RadialGridNode d)) := by
  classical
  obtain ⟨N₀,hprep⟩ := radialActualMesh_selected_middle_eventual C coord μ ν hroot
    Log O P Z hC hPZ hsep x₀ hK hL hP hZ hgeo hc hh hlam hlamθ herr hε hεθ hq
    hLdir hradius hLip (s:=s) (t:=t)
  refine ⟨max N₀ 1,?_⟩
  intro N hN M hM hgap β hqt hts hsd herr' hcontact hAmesh Γ hΓm hΓbox htrim
  dsimp only
  intro hπ hcap rev hrev hrevActual ref a b hcert hab
  have hNpos : 0<N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  let R := (2:ℝ)^N
  let Lvs := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
  let depths := radialFixedDepthMesh N M
  let label := C.radialOriginalLabel μ R lam depths
  let S := Lvs.image label
  let Q := C.radialOriginalClass μ R lam depths Lvs
  let tree := fun l => radialFrostmanContactTree_of_depths C (a l) (b l) N (hab l).1 (hab l).2
  let G₀ := Γ \ Prod.fst ⁻¹' (C.radialFixedMeshBad μ lam N M)
  let e := fun l => R^((a l:ℝ)/N-(b l:ℝ)/N)
  have hgridex (l : List ℕ) := C.radialMiddle_uniform_anchor_grid coord vol (e:=e l)
    (by dsimp [e,R]; positivity)
  choose grid hgridcount hgridbound hgrid using hgridex
  refine ⟨grid,hgridcount,hgridbound,?_,?_⟩
  · intro l p hp z hz
    obtain ⟨v,hv,hd⟩ := hgrid l N (a l) hNpos p hp z hz
    exact ⟨v,hv,by simpa [radialMiddleScale,radial_dyadic_contact_scale N (a l) hNpos] using hd⟩
  dsimp only
  let Bad := fun l (n : RadialGridNode d) => renBadDirections
    (Measure.map (C.radialMiddleScale coord n.2 (a l)) (radialActualParentLaw μ (Q l) (C.descend n.2).carrier))
    (grid l) ⌊(R^(-((b l:ℝ)/N-(a l:ℝ)/N)))^(-q-c/2)⌋₊
    (4*(((L+2*(H*(‖coord.symm.toContinuousLinearMap‖*C.side)^2))/u)*(e l))+2*(e l))
    (ENNReal.ofReal ((R^(-((b l:ℝ)/N-(a l:ℝ)/N)))^c))
  intro hbad
  have hBad : ∀ l n, MeasurableSet (Bad l n) := fun l n => renBadDirections_measurable _ _ _ _ _
  obtain ⟨G,hG,hGm,hdir,havoid⟩ := C.radialFixedMesh_direction_prune μ ν lam N M Γ hΓm
    rev hrev a b hab Bad hBad (ENNReal.ofReal (R^(-β))) hbad
  have hGbox : G ⊆ C.carrier ×ˢ P := hG.trans (diff_subset.trans hΓbox)
  have hcapG (z v : _) (r : ℝ) (hr : radialDepthRadius N ≤ r) (hr1 : r≤1) :
      (ν.restrict (Prod.mk z ⁻¹' G)) ((fun p => radialLogDirection Log (coord.symm z) p) ⁻¹' closedBall v r)
        ≤ ENNReal.ofReal (R^ε*r^q) := by
    apply (Measure.restrict_mono (preimage_mono (hG.trans diff_subset)) le_rfl _).trans
    exact hcap z v r hr hr1
  have hhprep := hprep N ((le_max_left N₀ 1).trans hN) M hM hgap β hqt hts hsd herr' hcontact
    Γ G (fun p hp => (hΓbox hp).1) hGm hGbox hG 1 htrim
    (by simpa only [one_mul] using hdir) hπ hcapG ref a b hcert hab
  rw [show (2:ℝ≥0∞) = 1+1 by norm_num]
  apply hhprep
  dsimp only
  intro l hl n hn
  have hv := (hcert l hl).2.2
  have hmargin : (b l:ℝ)/N ≤ 2*((a l:ℝ)/N) := by
    have hx := hv.2.2.2.2.1
    linarith
  have hgap' : h ≤ (b l:ℝ)/N-(a l:ℝ)/N := hcontact.trans hv.2.2.2.1.le
  have hn' : n ∈ radialGridParents (radialFrostmanContactLevels (a l) (b l) N) 1 := hn
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn'
  obtain ⟨w,hw,rfl⟩ := (FrostmanCube.frontier_spec _).mp hp
  have hp' : p.length = a l := hw
  have hvalid : radialGridValid (radialFrostmanContactLevels (a l) (b l) N) (2,p) := ⟨by norm_num,hp'⟩
  have hcell : (tree l).cell (2,p) = (C.descend p).carrier := by
    change radialGridCell C (radialFrostmanContactLevels (a l) (b l) N) (2,p) = _
    simp [radialGridCell,hvalid]
  have hqmeas : MeasurableSet (Q l) := C.radialOriginalClass_measurable μ R lam depths Lvs l
  have hg (z : Fin d → ℝ) (hz : z ∈ (C.descend p).carrier) :
      ∃ a' ∈ grid l, ‖C.radialMiddleScale coord p (a l) z-a'‖ ≤ e l := by
    obtain ⟨a',ha',hd⟩ := hgrid l N (a l) hNpos p hp' z hz
    exact ⟨a',ha',by simpa [radialMiddleScale,radial_dyadic_contact_scale N (a l) hNpos] using hd⟩
  have hout (z : Fin d → ℝ) (hz : z ∈ Q l∩(C.descend p).carrier)
      (v : E) (hzv : (z,v) ∈ G) :
      radialLogDirection Log (coord.symm z) v ∉ Bad l (2,p) := by
    rw [← hrevActual (z,v) (hG.trans diff_subset hzv)]
    apply havoid l hl (2,p) hn (z,v) hzv
    change z ∈ Q l∩(tree l).cell (2,p)
    rw [hcell]
    exact hz
  have hhmid := C.radialMiddle_actual_parent_payment coord μ ν (Q l) hqmeas Log O P Z hC hPZ
    Kbox hPK hu hH hgeom hTaylor N (a l) (b l) hNpos hmargin p hp'
    hgap' hh.le hc.le hL.le G hGm hGbox (grid l) hg hπ hout
  simpa [tree,hcell,Q,R] using hhmid

end
end FrostmanCube
end Falconer
