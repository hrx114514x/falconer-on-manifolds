import Falconer.RadialCoordinateFrostmanSmall
import Falconer.PlateAmbientOneSidedDual
import Falconer.PlateAmbientOneSidedNoninteger
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
/-- From the same genuine metric spray collar, one-sided prepared
radial data at the noninteger exponent require only the
original Frostman upper law, explicit numerical loss choices, and
the actual Ren lower estimate. The entire coordinate geometry is
instantiated before selecting any finite scale or retained relation. -/
theorem plateGenuine_coordinate_prepared_noninteger_dual
    (coord : E≃L[ℝ] (Fin d→ℝ)) (hd : 0<d)
    {G : E→E→L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪G x v,v⟫_ℝ)
    (hsym : ∀ x∈U, ∀ v w, ⟪G x v,w⟫_ℝ=⟪G x w,v⟫_ℝ)
    (x₀ : E) (hx₀ : x₀∈U) (S T : Set (E×E)) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0)∈S) (hT0 : (x₀,x₀)∈T)
    (Exp Log : E×E→E) (Ray : ℝ×(E×E)→E×E)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hr : ∀ p∈T, (p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)
    (hl : ∀ z∈S, (z.1,Exp z)∈T ∧ Log (z.1,Exp z)=z.2)
    (hzero : ∀ x, (x,0)∈S → Exp (x,0)=x)
    (hscale : ∀ z∈S, ∀ t, |t|≤1 → (Ray (t,z)).1=Exp (scaleSprayVelocity t z))
    (hFlow : ∀ z∈S, Ray (0,z)=z ∧
      ∀ t∈Ioo (-2:ℝ) 2, (Ray (t,z)).1∈U ∧
        HasDerivAt (fun s=>(Ray (s,z)).1) (Ray (t,z)).2 t ∧
        HasDerivAt (fun s=>(Ray (s,z)).2)
          (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ>0, ∃ O : Set (E×E), IsOpen O ∧ ContDiffOn ℝ ∞ Log O ∧ (∀ p∈O,Log p≠0) ∧
    ∀ (C D : FrostmanCube d) (P Z : Set E),
      IsCompact P → IsCompact Z → Convex ℝ P → Convex ℝ Z →
      Disjoint P Z → P⊆closedBall x₀ δ → Z⊆closedBall x₀ δ →
      (∀ y∈D.carrier,coord.symm y∈P) → (∀ x∈C.carrier,coord.symm x∈Z) →
      P×ˢZ⊆O ∧ Z×ˢP⊆O ∧
      ∃ Ldir≥(0:ℝ), ∃ u>0, ∃ H≥(0:ℝ),
      ∀ (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hroot : (μ.map coord) C.carrier=1)
      (rel : Set (E×E)) (m : ℕ) (omegaVal bandExp : ℝ)
      (Fam : PlateAmbientFamily C D coord μ ν Log rel m omegaVal bandExp)
      {c h lam err ε q s t : ℝ} (hc : 0<c) (hh : 0<h)
      (hlam : 0<lam) (hlamθ : lam≤(c*h/20)/400) (herr : err≤(c*h/20)/32)
      (hε : 0≤ε) (hεθ : ε≤(c*h/20)/16) (hq : 0≤q)
      (vol : Measure E) [vol.IsAddHaarMeasure]
      (iso : E≃ₗᵢ[ℝ] RenGraphSampleSpace d)
      (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d))
      (volE : Measure (RenGraphSampleSpace d)) [volE.IsAddHaarMeasure]
      (volP : Measure (RenGraphSampleSpace d→L[ℝ] RenGraphSampleSpace d)) [volP.IsAddHaarMeasure]
      {Kambient t' η η' uLoss εRen β : ℝ}
      (hKambient : 0≤Kambient)
      (hFμ : ∀ y r,0<r → μ (closedBall y r)≤ENNReal.ofReal (Kambient*r^s))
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
          (2*(4*((2+Ldir*C.side+2*(H*(‖coord.symm.toContinuousLinearMap‖*C.side)^2))/u)+2)+5)),
      ∃ N₀ : ℕ, ∀ N≥N₀, ∀ B ⊆ Fam.ΓN N, MeasurableSet B →
      radialCapEstimate (radialOriginalPinTest μ ν (radialLogDirection Log)
        (radialLogDirection Log)) B q ε N →
      Nonempty (RadialActualIndependentPrepared (μ.map coord) ν
        ((Prod.map coord.symm id) ⁻¹' B)
        (fun p=>radialLogBoxBorel Log O P (p.1,coord.symm p.2))
        ((2:ℝ)^N) q c h (radialDepthRadius N) β 2 (List ℕ) (RadialGridNode d)) := by
  obtain ⟨δ₁,hδ₁,K,hK,O,hO,hLO,hn,hgeo,hprep⟩ :=
    radialGenuinePrepared_collars hU hG hp hsym Exp Log Ray x₀ hx₀ hS hT hS0 hT0
      hExp hLog hRay hzero hr hl hscale hFlow
  obtain ⟨δ₂,hδ₂,hsmall⟩ := radial_coordinate_small_root coord hd x₀
  let δ := min δ₁ δ₂
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  refine ⟨δ,hδ,O,hO,hLO,hn,?_⟩
  intro C D P Z hP hZ hcP hcZ hsep hPs hZs hD hC
  have hPs' : P⊆closedBall x₀ δ₁ := hPs.trans (closedBall_subset_closedBall (min_le_left _ _))
  have hZs' : Z⊆closedBall x₀ δ₁ := hZs.trans (closedBall_subset_closedBall (min_le_left _ _))
  obtain ⟨hPZ,hZP,⟨L₀,hL₀,hLip₀⟩,u,hu,H,hH,hgeom,hTaylor⟩ :=
    hprep P Z hP hZ hcP hcZ hsep hPs' hZs'
  let Ldir := L₀*‖coord.symm.toContinuousLinearMap‖
  have hLdir : 0≤Ldir := by dsimp [Ldir]; positivity
  let L := 2+Ldir*C.side
  have hL : 0<L := by dsimp [L]; nlinarith [mul_nonneg hLdir C.pos.le]
  have hLip := radialCoordinate_lipschitz_from_box C coord Log O P Z hC hL₀.le hLip₀
  have hsmall' : ‖coord.symm.toContinuousLinearMap‖*C.side<1 :=
    hsmall C (fun x hx=>closedBall_subset_closedBall (min_le_right _ _) (hZs (hC x hx)))
  refine ⟨hPZ,hZP,Ldir,hLdir,u,hu,H,hH,?_⟩
  intro μ ν iμ iν hroot rel m omegaVal bandExp Fam c h lam err ε q s t hc hh hlam hlamθ herr hε hεθ hq
    vol ivol iso basis volE ivolE volP ivolP Kambient t' η η' uLoss εRen β hKambient hFμ hqt hts hsd
    herr0 herr' hhH ht' htt' ℓ hqlo hqhi hη hηgap hηu hcu huLoss hεRen hβ hβtrim hloss1 hloss2 ND hdeep
  let Kfrost := Kambient*(max 1 ‖coord.symm.toContinuousLinearMap‖)^s
  have hKfrost : 0≤Kfrost := by dsimp [Kfrost]; positivity
  exact Fam.coordinate_prepared_of_noninteger_dual C D coord μ ν hroot Log rel m omegaVal bandExp
    O O P Z hO hO hLO hLO hn hn hP.measurableSet hD hZP hC hPZ hsep x₀ hK hL hPs' hZs' hgeo
    hc hh hlam hlamθ herr hε hεθ hq hLdir (show L=2+Ldir*C.side from rfl) hLip
    (P×ˢZ) Subset.rfl hu hH hgeom hTaylor
    vol iso hd basis volE volP hsmall'
    hKfrost (radial_coordinate_frostman coord μ hKambient hFμ) hqt hts hsd herr0 herr' hhH
    ht' htt' ℓ hqlo hqhi hη hηgap hηu hcu huLoss hεRen hβ hβtrim hloss1 hloss2 ND hdeep
end
end FrostmanCube
end Falconer
