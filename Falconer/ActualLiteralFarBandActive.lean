import Falconer.ActualLiteralFarQuadsNonempty
import Falconer.ActualLiteralFarRetainedActive
import Falconer.ActualLiteralFarActiveGeometry
import Falconer.ActualLiteralNamedFarCoarseCanonical
import Falconer.ActualLiteralNamedFarBandBuild

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {d N : ℕ}
  {I J : Type} [Fintype I] [Fintype J]

/-- The actual original far band uses only the true occupied original
class codes. Its comparable part is paid by a same-context positive
child, with actual signed coefficient support and both stationary
errors. The unbalanced complementary bound is a pointwise bound on
the genuine original kernel; no replacement energy is introduced. -/
theorem actualLiteralFar_band_class_active
    (n : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K≥(0:ℝ),∀ (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      [IsFiniteMeasure ((volume:Measure E).toSphere)]
      (mProf : ℕ→ℝ) (a₀ t₀ a v i j : ℕ)
      (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (haj : a≤j) (hbv : actualFarBandChildDepth a j<v)
      (hN : 0<N) (hd : (n:ℝ)=(d:ℝ)-1)
      (hM : 0<ctx.mass (actualFarBandChildDepth a j)) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (leaves : Finset (FrostmanCube.GridLeaf d N))
      (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
      (c S B₁ B₂ : ℝ) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ l,s₁ l=1∨s₁ l= -1) (hs₂ : ∀ l,s₂ l=1∨s₂ l= -1)
      (Kdeg : ℕ) (hKdeg : 2/ctx.cube.side+2*(d:ℝ)≤Kdeg)
      (loss₁ loss₂ lossPoly : ℝ) (hpoly : K*(B₁*B₂)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly)
      (E₁ E₂ Ebad : ℝ) (hE₁ : 0≤E₁) (hEbad : 0≤Ebad),
      let b := actualFarBandChildDepth a j
      let R := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let c₁ := actualLiteralOccupiedFloorCodes leaves a b P
      let c₂ := actualLiteralOccupiedFloorCodes leaves a b Q
      let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
      let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
      let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
      let α := (volume:Measure E).toSphere
      let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
      ∀ (hne₁ : c₁.Nonempty) (hne₂ : c₂.Nonempty)
      (hcount₁ : (c₁.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₁))
      (hcount₂ : (c₂.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₂))
      (hTest : ∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
      (hSupport₁ : ∀ x:E×E,(∃ l,a₁ x l≠0)→
        let amp := fun w:E=>u₁.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₁.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hSupport₂ : ∀ x:E×E,(∃ l,a₂ x l≠0)→
        let amp := fun w:E=>u₂.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₂.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hcap₁ : HasCompactSupport u₁.cap) (he₁ : ‖u₁.pole‖=1)
      (ho₁ : ∀ z,⟪u₁.pole,u₁.tangent z⟫_ℝ=0)
      (hax₁ : ∀ t z,u₁.axial (t,z)=t • u₁.pole+u₁.tangent z)
      (hss₁ : tsupport u₁.cap⊆{q | 0<(u₁.axial.symm q).1})
      (hcap₂ : HasCompactSupport u₂.cap) (he₂ : ‖u₂.pole‖=1)
      (ho₂ : ∀ z,⟪u₂.pole,u₂.tangent z⟫_ℝ=0)
      (hax₂ : ∀ t z,u₂.axial (t,z)=t • u₂.pole+u₂.tangent z)
      (hss₂ : tsupport u₂.cap⊆{q | 0<(u₂.axial.symm q).1})
      (hq : 0<ctx.q)
      (hcoef₁ : ∀ x,c/P₀≤ctx.distance x→S^2≤R*ctx.distance x→∀ l,‖a₁ x l‖≤B₁*S^(ord₁ l+ord₁ l))
      (hcoef₂ : ∀ x,c/P₀≤ctx.distance x→S^2≤R*ctx.distance x→∀ l,‖a₂ x l‖≤B₂*S^(ord₂ l+ord₂ l))
      (hfreq : ∀ z∈Bclass∩actualFarComparable ctx.distance,
        c/P₀≤ctx.distance z.1 ∧ c/P₀≤ctx.distance z.2 ∧ S^2≤R*ctx.distance z.1 ∧ S^2≤R*ctx.distance z.2)
      (hpoly₁ : ∀ z∈Bclass∩actualFarComparable ctx.distance,∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₁.symbol ctx a₀ t₀ a i) R t α z.1-
          ∑ l,farStationaryTerm n (ord₁ l) R (ctx.distance z.1) (s₁ l) t (a₁ z.1 l)‖≤E₁)
      (hpoly₂ : ∀ z∈Bclass∩actualFarComparable ctx.distance,∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₂.symbol ctx a₀ t₀ a i) R t α z.2-
          ∑ l,farStationaryTerm n (ord₂ l) R (ctx.distance z.2) (s₂ l) t (a₂ z.2 l)‖≤E₂)
      (hbad : ∀ z∈Bclass\actualFarComparable ctx.distance,
        ‖shellOriginalInternalKernel ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i) R α α z‖≤Ebad),
      ∀ (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ (P' Q' : List (Fin d→Bool)), P'.length=b→Q'.length=b→
        ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q))→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
          p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/P₀≤ctx.distance p)→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b))→ good P' Q'),
      ∃ Z≥(0:ℝ),
        (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool), P'.length=b ∧ Q'.length=b ∧
          ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q)) ∧ good P' Q' ∧ Z=ctx.positiveEnergy b v (i+1) P' Q') ∧
        actualLiteralFarBandKernel ctx a₀ t₀ a v i u₁ u₂ P Q j≤
          actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*ENNReal.ofReal Z+
          (ENNReal.ofReal ((15/4)*(E₁*α.real univ+(α.real univ+E₁)*E₂))+ENNReal.ofReal Ebad)*ρ B := by
  obtain ⟨K,hK,HK⟩ := actualLiteralLiftedFar_retained_transfer_active (E:=E) (V':=V) (d:=d) (N:=N) n ord₁ ord₂
  refine ⟨K,hK,?_⟩
  intro ctx _ _ mProf a₀ t₀ a v i j P Q hP hQ u₁ u₂ hwidth hv ha₀ hvt hslack hsplit haj hbv
    hN hd hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁ a₂ hs₁ hs₂ Kdeg hKdeg
    loss₁ loss₂ lossPoly hpoly E₁ E₂ Ebad hE₁ hEbad
  dsimp only
  intro hne₁ hne₂ hcount₁ hcount₂ hTest hSupport₁ hSupport₂ hcap₁ he₁ ho₁ hax₁ hss₁
    hcap₂ he₂ ho₂ hax₂ hss₂ hq hcoef₁ hcoef₂ hfreq hpoly₁ hpoly₂ hbad good hgood
  let b := actualFarBandChildDepth a j
  let R := (2:ℝ)^v
  let P₀ := (2:ℝ)^b
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^b
  let L := 2/ctx.cube.side
  let c₁ := actualLiteralOccupiedFloorCodes leaves a b P
  let c₂ := actualLiteralOccupiedFloorCodes leaves a b Q
  let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
  let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
  let α := (volume:Measure E).toSphere
  let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
  let Qs := actualNamedFarCoarseQuads ctx.basis o o h L X Y c₁ c₂
  let A := ⋃ z∈Qs,actualNamedFarFineRect ctx.basis o o h X Y z
  let W := (Bclass∩actualFarComparable ctx.distance)∩A
  let f := fun z=>‖shellOriginalInternalKernel ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i)
    (u₂.symbol ctx a₀ t₀ a i) R α α z‖ₑ
  let Err := ENNReal.ofReal ((15/4)*(E₁*α.real univ+(α.real univ+E₁)*E₂))
  have hab : a<b := by dsimp [b,actualFarBandChildDepth]; omega
  have hbN : b≤N := hbv.le.trans hv
  have hh : 0<h := div_pos ctx.cube.pos (by positivity)
  have hL : 0≤L := div_nonneg (by norm_num) ctx.cube.pos.le
  have hXm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend P)
  have hYm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend Q)
  have hBm : MeasurableSet B := ((hXm.prod hXm).prod (hYm.prod hYm)).inter (actualFarDyadicBand_measurable j)
  have hAm : MeasurableSet A := Qs.measurableSet_biUnion fun z _=>actualNamedFarFineRect_measurable ctx.basis o o hh X Y hXm hYm z
  have hClassm := literalCanonicalClassSupport_measurable ctx.basis ctx.origin ctx.cube leaves
  have hBclassm : MeasurableSet Bclass := hBm.inter ((hClassm.prod hClassm).prod (hClassm.prod hClassm))
  have hWm : MeasurableSet W := (hBclassm.inter (actualFarComparable_measurable ctx.distance hD)).inter hAm
  have hclose : B⊆((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h :=
    fun z hz=>⟨hz.1,actualFarBandCanonicalClose ctx.cube a j haj hz.2⟩
  have hBclassRestrict : ρ.restrict B=ρ.restrict Bclass := by
    apply Measure.restrict_congr_set
    have hAE₁ := (Measure.quasiMeasurePreserving_fst (μ:=ctx.measure) (ν:=ctx.measure)).ae hclass
    have hAE₂ := (Measure.quasiMeasurePreserving_snd (μ:=ctx.measure) (ν:=ctx.measure)).ae hclass
    have hAE₁₁ := (Measure.quasiMeasurePreserving_fst (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₁
    have hAE₁₂ := (Measure.quasiMeasurePreserving_fst (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₂
    have hAE₂₁ := (Measure.quasiMeasurePreserving_snd (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₁
    have hAE₂₂ := (Measure.quasiMeasurePreserving_snd (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₂
    filter_upwards [hAE₁₁,hAE₁₂,hAE₂₁,hAE₂₂] with z h₁ h₂ h₃ h₄
    change (z∈B)=(z∈Bclass)
    apply propext
    exact ⟨fun hz=>⟨hz,⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩⟩,And.left⟩
  have hcover : ρ.restrict B=ρ.restrict (Bclass∩A) :=
    hBclassRestrict.trans (actualLiteralFarOccupiedUnion_restrict ctx.basis ctx.origin ctx.cube leaves a b hab.le hbN P Q hP hQ ctx.measure hclass L Bclass
      (fun z hz=>hclose hz.1))
  have hn : Qs.Nonempty := actualLiteralOccupiedFarQuads_nonempty ctx.basis ctx.origin ctx.cube leaves a b hbN P Q hne₁ hne₂ L hL
  let a₁' := actualLiteralFarClip ctx.distance c P₀ S R a₁
  let a₂' := actualLiteralFarClip ctx.distance c P₀ S R a₂
  have hdata := actualLiteralFarCoarse_evidence_canonical ctx a b v i hab.le P Q hP hQ R P₀ c S B₁ B₂ L ord₁ ord₂ a₁ a₂ hD hTest
    (fun P' Q' xy hxy=>actualLiteralLiftedFar_coeff_support ctx a₀ t₀ a b v i hq ha₀ hab hvt u₁ a₁ hcap₁ he₁ ho₁ hax₁ hss₁ hSupport₁ P' Q' xy hxy)
    (fun P' Q' xy hxy=>actualLiteralLiftedFar_coeff_support ctx a₀ t₀ a b v i hq ha₀ hab hvt u₂ a₂ hcap₂ he₂ ho₂ hax₂ hss₂ hSupport₂ P' Q' xy hxy)
    hcoef₁ hcoef₂ c₁ c₂
  have hW₀ : W⊆Bclass∩actualFarComparable ctx.distance := inter_subset_left
  have hDpos (z) (hz:z∈W) : 0<ctx.distance z.1 ∧ 0<ctx.distance z.2 :=
    ⟨(div_pos hc (by positivity)).trans_le (hfreq z (hW₀ hz)).1,
     (div_pos hc (by positivity)).trans_le (hfreq z (hW₀ hz)).2.1⟩
  have hclip₁ (z) (hz:z∈W) : a₁' z.1=a₁ z.1 := by
    have H := hfreq z (hW₀ hz)
    exact actualLiteralFarClip_eq _ _ _ _ _ _ _ ⟨H.1,H.2.2.1⟩
  have hclip₂ (z) (hz:z∈W) : a₂' z.2=a₂ z.2 := by
    have H := hfreq z (hW₀ hz)
    exact actualLiteralFarClip_eq _ _ _ _ _ _ _ ⟨H.2.1,H.2.2.2⟩
  let data := fun z hz => Classical.choice (hdata z hz)
  have hGood (z) (hz:z∈Qs) :
      let D' := data z hz
      ((actualNamedFarCoarseSource ctx.measure ctx.basis o h X z).restrict D'.Z₁).prod
      ((actualNamedFarCoarseTarget ctx.measure ctx.basis o h Y z).restrict D'.Z₂)≠0→ good D'.P₁ D'.Q₁∧good D'.P₂ D'.Q₂ := by
    dsimp only
    intro hact
    let D' := data z hz
    obtain ⟨H₁,H₂,H₃,H₄⟩ := actualLiteralFar_active_geometry ctx a b v i P Q R c S B₁ B₂ L ord₁ ord₂ a₁' a₂'
      c₁ c₂ z Class hclass hz D' hact
    exact ⟨hgood _ _ D'.lengths.1 D'.lengths.2.1 (Or.inl ⟨D'.prefixes.1,D'.prefixes.2.1⟩) H₁ H₃,
      hgood _ _ D'.lengths.2.2.1 D'.lengths.2.2.2 (Or.inr ⟨D'.prefixes.2.2.1,D'.prefixes.2.2.2⟩) H₂ H₄⟩
  obtain ⟨Z,hZ0,hZ,hpay⟩ := HK ctx a₀ t₀ a v i b P Q u₁ u₂ hwidth hv ha₀ hvt hslack hsplit hab hbv hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂
    c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁' a₂' hs₁ hs₂ o o h L hh Kdeg hL hKdeg c₁ c₂ α α
    data good hGood W hWm (fun z hz=>hz.2) E₁ E₂ hE₁ hDpos
    (fun z hz t ht=>by rw [hclip₁ z hz]; exact hpoly₁ z (hW₀ hz) t ht)
    (fun z hz t ht=>by rw [hclip₂ z hz]; exact hpoly₂ z (hW₀ hz) t ht)
  have hlead := actualLiteralFarBand_coarse_lead ctx mProf a b v n c₁.card c₂.card Kdeg hN hbv.le hd loss₁ loss₂ lossPoly K B₁ B₂ c hK hB₁ hB₂ hc hcount₁ hcount₂ hpoly
  have hdiscard : (∫⁻ z in B\W,f z ∂ρ)≤ENNReal.ofReal Ebad*ρ B := by
    have hRstr : ρ.restrict (B\W) = ρ.restrict ((Bclass∩A)\W) := by
      rw [show B\W=Wᶜ∩B by ext z; simp [and_comm],show (Bclass∩A)\W=Wᶜ∩(Bclass∩A) by ext z; simp [and_comm],
        ←Measure.restrict_restrict hWm.compl,←Measure.restrict_restrict hWm.compl,hcover]
    rw [hRstr]
    calc
      _ ≤ ∫⁻ z in (Bclass∩A)\W,ENNReal.ofReal Ebad ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem ((hBclassm.inter hAm).diff hWm) (μ:=ρ)] with z hz
        have hz' : z∈Bclass\actualFarComparable ctx.distance :=
          ⟨hz.1.1,fun hcmp=>hz.2 ⟨⟨hz.1.1,hcmp⟩,hz.1.2⟩⟩
        dsimp [f]
        rw [←ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal (hbad z hz')
      _ = ENNReal.ofReal Ebad*ρ ((Bclass∩A)\W) := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := mul_le_mul_left' (measure_mono (fun z hz=>hz.1.1.1)) _
  have hret : (∫⁻ z in W,f z ∂ρ)≤actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*
      ENNReal.ofReal Z+Err*ρ B := by
    rw [←mul_assoc] at hpay
    exact hpay.trans (add_le_add (mul_le_mul_right' hlead _) (mul_le_mul_left' (measure_mono (fun z hz=>hz.1.1.1)) _))
  refine ⟨Z,hZ0,?_,?_⟩
  · rcases hZ with hzero|⟨P',Q',hP',hQ',hpre,hgood',hZ'⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨P',Q',hP',hQ',hpre,hgood',hZ'⟩
  · unfold actualLiteralFarBandKernel
    change (∫⁻ z in B,f z ∂ρ)≤_
    have hWsub : W⊆B := fun z hz=>hz.1.1.1
    have he : W∪(B\W)=B := by
      ext z; by_cases hz:z∈W
      · simpa [hz] using (show z∈B from hWsub hz)
      · simp [hz]
    calc
      _ = ∫⁻ z in W∪(B\W),f z ∂ρ := by rw [he]
      _ ≤ (∫⁻ z in W,f z ∂ρ)+(∫⁻ z in B\W,f z ∂ρ) := lintegral_union_le f W (B\W)
      _ ≤ (actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*ENNReal.ofReal Z+Err*ρ B)+
          ENNReal.ofReal Ebad*ρ B := add_le_add hret hdiscard
      _ = _ := by rw [add_mul,add_assoc]

end
end Falconer
