import Falconer.ActualLiteralMixedAngularBadUniform
import Falconer.ActualLiteralPreparedSphereCaps
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact same-phase mixed actual original angular payment for every
literal outer descriptor, including the additional parallel test.
All thresholds are uniform before class, depth, anchor and cap law. -/
theorem actualLiteral_outer_mixed_bad_uniform
    (n:ℕ) [Fact (Module.finrank ℝ E=n+1)]
    {Ψ:ℝ×(E×E)→ℝ} {O B:Set E} {δ:ℝ} (hδ:0<δ)
    (hO:IsOpen O) (hB:IsOpen B) (hcB:Convex ℝ B)
    (hΨ:ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢB)))
    (hflat:∀ q∈O,∀ x∈B,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (hSphere:∀ w:E,‖w‖=1→w∈O)
    (hinv:∀ a∈Ioo (-δ) δ,∀ q₁∈O,∀ q₂∈O,∀ x∈B,
      radialNormalize q₁=radialNormalize q₂→Ψ (a,(q₁,x))=Ψ (a,(q₂,x)))
    (hoddΨ:∀ a∈Ioo (-δ) δ,∀ q∈O,-q∈O→∀ x∈B,Ψ (a,(-q,x))= -Ψ (a,(q,x)))
    (r:ℝ) (hr:closedBall (0:E) r⊆B) :
    ∃ ε>0, ε≤δ ∧ ∀ e,0<e→e<ε→
      ∀ {d:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
      (Bfull Rball:ℝ) (hRball:2≤Rball) (hBfull:0≤Bfull) (hBfullR:Bfull≤Rball*C.side)
      (σ₀:ℝ) (hσ₀:0<σ₀),∃ N₀:ℕ,∀ N≥N₀,0<N→∀ σ:ℝ,σ₀≤σ→
      ∀ (leaves:Finset (FrostmanCube.GridLeaf d N))
      (ρ:Measure E) [IsFiniteMeasure ρ] (m:ℕ→ℝ) (err:ℝ) (herr:0≤err)
      (hup:∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→
        ρ (suffixPhysicalCube b o (C.descend p))≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err)))
      (hlow:∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→(∃ l∈leaves,l.val.take a=p)→
        ENNReal.ofReal (((2:ℝ)^N)^(-m a-err))≤ρ (suffixPhysicalCube b o (C.descend p)))
      (Φ:E×E→ℝ) (V:Set E) (hV:IsOpen V)
      (hΦ:∀ w∈O,∀ x∈V,Φ (w,x)=e*Ψ (e,(w,e⁻¹ • x)))
      (hΦsmooth:ContDiffOn ℝ ∞ Φ (O×ˢV))
      (hroot:suffixPhysicalCube b o C⊆V)
      (hscaled:∀ x∈suffixPhysicalCube b o C,e⁻¹ • x∈closedBall (0:E) r)
      (J c:ℝ) (hJ:0<J) (hc:0<c) (loss:ℕ) (Q:ℕ→ℕ→ℝ),
      let R := (2:ℝ)^N
      let S := (d:ℝ)/2
      let A := actualDyadicCenteredProfile N d m
      ∀ (hloss:2*err+(500*S+4)*σ≤σ*loss)
      (hQ:∀ p t,p≤t→t≤N→R^(profileIntervalCost A p p t+2*err+504*σ)≤Q p t)
      (hodd : ∀ i (w : DirectionSphere E), suffixProjectionCovector Φ b o C i (-w)=
        -suffixProjectionCovector Φ b o C i w)
      (hgap : ∀ l i (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c i →
        ∀ xy∈suffixProjectionDomain b o C i,
        ‖suffixProjectionCovector Φ b o C i v (xy.1-xy.2)-
          suffixProjectionCovector Φ b o C i w (xy.1-xy.2)‖≤
          suffixProjectionWidth R σ J l i-suffixProjectionWidth R σ J (l+1) i)
      (PT:FullAnchorTests (SuffixAnchorIndex d) E)
      (hPT:∀ p g (hp:p≤N) (hg:g≤p) (j:bCanonicalOccupiedPrefixes leaves p),
        PT.good 0 ((p,p-g,false),j.val)=retainedPhysicalParallelGood Finset.univ Ψ e
          (fun k:bCanonicalOccupiedPrefixes leaves p=>e⁻¹ • suffixPhysicalCentre b o (C.descend k.val))
          j (Bfull/(2:ℝ)^g) (directionTestWidth R σ J 0 p)
          (actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A p g p) g p:ℝ≥0∞))
      (q cutoff:ℕ) (hq:0<q) (hcut:4*cutoff≤N)
      (D:MaskDescriptor) (hD:D∈outerMaskDescriptors A q N cutoff)
      (x:E) (hx:x∈literalCanonicalClassSupport b o C leaves)
      (hPTmeas:∀ i,MeasurableSet (PT.good 0 i))
      (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (G:Set (E×E)) (hG:MeasurableSet G) (w:E×E→DirectionSphere E) (hw:Measurable w)
      (hcap:radialCapEstimate
        (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) G S σ N),
      let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)
      ν {y | (x,y)∈G ∧ (x,y)∉outerActualAnchorGood N b o C F 0 D w}≤ENNReal.ofReal (R^(-σ)) ∧
        μ {y | (y,x)∈G ∧ (x,y)∉outerActualAnchorGood N b o C F 0 D (fun p=>w p.swap)}≤ENNReal.ofReal (R^(-σ)) := by
  obtain ⟨ε,hε,hεδ,H⟩ :=
    actualLiteral_mixed_angular_bad_uniform n hδ hO hB hcB hΨ hflat hSphere hinv hoddΨ r hr
  refine ⟨ε,hε,hεδ,?_⟩
  intro e he heε d b o C Bfull Rball hRball hBfull hBfullR σ₀ hσ₀
  obtain ⟨N₀,HN⟩ := H e he heε b o C Bfull Rball hRball hBfull hBfullR σ₀ hσ₀
  refine ⟨N₀,?_⟩
  intro N hN hNp σ hσlo leaves ρ instρ m err herr hup hlow Φ V hV hΦ hΦsmooth hroot hscaled J c hJ hc loss Q
  dsimp only
  intro hloss hQ hodd hgap PT hPT q cutoff hq hcut D hD x hx hPTmeas μ ν instμ instν G hG w hw hcap
  let R := (2:ℝ)^N
  let S := (d:ℝ)/2
  let T := suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap
  let F := suffixMixedTests PT T
  have hgood (z:List (Fin d→Bool)) : MeasurableSet (F.good 0 (D,z)) :=
    suffixMixedTests_good_measurable PT T 0 (D,z) (hPTmeas _) (suffixOriginalProjectionTests_good_measurable
      Φ b o C ρ R σ J c hc Q hodd hgap 0 _
        (suffixProjectionCovector_continuous_actual Φ b o C O V hO hV hroot hSphere hΦsmooth _))
  have Hbad := HN N hN hNp σ hσlo leaves ρ m err herr hup hlow Φ V hV hΦ hΦsmooth hroot hscaled
    J c hJ hc loss Q hloss hQ hodd hgap PT hPT q cutoff hq hcut D hD x hx
  obtain ⟨hs₁,hs₂⟩ := actualLiteral_prepared_sphere_caps μ ν G hG w hw N S σ hcap
  obtain ⟨ha₁,ha₂⟩ := actualLiteral_prepared_ambient_caps μ ν G hG w hw N S σ hcap
  constructor
  · rw [outerActualAnchor_bad_eq N ν G hG b o C F 0 D w hw x hgood]
    let η := originalSphereFibre ν G w x
    haveI : IsFiniteMeasure η := originalSphereFibre_finite ν G w x
    exact Hbad η (hs₁ x).1 (hs₁ x).2 (ha₁ x)
  · rw [outerActualAnchor_reverse_bad_eq N μ G hG b o C F 0 D w hw x hgood]
    let η := originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) x
    haveI : IsFiniteMeasure η := originalSphereFibre_finite μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) x
    exact Hbad η (hs₂ x).1 (hs₂ x).2 (ha₂ x)
end
end Falconer
