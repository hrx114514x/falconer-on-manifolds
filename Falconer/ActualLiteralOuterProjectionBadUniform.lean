import Falconer.ActualLiteralProjectionBadPaymentUniform
import Falconer.ActualLiteralPreparedSphereCaps
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d:ℕ}

/-- Projection rejection on the literal original first-endpoint pin,
with the prepared actual two-sided cap and actual ambient leaf lookup. -/
theorem actualLiteral_outer_projection_bad_uniform
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    {σ₀:ℝ} (hσ₀:0<σ₀) :
    ∃ N₀:ℕ, ∀ N≥N₀, 0<N → ∀ σ:ℝ, σ₀≤σ →
    ∀ (ρ:Measure E) [IsFiniteMeasure ρ] (m:ℕ→ℝ) (err:ℝ) (herr:0≤err)
    (p t:ℕ) (hpt:p≤t) (ht:t≤N)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G:Set (E×E)) (hG:MeasurableSet G) (w:E×E→DirectionSphere E) (hw:Measurable w)
    (hcap:radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) G ((d:ℝ)/2) σ N)
    (x:E)
    (hlow:ENNReal.ofReal (((2:ℝ)^N)^(-m p-err))≤ρ
      (suffixPhysicalCube b o (C.descend ((bCanonicalAmbientLeaf b o C N x).val.take p))))
    (hup:∀ a≤N,∀ q:List (Fin d→Bool),q.length=a→
      ρ (suffixPhysicalCube b o (C.descend q))≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err)))
    (Φ:E×E→ℝ) (J c:ℝ) (hJ:0<J) (hc:0<c) (Q:ℕ→ℕ→ℝ),
    let R := (2:ℝ)^N
    let k := profileIntervalCost (actualDyadicCenteredProfile N d m) p p t
    let desc : MaskDescriptor := (p,t-p,true)
    let j : SuffixAnchorIndex d := (desc,(bCanonicalAmbientLeaf b o C N x).val.take p)
    ∀ (hodd : ∀ i (u : DirectionSphere E), suffixProjectionCovector Φ b o C i (-u)=
      -suffixProjectionCovector Φ b o C i u)
    (hgap : ∀ n i (u v : DirectionSphere E), dist u v<4*suffixProjectionRadius R σ c i →
      ∀ xy∈suffixProjectionDomain b o C i,
      ‖suffixProjectionCovector Φ b o C i v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C i u (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n i-suffixProjectionWidth R σ J (n+1) i)
    (PT:FullAnchorTests (SuffixAnchorIndex d) E)
    (hQ:R^(k+2*err+504*σ)≤Q p t)
    (hcont:∀ i,Continuous (suffixProjectionCovector Φ b o C i))
    (hmag:∀ u, (1:ℝ)/2≤‖(InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u)‖)
    (hInv:∀ u v:DirectionSphere E, dist u v≤2*dist
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u)))
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j v)))),
    let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)
    ν {y | (x,y)∈G ∧ (x,y)∉outerActualAnchorGood N b o C F 0 desc w}≤ENNReal.ofReal (R^(-σ)) := by
  obtain ⟨N₀,HN⟩ := actualLiteral_projection_mixed_bad_uniform b o C hσ₀
  refine ⟨N₀,?_⟩
  intro N hN hNp σ hσlo ρ instρ m err herr p t hpt ht μ ν instμ instν G hG w hw hcap x hlow hup Φ J c hJ hc Q
  dsimp only
  intro hodd hgap PT hQ hcont hmag hInv
  let R := (2:ℝ)^N
  let P := (bCanonicalAmbientLeaf b o C N x).val.take p
  let desc : MaskDescriptor := (p,t-p,true)
  let j : SuffixAnchorIndex d := (desc,P)
  let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)
  have hP : P.length=p := by
    dsimp [P]
    rw [List.length_take,(bCanonicalAmbientLeaf b o C N x).property]
    exact min_eq_left (hpt.trans ht)
  have hgood (z:List (Fin d→Bool)) : MeasurableSet (F.good 0 (desc,z)) := by
    dsimp [F,suffixMixedTests,desc]
    exact suffixOriginalProjectionTests_good_measurable Φ b o C ρ R σ J c hc Q hodd hgap 0 _ (hcont _)
  rw [outerActualAnchor_bad_eq N ν G hG b o C F 0 desc w hw x hgood]
  let η := originalSphereFibre ν G w x
  haveI : IsFiniteMeasure η := originalSphereFibre_finite ν G w x
  obtain ⟨hη,hcaps⟩ := (actualLiteral_prepared_sphere_caps μ ν G hG w hw N ((d:ℝ)/2) σ hcap).1 x
  exact HN N hN hNp σ hσlo ρ m err herr p t hpt ht P hP hlow hup Φ J c hJ hc Q hodd hgap PT hQ
    (hcont j) hmag hInv η hη hcaps

/-- Projection rejection on the literal original second-endpoint pin,
with the prepared actual two-sided cap and actual ambient leaf lookup. -/
theorem actualLiteral_outer_projection_reverse_bad_uniform
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    {σ₀:ℝ} (hσ₀:0<σ₀) :
    ∃ N₀:ℕ, ∀ N≥N₀, 0<N → ∀ σ:ℝ, σ₀≤σ →
    ∀ (ρ:Measure E) [IsFiniteMeasure ρ] (m:ℕ→ℝ) (err:ℝ) (herr:0≤err)
    (p t:ℕ) (hpt:p≤t) (ht:t≤N)
    (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G:Set (E×E)) (hG:MeasurableSet G) (w:E×E→DirectionSphere E) (hw:Measurable w)
    (hcap:radialCapEstimate
      (radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E))) G ((d:ℝ)/2) σ N)
    (x:E)
    (hlow:ENNReal.ofReal (((2:ℝ)^N)^(-m p-err))≤ρ
      (suffixPhysicalCube b o (C.descend ((bCanonicalAmbientLeaf b o C N x).val.take p))))
    (hup:∀ a≤N,∀ q:List (Fin d→Bool),q.length=a→
      ρ (suffixPhysicalCube b o (C.descend q))≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err)))
    (Φ:E×E→ℝ) (J c:ℝ) (hJ:0<J) (hc:0<c) (Q:ℕ→ℕ→ℝ),
    let R := (2:ℝ)^N
    let k := profileIntervalCost (actualDyadicCenteredProfile N d m) p p t
    let desc : MaskDescriptor := (p,t-p,true)
    let j : SuffixAnchorIndex d := (desc,(bCanonicalAmbientLeaf b o C N x).val.take p)
    ∀ (hodd : ∀ i (u : DirectionSphere E), suffixProjectionCovector Φ b o C i (-u)=
      -suffixProjectionCovector Φ b o C i u)
    (hgap : ∀ n i (u v : DirectionSphere E), dist u v<4*suffixProjectionRadius R σ c i →
      ∀ xy∈suffixProjectionDomain b o C i,
      ‖suffixProjectionCovector Φ b o C i v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C i u (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n i-suffixProjectionWidth R σ J (n+1) i)
    (PT:FullAnchorTests (SuffixAnchorIndex d) E)
    (hQ:R^(k+2*err+504*σ)≤Q p t)
    (hcont:∀ i,Continuous (suffixProjectionCovector Φ b o C i))
    (hmag:∀ u, (1:ℝ)/2≤‖(InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u)‖)
    (hInv:∀ u v:DirectionSphere E, dist u v≤2*dist
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j u)))
      (radialNormalize ((InnerProductSpace.toDual ℝ E).symm (suffixProjectionCovector Φ b o C j v)))),
    let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)
    μ {y | (y,x)∈G ∧ (x,y)∉outerActualAnchorGood N b o C F 0 desc (fun p=>w p.swap)}≤ENNReal.ofReal (R^(-σ)) := by
  obtain ⟨N₀,HN⟩ := actualLiteral_projection_mixed_bad_uniform b o C hσ₀
  refine ⟨N₀,?_⟩
  intro N hN hNp σ hσlo ρ instρ m err herr p t hpt ht μ ν instμ instν G hG w hw hcap x hlow hup Φ J c hJ hc Q
  dsimp only
  intro hodd hgap PT hQ hcont hmag hInv
  let R := (2:ℝ)^N
  let P := (bCanonicalAmbientLeaf b o C N x).val.take p
  let desc : MaskDescriptor := (p,t-p,true)
  let j : SuffixAnchorIndex d := (desc,P)
  let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)
  have hP : P.length=p := by
    dsimp [P]
    rw [List.length_take,(bCanonicalAmbientLeaf b o C N x).property]
    exact min_eq_left (hpt.trans ht)
  have hgood (z:List (Fin d→Bool)) : MeasurableSet (F.good 0 (desc,z)) := by
    dsimp [F,suffixMixedTests,desc]
    exact suffixOriginalProjectionTests_good_measurable Φ b o C ρ R σ J c hc Q hodd hgap 0 _ (hcont _)
  rw [outerActualAnchor_reverse_bad_eq N μ G hG b o C F 0 desc w hw x hgood]
  let η := originalSphereFibre μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) x
  haveI : IsFiniteMeasure η := originalSphereFibre_finite μ (Prod.swap ⁻¹' G) (fun p=>w p.swap) x
  obtain ⟨hη,hcaps⟩ := (actualLiteral_prepared_sphere_caps μ ν G hG w hw N ((d:ℝ)/2) σ hcap).2 x
  exact HN N hN hNp σ hσlo ρ m err herr p t hpt ht P hP hlow hup Φ J c hJ hc Q hodd hgap PT hQ
    (hcont j) hmag hInv η hη hcaps
end
end Falconer
