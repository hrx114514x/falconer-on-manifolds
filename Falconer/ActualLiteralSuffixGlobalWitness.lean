import Falconer.ActualLiteralGlobalGoodTransitions
import Falconer.ActualLiteralSuffixUniformWitness
import Falconer.ActualLiteralNamedFullWitnessConstruct
open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d:ℕ}

/-- A true selected suffix transition of the literal fixed geometry,
with geometry constants chosen before N and the original class.
The child keeps both original parents and only narrows the frequency
interval, so its numerical payment is exactly the suffix profile cost. -/
theorem actualLiteral_suffix_global_witness
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C₀:FrostmanCube d)
    (Φ:E×E→ℝ) (D:E×E→ℝ) (direction:E×E→DirectionSphere E)
    (O U Z:Set E) (hO:IsOpen O) (hU:IsOpen U) (hZ:IsCompact Z) (hZU:Z⊆U) (hcZ:Convex ℝ Z)
    (hunit:∀ w:E,‖w‖=1→w∈O) (hΦ:ContDiffOn ℝ ∞ Φ (O×ˢU))
    (zoom sep L:ℝ) (hz:0<zoom) (hsep:0<sep) (hL:0≤L)
    (C:Set (FixedFrameMorseParameter E)) (w₀:FixedFrameMorseParameter E→E)
    (hD:Measurable D)
    (hparams:∀ x∈Z,∀ y∈Z,x≠y→smoothPatchPhysicalMorseParameter zoom (x,y)∈C)
    (hLip:∀ p∈C,∀ p'∈C,dist (w₀ p) (w₀ p')≤L*dist p p')
    (hmax:∀ x∈Z,∀ y∈Z,∀ w:E,‖w‖=1→Φ (w,y)-Φ (w,x)≤D (x,y))
    (htouch:∀ x∈Z,∀ y∈Z,x≠y→
      let w := w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))
      ‖w‖=1∧Φ (w,y)-Φ (w,x)=D (x,y))
    (hroot:suffixPhysicalCube b o C₀⊆Z)
    (hdir:∀ x∈Z,∀ y∈Z,x≠y→(direction (x,y):E)=w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))) :
    ∃ Kdir≥(0:ℝ),∃ Kdist>0,∃ Kloc>0,
      ∀ {N:ℕ} (ρ:Measure E) [IsFiniteMeasure ρ]
      (A:ℕ→ℝ) (q s:ℕ) (hq:0<q) (R σ c J:ℝ) (hR:1≤R) (hσ:0≤σ) (hc:0<c) (hJ:0<J)
      (PT:FullAnchorTests (SuffixAnchorIndex d) E) (hPT:∀ j,PT.radius j=suffixProjectionRadius R σ c j)
      (prof:ℕ→ℕ→ℝ) (hodd:∀ j (w:DirectionSphere E),suffixProjectionCovector Φ b o C₀ j (-w)= -suffixProjectionCovector Φ b o C₀ j w)
      (hgap:∀ n j (w v:DirectionSphere E),dist w v<4*suffixProjectionRadius R σ c j→
        ∀ xy∈suffixProjectionDomain b o C₀ j,
        ‖suffixProjectionCovector Φ b o C₀ j v (xy.1-xy.2)-
          suffixProjectionCovector Φ b o C₀ j w (xy.1-xy.2)‖≤
          suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j)
      (pole:DirectionSphere E) (Ctest:ℝ) (M:ℕ→ℝ),
      let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C₀ ρ R σ J c hc prof hodd hgap)
      let ctx : ActualLiteralNamedContext E d N := ⟨b,o,C₀,ρ,A,q,s,F,pole,D,Φ,direction,Ctest,M⟩
      ∀ (a p t i:ℕ) (ht:t≤N) (hwidth:a+100*q<t)
      (hp:IsSelectedRepresentative A q N a t p) (hbranch:a+t<2*p) (hi:(i:ℝ)≤J)
      (P Q:List (Fin d→Bool)) (hP:P.length=a) (hQ:Q.length=a)
      (hsepPQ:∀ x∈SuffixParent b o C₀ P,∀ y∈SuffixParent b o C₀ Q,
        sep*(2:ℝ)^(-(a:ℝ))≤dist y x)
      (hprof:0≤prof p t) (hsmall:Kdir*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
      (r:ℕ) (hr:1≤r) (hr':Kdist+1≤(r:ℝ)-1) (hCt:2*(r:ℝ)≤Ctest) (hM:0<M a)
      (base:ℕ) (dmin dmax GM GA cTest:ℝ) (mOrder Ncap:ℕ)
      (η:Fin Ncap→E→ℝ) (Lc:Fin Ncap→(ℝ×V)≃L[ℝ] E)
      (polec:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
      (gx:ActualLiteralGlobalGood ctx base sep dmin dmax GM GA cTest mOrder Ncap η Lc polec T
        (.raw (.positive a t i P Q)))
      (err common expensive loss:ℝ) (herr:0≤err) (hloss:0≤loss) (hLoss:loss≤common+expensive)
      (hPay:(((2*⌈Ctest⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*Kloc*prof p t≤
        R^(profileIntervalCost A p p t+loss)),
      let good := ActualLiteralGlobalGood ctx base sep dmin dmax GM GA cTest mOrder Ncap η Lc polec T
      let x:ActualLiteralAdmissible E V d good :=
        ⟨.raw (.positive a t i P Q),⟨hP,hQ,by simp only [ActualLiteralFullState.frame,ActualLiteralNamedState.frame,ActualDescentFrame.start,ActualDescentFrame.finish]; omega⟩,gx⟩
      Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x) := by
  obtain ⟨Kd,hKd,Kdt,hKdt,Kl,hKl,H⟩ := actualLiteral_suffix_uniform_witness (E:=E) (V:=V) b o C₀ Φ D direction
    O U Z hO hU hZ hZU hcZ hunit hΦ zoom sep L hz hsep hL C w₀ hD hparams hLip hmax htouch hroot hdir
  refine ⟨Kd,hKd,Kdt,hKdt,Kl,hKl,?_⟩
  intro N ρ iρ A q s hq R σ c J hR hσ hc hJ PT hPT prof hodd hgap pole Ctest M
  dsimp only
  intro a p t i ht hwidth hp hbranch hi P Q hP hQ hsepPQ hprof hsmall r hr hr' hCt hM
    base dmin dmax GM GA cTest mOrder Ncap η Lc polec T gx err common expensive loss herr hloss hLoss hPay
  let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C₀ ρ R σ J c hc prof hodd hgap)
  let ctx : ActualLiteralNamedContext E d N := ⟨b,o,C₀,ρ,A,q,s,F,pole,D,Φ,direction,Ctest,M⟩
  let good := ActualLiteralGlobalGood ctx base sep dmin dmax GM GA cTest mOrder Ncap η Lc polec T
  have hmargin := selecting_inner_margins hq hp.1
  have gy : good (.raw (.positive a p (i+1) P Q)) :=
    ActualLiteralGlobalGood.positive_frequency (by omega) (by omega) gx (by omega)
  exact H ρ A q s hq R σ c J hR hσ hc hJ PT hPT prof hodd hgap pole Ctest M a p t i ht hwidth hp hbranch hi
    P Q hP hQ hsepPQ hprof hsmall r hr hr' hCt hM good gx gy err common expensive loss herr hloss hLoss hPay
end
end Falconer
