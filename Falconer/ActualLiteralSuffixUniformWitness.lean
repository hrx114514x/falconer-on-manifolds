import Falconer.ActualLiteralNamedSuffixTransfer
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
theorem actualLiteral_suffix_uniform_witness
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
      (good:ActualLiteralFullState E V d→Prop)
      (gx:good (.raw (.positive a t i P Q))) (gy:good (.raw (.positive a p (i+1) P Q)))
      (err common expensive loss:ℝ) (herr:0≤err) (hloss:0≤loss) (hLoss:loss≤common+expensive)
      (hPay:(((2*⌈Ctest⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*Kloc*prof p t≤
        R^(profileIntervalCost A p p t+loss)),
      let x:ActualLiteralAdmissible E V d good :=
        ⟨.raw (.positive a t i P Q),⟨hP,hQ,by simp only [ActualLiteralFullState.frame,ActualLiteralNamedState.frame,ActualDescentFrame.start,ActualDescentFrame.finish]; omega⟩,gx⟩
      Nonempty (ActualLiteralLocalWitness ctx good R err common expensive x) := by
  obtain ⟨Kd,hKd,Kdt,hKdt,Kl,hKl,H⟩ := actual_suffix_named_state b o C₀ Φ O U Z hO hU hZ hZU hcZ hunit hΦ
    zoom sep L hz hsep hL C w₀ D hD hparams hLip hmax htouch
  refine ⟨Kd,hKd,Kdt,hKdt,Kl,hKl,?_⟩
  intro N ρ iρ A q s hq R σ c J hR hσ hc hJ PT hPT prof hodd hgap pole Ctest M
  dsimp only
  intro a p t i ht hwidth hp hbranch hi P Q hP hQ hsepPQ hprof hsmall r hr hr' hCt hM good gx gy err common expensive loss herr hloss hLoss hPay
  let F := suffixMixedTests PT (suffixOriginalProjectionTests Φ b o C₀ ρ R σ J c hc prof hodd hgap)
  let ctx : ActualLiteralNamedContext E d N := ⟨b,o,C₀,ρ,A,q,s,F,pole,D,Φ,direction,Ctest,M⟩
  have hPZ : SuffixParent b o C₀ P⊆Z := fun x hx=>hroot (C₀.descend_subset P hx)
  have hQZ : SuffixParent b o C₀ Q⊆Z := fun x hx=>hroot (C₀.descend_subset Q hx)
  have hdirPQ : ∀ xy:SuffixParent b o C₀ P×SuffixParent b o C₀ Q,
      (ctx.directionOn P Q xy:E)=w₀ (smoothPatchPhysicalMorseParameter zoom (xy.1,xy.2)) := by
    intro xy
    apply hdir _ (hPZ xy.1.property) _ (hQZ xy.2.property)
    intro he
    have hh := hsepPQ xy.1 xy.1.property xy.2 xy.2.property
    rw [he,dist_self] at hh
    exact (not_le_of_gt (by positivity : 0<sep*(2:ℝ)^(-(a:ℝ)))) hh
  have h := H ρ A hq ht hwidth hp hbranch hR hσ hc hJ hi P Q hP hQ hPZ hQZ
    hsepPQ (ctx.directionOn P Q) hdirPQ PT hPT prof hprof hodd hgap hsmall r hr Ctest (M a) hr' hCt hM
  have hmargin := selecting_inner_margins hq hp.1
  let x:ActualLiteralAdmissible E V d good :=
    ⟨.raw (.positive a t i P Q),⟨hP,hQ,by simp only [ActualLiteralFullState.frame,ActualLiteralNamedState.frame,ActualDescentFrame.start,ActualDescentFrame.finish]; omega⟩,gx⟩
  let y:ActualLiteralAdmissible E V d good :=
    ⟨.raw (.positive a p (i+1) P Q),⟨hP,hQ,by simp only [ActualLiteralFullState.frame,ActualLiteralNamedState.frame,ActualDescentFrame.start,ActualDescentFrame.finish]; omega⟩,gy⟩
  have hf : ActualNamedStep ctx.profile ctx.q ctx.s N x.val.frame y.val.frame .suffix :=
    ActualNamedStep.suffix hwidth ht hp hbranch
  have hY : 0≤ctx.fullEnergy y.val := ctx.fullEnergy_nonneg y.val
  have hcoeff := mul_le_mul_of_nonneg_right hPay hY
  have hE : ctx.fullEnergy x.val≤R^(actualLiteralRawExponent ctx x.val y.val .suffix loss)*ctx.fullEnergy y.val+err := by
    change ctx.positiveEnergy a t i P Q≤_
    have h' : ctx.positiveEnergy a t i P Q≤
      (((2*⌈Ctest⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*Kl*prof p t*ctx.fullEnergy y.val := h
    refine h'.trans ?_
    have heq : actualLiteralRawExponent ctx x.val y.val .suffix loss=profileIntervalCost A p p t+loss := by
      simp [actualLiteralRawExponent,x,y,ActualLiteralFullState.frame,ActualLiteralNamedState.frame,
        actualNamedStepCost,ActualDescentFrame.start,ActualDescentFrame.finish,ctx]
    rw [heq]
    exact hcoeff.trans (le_add_of_nonneg_right herr)
  exact ⟨actualLiteralLocalWitness.single ctx good R err common expensive x y .suffix loss hloss hf hE
    (by simp) (fun _=>hLoss)⟩
end
end Falconer
