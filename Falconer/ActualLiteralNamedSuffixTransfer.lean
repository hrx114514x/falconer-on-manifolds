import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualSuffixNamedState

open Set MeasureTheory Metric
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- The actual suffix inequality on the fixed literal context. The
same projection/parallel full test family, phase, model mass and original
direction are used at both depths. -/
theorem actualLiteralNamedSuffix_transfer
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (O U Z : Set E) (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U) (hcZ : Convex ℝ Z)
    (hunit : ∀ w : E, ‖w‖=1 → w∈O) (hΦ : ContDiffOn ℝ ∞ ctx.phase (O×ˢU))
    (zoom sep L : ℝ) (hz : 0<zoom) (hsep : 0<sep) (hL : 0≤L)
    (C : Set (FixedFrameMorseParameter E)) (w₀ : FixedFrameMorseParameter E→E)
    (hD : Measurable ctx.distance)
    (hparams : ∀ x∈Z, ∀ y∈Z, x≠y → smoothPatchPhysicalMorseParameter zoom (x,y)∈C)
    (hLip : ∀ p∈C, ∀ p'∈C, dist (w₀ p) (w₀ p') ≤ L*dist p p')
    (hmax : ∀ x∈Z, ∀ y∈Z, ∀ w:E, ‖w‖=1 → ctx.phase (w,y)-ctx.phase (w,x)≤ctx.distance (x,y))
    (htouch : ∀ x∈Z, ∀ y∈Z, x≠y →
      let w := w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))
      ‖w‖=1 ∧ ctx.phase (w,y)-ctx.phase (w,x)=ctx.distance (x,y)) :
    ∃ Kdir≥0, ∃ Kdist>0, ∃ Kloc>0,
    ∀ (a p t i : ℕ) (hq : 0<ctx.q) (ht : t≤N) (hwidth : a+100*ctx.q<t)
      (hp : IsSelectedRepresentative ctx.profile ctx.q N a t p) (hbranch : a+t<2*p)
      {R σ c J : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hJ : 0<J) (hi : (i:ℝ)≤J)
      (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (hPZ : SuffixParent ctx.basis ctx.origin ctx.cube P⊆Z) (hQZ : SuffixParent ctx.basis ctx.origin ctx.cube Q⊆Z)
      (hseparated : ∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P, ∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,
        sep*(2:ℝ)^(-(a:ℝ))≤dist y x)
      (hw : ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
        (ctx.directionOn P Q xy:E)=w₀ (smoothPatchPhysicalMorseParameter zoom (xy.1,xy.2)))
      (PT : FullAnchorTests (SuffixAnchorIndex d) E) (hPT : ∀ j, PT.radius j=suffixProjectionRadius R σ c j)
      (prof : ℕ→ℕ→ℝ) (hprof : 0≤prof p t)
      (hodd : ∀ j (v : DirectionSphere E), suffixProjectionCovector ctx.phase ctx.basis ctx.origin ctx.cube j (-v) =
        -suffixProjectionCovector ctx.phase ctx.basis ctx.origin ctx.cube j v)
      (hgap : ∀ n j (v u : DirectionSphere E), dist v u<4*suffixProjectionRadius R σ c j →
        ∀ xy∈suffixProjectionDomain ctx.basis ctx.origin ctx.cube j,
        ‖suffixProjectionCovector ctx.phase ctx.basis ctx.origin ctx.cube j u (xy.1-xy.2)-
          suffixProjectionCovector ctx.phase ctx.basis ctx.origin ctx.cube j v (xy.1-xy.2)‖≤
          suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j)
      (hf : ctx.tests=suffixMixedTests PT (suffixOriginalProjectionTests ctx.phase ctx.basis ctx.origin ctx.cube ctx.measure R σ J c hc prof hodd hgap))
      (hsmall : Kdir*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
      (r : ℕ) (hr : 1≤r) (hr' : Kdist+1≤(r:ℝ)-1)
      (hCtest : (2*(r:ℝ))≤ctx.cutoff) (hM : 0<ctx.mass a),
      let child := ActualLiteralNamedState.positive a p (i+1) P Q
      ActualLiteralNamedState.valid child ∧ ActualNamedStep ctx.profile ctx.q ctx.s N
          (ActualLiteralNamedState.frame (.positive a t i P Q : ActualLiteralNamedState E d)) child.frame .suffix ∧
      ctx.positiveEnergy a t i P Q ≤ (((2*⌈ctx.cutoff⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*Kloc*prof p t*
        ctx.energy child := by
  obtain ⟨Kdir,hKdir,Kdist,hKdist,Kloc,hKloc,H⟩ :=
    actual_suffix_named_state ctx.basis ctx.origin ctx.cube ctx.phase O U Z hO hU hZ hZU hcZ hunit hΦ
      zoom sep L hz hsep hL C w₀ ctx.distance hD hparams hLip hmax htouch
  refine ⟨Kdir,hKdir,Kdist,hKdist,Kloc,hKloc,?_⟩
  intro a p t i hq ht hw hp hbranch R σ c J hR hσ hc hJ hi P Q hP hQ hPZ hQZ hsepPQ hdir PT hPT prof hprof hodd hgap hf hsmall r hr hr' hCt hM
  have hmar := selecting_inner_margins hq hp.1
  refine ⟨⟨hP,hQ,show a≤p by omega⟩,ActualNamedStep.suffix hw ht hp hbranch,?_⟩
  unfold ActualLiteralNamedContext.positiveEnergy
  change _ ≤ _ * ctx.positiveEnergy a p (i+1) P Q
  unfold ActualLiteralNamedContext.positiveEnergy
  rw [hf]
  exact H ctx.measure ctx.profile hq ht hw hp hbranch hR hσ hc hJ hi P Q hP hQ hPZ hQZ hsepPQ
    (ctx.directionOn P Q) hdir PT hPT prof hprof hodd hgap hsmall r hr ctx.cutoff (ctx.mass a) hr' hCt hM

end
end Falconer
