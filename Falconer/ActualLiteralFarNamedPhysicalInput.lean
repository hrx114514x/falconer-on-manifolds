import Falconer.ActualAffineIntrinsicInversePartition
import Falconer.ActualLiteralDirectConversion

open Set Metric MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace Manifold
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M] {d N : ℕ}

/-- The exact named AB physical signed extrema imply the literal
same-phase absolute gap and attained original directional maximum
on any class contained in the physical collar. This is the input
needed by the reversed far-root adapter. -/
theorem actualLiteralFar_named_phase_gap_touch
    (ctx : ActualLiteralNamedContext E d N) (Class : Set E)
    (z : M) (Q : M→E→ℝ) (scale : ℝ) (o:E) (Lnorm:E≃L[ℝ] E)
    (Φraw : E×E→ℝ) (e : ℝ) (he:0<e)
    (hClass : Class⊆closedBall (0:E) (e/80))
    (hPhase : ∀ w:DirectionSphere E,∀ x∈Class,ctx.phase (w,x)=Φraw (w,x))
    (hD : ∀ x∈Class,∀ y∈Class,ctx.distance (x,y)=sInf ((fun path:IntrinsicPiecewisePath Q
      ((chartAt E z).symm (o+Lnorm x)) ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ))
    (hExt : ∀ x∈closedBall (0:E) (e/80),∀ y∈closedBall (0:E) (e/80),
      let d := sInf ((fun path:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
        ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ)
      let f := fun w=>Φraw (w,y)-Φraw (w,x)
      ∃ w:E,‖w‖=1∧f w=d∧f (-w)= -d∧∀ w:E,‖w‖=1→ -d≤f w ∧ f w≤d) :
    (∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y)) ∧
    (∀ x∈Class,∀ y∈Class,x≠y→∃ w:DirectionSphere E,ctx.phase (w,y)-ctx.phase (w,x)=ctx.distance (x,y)) := by
  constructor
  · intro x hx y hy w
    obtain ⟨q,hq,_,_,hbound⟩ := hExt x (hClass hx) y (hClass hy)
    have hw : ‖(w:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using w.property
    have H := hbound w hw
    dsimp only at H
    rw [←hD x hx y hy] at H
    rw [hPhase w x hx,hPhase w y hy]
    exact abs_le.mpr ⟨by linarith only [H.2],by linarith only [H.1]⟩
  · intro x hx y hy hne
    obtain ⟨w,hw,heq,_,_⟩ := hExt x (hClass hx) y (hClass hy)
    let q : DirectionSphere E := ⟨w,by simpa [mem_sphere,dist_zero_right] using hw⟩
    refine ⟨q,?_⟩
    rw [hPhase q y hy,hPhase q x hx,hD x hx y hy]
    simpa only using heq

/-- Extraction of the exact physical same-phase input required by
the stationary coefficient theorem from the existing stronger
named AB physical family. The original measurable phase can be
ignored here: its raw smooth representative and critical intrinsic
length identity are already supplied, with precisely the same Ψ. -/
theorem actualLiteralFar_named_physical_input
    (z : M) (Q : M→E→ℝ) (scale : ℝ) (o:E) (Lnorm:E≃L[ℝ] E)
    (Ψ : ℝ×(E×E)→ℝ) (Φ : ℝ→E×E→ℝ) (O : Set E) (δ : ℝ)
    (w₀ : FixedFrameMorseParameter E→E) (K : Set (FixedFrameSegment E))
    (Hphys : ∀ a∈Ioo 0 δ,Measurable (Φ a) ∧
      ∃ Φraw : E×E→ℝ,EqOn (Φ a) Φraw (O×ˢball (0:E) (9*(a/80))) ∧
        ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*(a/80))) ∧
        (∀ w x,w∈O→x∈ball (0:E) (9*(a/80))→Φraw (w,x)=a*Ψ (a,(w,a⁻¹ • x))) ∧
        (∀ w w' x,w∈O→w'∈O→x∈ball (0:E) (9*(a/80))→ radialNormalize w'=radialNormalize w→Φraw (w',x)=Φraw (w,x)) ∧
        (∀ w x,w∈O→-w∈O→x∈ball (0:E) (9*(a/80))→Φraw (-w,x)= -Φraw (w,x)) ∧
        (∀ w∈O,‖w‖=1→∀ x∈closedBall (0:E) (a/80),∀ y∈closedBall (0:E) (a/80),
          fderiv ℝ (fun u=>Φraw (u,y)-Φraw (u,x)) w=0→
          sInf ((fun path:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
            ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ)=|Φraw (w,y)-Φraw (w,x)|) ∧
        (∀ x∈closedBall (0:E) (a/80),∀ y∈closedBall (0:E) (a/80),
          let d := sInf ((fun path:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
            ((chartAt E z).symm (o+Lnorm y))=>scale*path.length) '' univ)
          let f := fun w=>Φraw (w,y)-Φraw (w,x)
          ∃ w:E,‖w‖=1∧f w=d∧f (-w)= -d∧∀ w:E,‖w‖=1→ -d≤f w∧f w≤d) ∧
        (∀ f∈Icc (-(δ/2)) (δ/2)×ˢK,f.1=a→0<f.2.2.1→
          ‖w₀ f‖=1∧Φraw (w₀ f,a • (f.2.1+f.2.2.1 • f.2.2.2))-Φraw (w₀ f,a • f.2.1)=
            actualAffineIntrinsicZoomDistance Q scale z o Lnorm f)) :
    ∀ e∈Ioo 0 δ,∃ r>(0:ℝ),r=e/80∧
      ∃ Φraw : E×E→ℝ,ContDiffOn ℝ ∞ Φraw (O×ˢball (0:E) (9*r)) ∧
      (∀ q x,q∈O→x∈ball (0:E) (9*r)→Φraw (q,x)=e*Ψ (e,(q,e⁻¹ • x))) ∧
      (∀ q q' x,q∈O→q'∈O→x∈ball (0:E) (9*r)→ radialNormalize q'=radialNormalize q→Φraw (q',x)=Φraw (q,x)) ∧
      (∀ q x,q∈O→-q∈O→x∈ball (0:E) (9*r)→Φraw (-q,x)= -Φraw (q,x)) ∧
      ∀ q∈O,‖q‖=1→∀ x∈closedBall (0:E) r,∀ y∈closedBall (0:E) r,
        fderiv ℝ (fun u=>Φraw (u,y)-Φraw (u,x)) q=0→
        sInf ((fun p:IntrinsicPiecewisePath Q ((chartAt E z).symm (o+Lnorm x))
          ((chartAt E z).symm (o+Lnorm y))=>scale*p.length) '' univ)=|Φraw (q,y)-Φraw (q,x)| := by
  intro e he
  obtain ⟨_,Ψraw,_,hSmooth,hEq,hInv,hOdd,hCrit,_,_⟩ := Hphys e he
  exact ⟨e/80,div_pos he.1 (by norm_num),rfl,Ψraw,hSmooth,hEq,hInv,hOdd,hCrit⟩
end
end Falconer
