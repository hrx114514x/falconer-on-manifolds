import Falconer.ActualLiteralBorelRoot
import Falconer.ActualLiteralFarCriticalSwap
import Falconer.ActualLiteralDirectConversion

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- The actual signed phase gap and its attained directional maximum
already force symmetry of the original distance on the off-diagonal
collar. No separate metric symmetry is assumed for the Borel
extension outside this collar. -/
theorem actualLiteralFar_distance_symm_of_touch
    (ctx : ActualLiteralNamedContext E d N) (Class : Set E)
    (hGap : ∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y))
    (hTouch : ∀ x∈Class,∀ y∈Class,x≠y→∃ w:DirectionSphere E,
      ctx.phase (w,y)-ctx.phase (w,x)=ctx.distance (x,y)) :
    ∀ x∈Class,∀ y∈Class,x≠y→ctx.distance (x,y)=ctx.distance (y,x) := by
  intro x hx y hy hne
  obtain ⟨w,hw⟩ := hTouch x hx y hy hne
  obtain ⟨q,hq⟩ := hTouch y hy x hx hne.symm
  have H₁ := hGap y hy x hx w
  have H₂ := hGap x hx y hy q
  rw [hw] at H₁
  rw [hq] at H₂
  exact le_antisymm ((le_abs_self _).trans H₁) ((le_abs_self _).trans H₂)

/-- A coefficient from the reversed Fourier phase has a critical
direction in the very same signed set as the actual forward Borel
root. The comparison is through the exact physical phase derivative,
not an independent choice of directions. The actual Borel frame
distance likewise equals the forward original distance. -/
theorem actualLiteralFar_reversed_root_compatibility
    (ctx : ActualLiteralNamedContext E d N) (Class : Set E)
    {Ψ : ℝ×(E×E)→ℝ} {O : Set E} {δ e r : ℝ}
    (hδ : 0 < δ) (he : 0 < e) (heδ : e≤δ/2)
    (hr : r≤1/80) (hO : IsOpen O) (hSphere : ∀ w:E,‖w‖=1→w∈O)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢball (0:E) (1/4))))
    (hflat : ∀ q∈O,∀ x∈ball (0:E) (1/4),Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (hClass : ∀ x∈Class,literalPhysicalNormalize e he.ne' x∈closedBall (0:E) r)
    (w₀ : FixedFrameMorseParameter E→E) (pole : DirectionSphere E)
    (hDir : ctx.direction=actualLiteralBorelRoot e w₀ pole)
    (hRoot : ∀ p∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),‖w₀ p‖=1)
    (hCritical : ∀ p∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      ∀ w:E,‖w‖=1→(zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0↔w=w₀ p∨w= -w₀ p))
    (hGap : ∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y))
    (hTouch : ∀ x∈Class,∀ y∈Class,x≠y→∃ w:DirectionSphere E,
      ctx.phase (w,y)-ctx.phase (w,x)=ctx.distance (x,y)) :
    (∀ x∈Class,∀ y∈Class,x≠y→ctx.distance (x,y)=actualLiteralBorelFrameDistance ctx.distance (smoothPatchPhysicalMorseParameter e (y,x))) ∧
    (∀ x∈Class,∀ y∈Class,x≠y→∀ w:E,‖w‖=1→
      let p := smoothPatchPhysicalMorseParameter e (y,x)
      zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0→ w=(ctx.direction (x,y):E)∨w= -(ctx.direction (x,y):E)) := by
  refine ⟨?_,?_⟩
  · intro x hx y hy hne
    rw [actualLiteralBorelFrameDistance_canonical ctx.distance e he y x hne.symm]
    exact actualLiteralFar_distance_symm_of_touch ctx Class hGap hTouch x hx y hy hne
  · intro x hx y hy hne w hw
    dsimp only
    intro hc
    let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
    have hF (x:E) : e • F x=x := literalPhysicalNormalize_exact e he.ne' x
    have hx' : F x∈closedBall (0:E) (1/80) := closedBall_subset_closedBall hr (hClass x hx)
    have hy' : F y∈closedBall (0:E) (1/80) := closedBall_subset_closedBall hr (hClass y hy)
    have hne' : F x≠F y := fun h=>hne (F.injective h)
    have hparam := farGraphPhysicalParameter_mem e he (1/80:ℝ) (F y) (F x) hy' hx' hne'.symm
    simp only [hF] at hparam
    let p := smoothPatchPhysicalMorseParameter e (x,y)
    have hp : p∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)) :=
      ⟨⟨by change -(δ/2)≤e; linarith,heδ⟩,hparam⟩
    have hswap := actualFar_physical_critical_swap hδ hO isOpen_ball (convex_ball _ _) hΨ hflat he
      (show e∈Ioo (-δ) δ from ⟨by linarith,by linarith⟩)
      (F x) (F y) (closedBall_subset_ball (by norm_num) hx') (closedBall_subset_ball (by norm_num) hy') hne' (hSphere _ hw)
    simp only [hF] at hswap
    have hcrit := (hCritical p hp w hw).mp (hswap.mp hc)
    rw [hDir,actualLiteralBorelRoot_coe e w₀ pole (x,y) (hRoot p hp)]
    exact hcrit

end
end Falconer
