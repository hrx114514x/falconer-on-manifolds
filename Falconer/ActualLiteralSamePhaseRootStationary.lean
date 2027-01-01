import Falconer.ActualLiteralBorelRoot
import Falconer.ActualLiteralFarCriticalSwap
open Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For the actual selected positive stationary root and literal
physical distance, the same Borel direction supplies the positive
suffix touch, high phase-frame equality, and both reversed far
stationary branches. -/
theorem actualLiteral_same_phase_stationary_root
    {Ψ:ℝ×(E×E)→ℝ} {O U:Set E} {δ e:ℝ}
    (hδ:0<δ) (he:0<e) (heδ:e≤δ/2)
    (hO:IsOpen O) (hU:IsOpen U) (hcU:Convex ℝ U)
    (hΨ:ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢU)))
    (hflat:∀ q∈O,∀ x∈U,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (hunit:∀ w:E,‖w‖=1→w∈O)
    (hUsub:closedBall (0:E) (1/80)⊆U)
    (w₀:FixedFrameMorseParameter E→E) (pole:DirectionSphere E)
    (Φ D:E×E→ℝ) (Dframe:FixedFrameMorseParameter E→ℝ)
    (Z:Set E) (hZ:Z⊆closedBall (0:E) (e/80))
    (hRoot:∀ p∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      ‖w₀ p‖=1)
    (hClass:∀ p∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),∀ w:E,‖w‖=1→
      (zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0↔w=w₀ p∨w= -w₀ p))
    (hTouch:∀ p∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)),
      p.1=e→0<p.2.2.1→Φ (w₀ p,e • (p.2.1+p.2.2.1 • p.2.2.2))-Φ (w₀ p,e • p.2.1)=Dframe p)
    (hD:∀ x∈Z,∀ y∈Z,x≠y→D (x,y)=Dframe (smoothPatchPhysicalMorseParameter e (x,y)))
    (hMax:∀ x∈Z,∀ y∈Z,∀ w:E,‖w‖=1→-D (x,y)≤Φ (w,y)-Φ (w,x)∧Φ (w,y)-Φ (w,x)≤D (x,y)) :
    let dir:=actualLiteralBorelRoot e w₀ pole
    (∀ x∈Z,∀ y∈Z,x≠y→
      let p:=smoothPatchPhysicalMorseParameter e (x,y)
      p∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))∧
      (dir (x,y):E)=w₀ p∧‖w₀ p‖=1∧Φ (w₀ p,y)-Φ (w₀ p,x)=D (x,y)) ∧
    (∀ x∈Z,∀ y∈Z,∀ w:DirectionSphere E,|Φ (w,x)-Φ (w,y)|≤D (x,y)) ∧
    (∀ x∈Z,∀ y∈Z,x≠y→∀ w:E,‖w‖=1→
      let p:=smoothPatchPhysicalMorseParameter e (y,x)
      zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0→w=(dir (x,y):E)∨w=-(dir (x,y):E)) := by
  dsimp only
  have hParam (x:E) (hx:x∈Z) (y:E) (hy:y∈Z) (hne:x≠y) :
      smoothPatchPhysicalMorseParameter e (x,y)∈Icc (-(δ/2)) (δ/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ)) := by
    refine ⟨⟨?_,heδ⟩,smoothPatchPhysicalMorseParameter_mem e he (1/80) x y ?_ ?_ hne⟩
    · change -(δ/2)≤e; linarith
    · convert hZ hx using 1 <;> ring
    · convert hZ hy using 1 <;> ring
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hne
    let p:=smoothPatchPhysicalMorseParameter e (x,y)
    have hp:=hParam x hx y hy hne
    have hw:=hRoot p hp
    obtain ⟨h₁,hℓ,_,h₂,h₃⟩:=smoothPatchPhysicalMorseParameter_endpoints e he x y hne
    have ht:=hTouch p hp h₁ hℓ
    rw [h₂,h₃,←hD x hx y hy hne] at ht
    exact ⟨hp,actualLiteralBorelRoot_coe e w₀ pole (x,y) hw,hw,ht⟩
  · intro x hx y hy w
    have hw:‖(w:E)‖=1:=by simpa [mem_sphere,dist_zero_right] using w.property
    have hh:=hMax x hx y hy w hw
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2]
  · intro x hx y hy hne w hw
    intro hcrit
    let x' := e⁻¹ • x
    let y' := e⁻¹ • y
    have hx':x'∈closedBall (0:E) (1/80):=by
      have H:‖x‖≤e/80:=by simpa [mem_closedBall,dist_zero_right] using hZ hx
      dsimp [x']; rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
      exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr he.le)).trans_eq (by field_simp)
    have hy':y'∈closedBall (0:E) (1/80):=by
      have H:‖y‖≤e/80:=by simpa [mem_closedBall,dist_zero_right] using hZ hy
      dsimp [y']; rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
      exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr he.le)).trans_eq (by field_simp)
    have hxEq:e • x'=x:=by dsimp [x'];rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
    have hyEq:e • y'=y:=by dsimp [y'];rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
    have hne':x'≠y':=fun hh=>hne (by rw [←hxEq,←hyEq,hh])
    have hI:e∈Ioo (-δ) δ:=⟨by linarith,by linarith⟩
    have hh:=actualFar_physical_critical_swap hδ hO hU hcU hΨ hflat he hI x' y' (hUsub hx') (hUsub hy') hne' (hunit w hw)
    rw [hxEq,hyEq] at hh
    have hp:=hParam x hx y hy hne
    have hd:=actualLiteralBorelRoot_coe e w₀ pole (x,y) (hRoot _ hp)
    rw [hd]
    exact (hClass _ hp w hw).mp (hh.mp hcrit)
end
end Falconer
