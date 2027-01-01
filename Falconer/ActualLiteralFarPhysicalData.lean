import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualFarGraphPhysicalParam
import Falconer.IntrinsicPathAlgebra

open Set Metric Filter MeasureTheory ChartedSpace
open scoped ContDiff InnerProductSpace Manifold
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- The positive physical distance frequency does not depend on the orientation
in which the stationary phase represents the original physical pair. -/
theorem actualFar_physical_distance_swap
    [HasContDiffBump E] [HasContDiffBump (FixedFrameMorseParameter E)]
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) 1 M] (Q : M→E→ℝ) (scale : ℝ) (z : M)
    (heven : ∀ z v,Q z (-v)=Q z v)
    (e : ℝ) (he : 0<e) (x y : E) (hne : x≠y) :
    actualIntrinsicZoomDistance Q scale z (smoothPatchPhysicalMorseParameter e (x,y)) =
      actualIntrinsicZoomDistance Q scale z (smoothPatchPhysicalMorseParameter e (y,x)) := by
  rw [smoothPatchPhysicalMorseParameter_distance Q scale z e he x y hne,
    smoothPatchPhysicalMorseParameter_distance Q scale z e he y x hne.symm]
  congr 1
  ext v
  constructor <;> rintro ⟨P,_,rfl⟩
  · exact ⟨P.reverse heven,mem_univ _,congrArg (fun r:ℝ=>scale*r) (P.reverse_length heven)⟩
  · exact ⟨P.reverse heven,mem_univ _,congrArg (fun r:ℝ=>scale*r) (P.reverse_length heven)⟩

/-- All genuine physical pairs in the actual root collar have their
canonical reversed parameter in the common compact segment set, with
the precise original physical phase identity needed by the angular
stationary polynomial. No altered coordinate distance is used. -/
theorem actualFar_original_pair_parameters
    {Ψ : ℝ×(E×E)→ℝ} {O : Set E} {δ e ε : ℝ}
    (hδ : 0<δ) (hO : IsOpen O)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O×ˢball (0:E) (1/4))))
    (hflat : ∀ q∈O,∀ x∈ball (0:E) (1/4),Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (he : 0<e) (heI : e∈Ioo (-δ) δ) (heε : e≤ε/2)
    (ctx : ActualLiteralNamedContext E d N) (X : Set (E×E))
    (hx : ∀ x∈X,x.1∈closedBall (0:E) (e/80) ∧ x.2∈closedBall (0:E) (e/80) ∧ x.1≠x.2)
    (hSphere : ∀ w:DirectionSphere E,(w:E)∈O)
    (hphase : ∀ x∈X,∀ w:DirectionSphere E,
      ctx.phase (w,x.1)=e*Ψ (e,(w,e⁻¹ • x.1)) ∧ ctx.phase (w,x.2)=e*Ψ (e,(w,e⁻¹ • x.2))) :
    let p := fun x:E×E=>smoothPatchPhysicalMorseParameter e (x.2,x.1)
    let C := Icc (-(ε/2)) (ε/2)×ˢretainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80))
    (∀ x∈X,p x∈C ∧ 0<(p x).1 ∧ 0<(p x).2.2.1) ∧
    (∀ x∈X,∀ w:DirectionSphere E,
      ctx.phase (w,x.1)-ctx.phase (w,x.2)=((p x).1*(p x).2.2.1)*zoomInversePhase Ψ (p x) w) := by
  dsimp only
  let p := fun x:E×E=>smoothPatchPhysicalMorseParameter e (x.2,x.1)
  have hball : ∀ x:E,x∈closedBall 0 (e/80)→e⁻¹ • x∈closedBall 0 (1/80) := by
    intro x hx
    have H : ‖x‖≤e/80 := by simpa [mem_closedBall,dist_zero_right] using hx
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
    calc
      _ ≤ e⁻¹*(e/80) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr he.le)
      _ = _ := by field_simp
  constructor
  · intro x hx'
    obtain ⟨h₀,hℓ,_,_,_⟩ := smoothPatchPhysicalMorseParameter_endpoints e he x.2 x.1 (hx x hx').2.2.symm
    refine ⟨⟨⟨?_,?_⟩,?_⟩,h₀.symm ▸ he,hℓ⟩
    · rw [h₀]; linarith
    · rwa [h₀]
    · apply smoothPatchPhysicalMorseParameter_mem e he (1/80) x.2 x.1
      · simpa [mul_div_assoc] using (hx x hx').2.1
      · simpa [mul_div_assoc] using (hx x hx').1
      · exact (hx x hx').2.2.symm
  · intro x hx' w
    obtain ⟨h₀,_,_,he₁,he₂⟩ := smoothPatchPhysicalMorseParameter_endpoints e he x.2 x.1 (hx x hx').2.2.symm
    have h₁ : (p x).2.1=e⁻¹ • x.2 := by
      have H := congrArg (fun v:E=>e⁻¹ • v) he₁
      dsimp only at H
      rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul] at H
      exact H
    have h₂ : (p x).2.1+(p x).2.2.1 • (p x).2.2.2=e⁻¹ • x.1 := by
      have H := congrArg (fun v:E=>e⁻¹ • v) he₂
      dsimp only at H
      rw [smul_smul,inv_mul_cancel₀ he.ne',one_smul] at H
      exact H
    have hb₁ := closedBall_subset_ball (show (1/80:ℝ)<1/4 by norm_num) (hball x.1 (hx x hx').1)
    have hb₂ := closedBall_subset_ball (show (1/80:ℝ)<1/4 by norm_num) (hball x.2 (hx x hx').2.1)
    have H := actualGraphPhysicalScalar_inverseSegment_eq hδ hO isOpen_ball (convex_ball _ _) hΨ hflat (p x)
      (h₀.symm ▸ heI) (hSphere w) (h₁.symm ▸ hb₂) (h₂.symm ▸ hb₁)
    rw [h₂,h₁,h₀] at H
    rw [(hphase x hx' w).1,(hphase x hx' w).2]
    change actualGraphPhysicalScalar Ψ e w (e⁻¹ • x.1)-actualGraphPhysicalScalar Ψ e w (e⁻¹ • x.2)=_
    exact H

end
end Falconer
