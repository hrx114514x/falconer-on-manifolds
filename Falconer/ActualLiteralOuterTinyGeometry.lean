import Falconer.ActualLiteralOuterGeometryPacket
open Set MeasureTheory Metric
namespace Falconer
noncomputable section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The nonunit outer A cell is chosen from the true two physical
support centres, using the one fixed global separation constant.
The tiny local ball and the widened actual leaf supports give all
normalized geometry, with no test depending on dyadic depth. -/
theorem actualLiteral_outer_tiny_geometry
    (e Rloc γ sep Bmax rShell:ℝ)
    (he:0<e) (he1:e≤1) (hγ:0<γ) (hsep:0<sep)
    (hRloc:Rloc=sep/8) (hmargin:2*Rloc+γ≤sep) (hBmax:sep≤Bmax)
    (hrShell:0<rShell) (hrTiny:rShell≤e*sep/320) (hrTiny':rShell≤e/160)
    (x₀ y₀:E) (hx:x₀∈closedBall (0:E) rShell) (hy:y₀∈closedBall (0:E) rShell)
    (hne:x₀≠y₀) (X Y:Set E)
    (hX:X⊆closedBall x₀ (dist x₀ y₀/8)) (hY:Y⊆closedBall y₀ (dist x₀ y₀/8)) :
    ∃ κ∈actualLiteralHighPtest (E:=E) Rloc γ Bmax,
      ∃ hκ₁:κ.1=e,∃ hκ₂:0<κ.2.1,
      κ.1*κ.2.1=dist x₀ y₀/sep ∧
      let F := actualLowPhysicalLeftCoord κ (by rw [hκ₁];exact he.ne') hκ₂.ne'
      let G := actualLowPhysicalRightCoord κ (by rw [hκ₁];exact he.ne') hκ₂.ne'
      F.symm '' X⊆closedBall (0:E) Rloc ∧
      G.symm '' Y⊆closedBall (0:E) Rloc ∧
      (∀ u∈closedBall (0:E) Rloc,∀ v∈closedBall (0:E) Rloc,
        F u∈closedBall (0:E) (e/80) ∧ G v∈closedBall (0:E) (e/80) ∧ F u≠G v ∧
        (shellCellFrame κ (u,v)).2∈retainedCompactSegments (closedBall (0:E) (1/80)) (2*(1/80:ℝ))) ∧
      (∀ x y:E,shellCellFrame κ (F.symm x,G.symm y)=smoothPatchPhysicalMorseParameter e (x,y)) := by
  let r:=dist x₀ y₀/sep
  have hr:0<r:=div_pos (dist_pos.mpr hne) hsep
  have hdist:dist x₀ y₀≤2*rShell:=by
    have hh:=dist_triangle x₀ (0:E) y₀
    rw [dist_comm (0:E) y₀] at hh
    linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
  have hrle:r≤e/160:=by
    apply (div_le_iff₀ hsep).mpr
    nlinarith [hdist,hrTiny]
  have hrlarge:r≤e:=hrle.trans (by linarith)
  have hrR:r*Rloc=dist x₀ y₀/8:=by
    rw [hRloc];dsimp [r];field_simp [hsep.ne']
  have hsmall:r*Rloc≤e/160:=by
    rw [hrR]
    linarith [hdist,hrTiny']
  have hxRoot:=closedBall_subset_closedBall hrTiny' hx
  have hyRoot:=closedBall_subset_closedBall hrTiny' hy
  have hsep':sep*r≤dist y₀ x₀:=by
    rw [dist_comm y₀ x₀];dsimp [r];field_simp [hsep.ne']
  have hmax':dist y₀ x₀≤Bmax*r:=by
    have hh:=mul_le_mul_of_nonneg_right hBmax hr.le
    have heq:sep*r=dist y₀ x₀:=by rw [dist_comm y₀ x₀];dsimp [r];field_simp [hsep.ne']
    exact heq ▸ hh
  obtain ⟨κ,hκ,hκe,hκ₂,hscale,hF,hG,hGeom,hFrame⟩:=
    actualLiteral_outer_geometry_packet e Rloc γ sep Bmax r he he1 hγ hmargin hr hrlarge hsmall
      x₀ y₀ hxRoot hyRoot hsep' hmax' X Y (by simpa [hrR] using hX) (by simpa [hrR] using hY)
  have hscale':κ.1*κ.2.1=r:=inv_injective hscale
  exact ⟨κ,hκ,hκe,hκ₂,hscale',hF,hG,hGeom,hFrame⟩
end
end Falconer
