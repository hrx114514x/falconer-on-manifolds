import Falconer.ActualLiteralFixedAffineAnalytic
import Falconer.ActualLiteralFixedGeometryNumeric
import Falconer.ActualLiteralRootContextGeometry
import Falconer.ActualLiteralOuterRootMass

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]
  [IsFiniteMeasure ((volume : Measure E).toSphere)]
  {n j JB Jfar : ℕ} [Fact (Module.finrank ℝ E=n+2)] {D:E×E→ℝ} {U:Set E}

/-- All radii of the later common original cube are fixed before
either original measure; the packet's exact dmin/dmax/sep and
outer normalization bounds are unchanged. -/
theorem ActualLiteralFixedAffineAnalytic.shell_radius
    (P : ActualLiteralFixedAffineAnalytic n j JB Jfar D U) (d:ℕ) :
    ∃ rShell > 0,rShell ≤ P.e/80 ∧ rShell ≤ P.e/160 ∧ rShell ≤ P.e*P.sep/320 ∧
      4*Real.sqrt d*rShell ≤ P.e/160 ∧ 4*Real.sqrt d*rShell ≤ P.Rloc ∧
      2*(4*Real.sqrt d*rShell) ≤ P.sep ∧ 4*Real.sqrt d*rShell ≤ 1/2 ∧
      P.M*(2+2*(4*Real.sqrt d*rShell)) ≤ P.dmax := by
  obtain ⟨r,hr,hr80,hr160,hrsep,hdiam,hRloc,hsep,hd1⟩ :=
    actualLiteral_geometry_radius d P.sep P.Rloc P.e P.sep_pos P.Rloc_pos P.e_pos P.Rloc_eq
  refine ⟨r,hr,hr80,hr160,hrsep,hdiam,hRloc,hsep,hd1,?_⟩
  rw [P.dmax_eq]
  nlinarith only [mul_le_mul_of_nonneg_left hd1 P.M_pos.le]

/-- The smaller phase collar is contained in the same actual metric
collar. The true two-sided metric, exact diagonal and symmetry
therefore hold on the entire physical phase collar. -/
theorem ActualLiteralFixedAffineAnalytic.phase_metric
    (P : ActualLiteralFixedAffineAnalytic n j JB Jfar D U) :
    closedBall (0:E) (P.e/80)⊆U ∧
    (∀ x∈closedBall (0:E) (P.e/80),∀ y∈closedBall (0:E) (P.e/80),
      P.m*dist x y ≤ D (x,y)∧D (x,y) ≤ P.M*dist x y) ∧
    (∀ x∈closedBall (0:E) (P.e/80),D (x,x)=0) ∧
    (∀ x∈closedBall (0:E) (P.e/80),∀ y∈closedBall (0:E) (P.e/80),D (x,y)=D (y,x)) := by
  have H : closedBall (0:E) (P.e/80)⊆closedBall (0:E) P.metricRadius:=closedBall_subset_closedBall P.e_metric
  exact ⟨H.trans P.root_U,fun x hx y hy=>P.metric x (H hx) y (H hy),
    fun x hx=>P.diag x (H hx),fun x hx y hy=>P.symmetry x (H hx) y (H hy)⟩

/-- At every actual source class point and true original descendant
centre the one fixed physical normalization lands in the smaller
stationary collar. The Borel endpoint phase is exactly the same Ψ. -/
theorem ActualLiteralFixedAffineAnalytic.class_geometry
    (P : ActualLiteralFixedAffineAnalytic n j JB Jfar D U)
    {d N:ℕ} (basis:OrthonormalBasis (Fin d) ℝ E) (origin:E) (cube:FrostmanCube d)
    (hroot:suffixPhysicalCube basis origin cube⊆closedBall (0:E) (P.e/160))
    (leaves:Finset (FrostmanCube.GridLeaf d N)) :
    let Class := literalCanonicalClassSupport basis origin cube leaves
    let F : E≃ᵐ E := literalPhysicalNormalize (E:=E) P.e P.e_pos.ne'
    (Class⊆closedBall (0:E) (P.e/80)) ∧
    (∀ x∈Class,F x∈closedBall (0:E) (1/80)) ∧
    (∀ p ≤ N,∀ k:bCanonicalOccupiedPrefixes leaves p,
      P.e⁻¹ • suffixPhysicalCentre basis origin (cube.descend k.val)∈closedBall (0:E) (1/80)) ∧
    (∀ w:DirectionSphere E,∀ x∈Class,P.Φ P.e (w,x)=P.e*P.Ψ (P.e,(w,F x))) := by
  let Class := literalCanonicalClassSupport basis origin cube leaves
  let F : E≃ᵐ E := literalPhysicalNormalize (E:=E) P.e P.e_pos.ne'
  have hClassRoot : Class⊆suffixPhysicalCube basis origin cube := fun x hx=>(literalCanonicalClassSupport_root basis origin cube leaves x hx).2
  have hsmall : P.e/160 ≤ P.e/80 := by linarith [P.e_pos]
  have hR : suffixPhysicalCube basis origin cube⊆closedBall (0:E) (P.e/80) := hroot.trans (closedBall_subset_closedBall hsmall)
  have hC := hClassRoot.trans hR
  have hNormBall (x:E) (hx:x∈closedBall (0:E) (P.e/80)) : F x∈closedBall (0:E) (1/80) := by
    apply (actualLiteralFar_normalized_ball_iff P.e (1/80) P.e_pos x).2
    simpa only [show P.e*(1/80:ℝ)=P.e/80 by ring] using hx
  refine ⟨hC,fun x hx=>hNormBall x (hC hx),?_,?_⟩
  · intro p hp k
    have hmem : suffixPhysicalCentre basis origin (cube.descend k.val)∈suffixPhysicalCube basis origin cube :=
      cube.descend_subset k.val (suffixPhysicalCentre_mem basis origin _)
    have H := hNormBall _ (hR hmem)
    change (0:E)+P.e⁻¹ • suffixPhysicalCentre basis origin (cube.descend k.val)∈closedBall (0:E) (1/80) at H
    simpa only [zero_add] using H
  · intro w x hx
    have hwO := P.sphere_O w (by simpa [mem_sphere,dist_zero_right] using w.property)
    have hV : x∈ball (0:E) (9*(P.e/80)) := closedBall_subset_ball (by linarith [P.e_pos]) (hC hx)
    rw [P.phase_norm _ _ hwO hV]
    change P.e*P.Ψ (P.e,(w,P.e⁻¹ • x))=P.e*P.Ψ (P.e,(w,(0:E)+P.e⁻¹ • x))
    rw [zero_add]

/-- Actual physical phase and exact forward positive stationary
root directly supply the full suffix comparison and touch inputs. -/
theorem ActualLiteralFixedAffineAnalytic.suffix_max_touch
    (P : ActualLiteralFixedAffineAnalytic n j JB Jfar D U) :
    let Z := closedBall (0:E) (P.e/80)
    (∀ x∈Z,∀ y∈Z,∀ w:E,‖w‖=1→P.Φ P.e (w,y)-P.Φ P.e (w,x) ≤ D (x,y)) ∧
    (∀ x∈Z,∀ y∈Z,x≠y→
      let w := P.w₀ (smoothPatchPhysicalMorseParameter P.e (x,y))
      ‖w‖=1 ∧ P.Φ P.e (w,y)-P.Φ P.e (w,x)=D (x,y)) := by
  constructor
  · intro x hx y hy w hw
    let q : DirectionSphere E := ⟨w,by simpa [mem_sphere,dist_zero_right] using hw⟩
    have H := P.phase_gap x hx y hy q
    have H' := (abs_le.mp H).1
    change -D (x,y) ≤ P.Φ P.e (w,x)-P.Φ P.e (w,y) at H'
    linarith only [H']
  · intro x hx y hy hne
    exact (P.root_touch x hx y hy hne).2.2

/-- The one actual normalized Ψ covers the larger fixed ball
required by A/B/direct and graph expansions. -/
theorem ActualLiteralFixedAffineAnalytic.normalized_graph_domain
    (P : ActualLiteralFixedAffineAnalytic n j JB Jfar D U) :
    ∀ w∈sphere (0:E) 1,∀ x∈closedBall (0:E) (1/10),
      (P.e,(w,x))∈Ioo (-P.ε) P.ε×ˢ(P.O×ˢball (0:E) (1/4)) := by
  intro w hw x hx
  refine ⟨⟨?_,?_⟩,P.sphere_O w (by simpa [mem_sphere,dist_zero_right] using hw),
    closedBall_subset_ball (by norm_num) hx⟩
  · linarith [P.e_pos,P.ε_pos]
  · linarith [P.e_phase,P.ε_pos]

end
end Falconer
