import Falconer.ActualLiteralTwoOuterClassesCut
import Falconer.ActualLiteralHighDepthBudget
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N:ℕ}

/-- A positive occupied literal cell contains an actual measured point of
the fixed endpoint support. Consequently the entire original half-open
cell, not just its measured subset, lies in the support ball enlarged
by its true physical diameter. -/
theorem actualLiteral_occupied_cell_ball
    (b:OrthonormalBasis (Fin d) ℝ E) (o x₀:E) (C:FrostmanCube d)
    (ρ:Measure E) {r δ:ℝ} (hρ:∀ᵐ x ∂ρ,x∈closedBall x₀ r)
    (p:List (Fin d→Bool)) (hpos:0<ρ (suffixPhysicalCube b o (C.descend p)))
    (hdiam:Real.sqrt d*(C.descend p).side≤δ) :
    suffixPhysicalCube b o (C.descend p)⊆closedBall x₀ (r+δ) := by
  have hex : ∃ y∈suffixPhysicalCube b o (C.descend p),y∈closedBall x₀ r := by
    by_contra! h
    have hsub : suffixPhysicalCube b o (C.descend p)⊆(closedBall x₀ r)ᶜ := fun x hx=>h x hx
    have hNull : ρ (closedBall x₀ r)ᶜ=0 := ae_iff.mp hρ
    exact (not_lt_of_ge ((measure_mono hsub).trans_eq hNull)) hpos
  obtain ⟨y,hy,hyR⟩ := hex
  intro x hx
  have H := (dist_triangle x y x₀).trans
    (add_le_add ((suffixPhysicalCube_diam b o _ hx hy).trans hdiam) (mem_closedBall.mp hyR))
  exact mem_closedBall.mpr (by linarith only [H])

/-- The measured support ball is still the almost-everywhere support
of the exact charged original class measure. No new restriction is
inserted in the class law. -/
theorem chargedOriginalClassLaw_ae_ball
    (μ:Measure E) (X:Set E) (x₀:E) (r:ℝ) (h:∀ᵐ x ∂μ,x∈closedBall x₀ r) :
    ∀ᵐ x ∂chargedOriginalClassLaw μ X,x∈closedBall x₀ r := by
  exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

/-- Uniform full-cell diameter at every descendant depth a≥λN.
The fixed geometrical widening is chosen before N. -/
theorem actualLiteral_occupied_diameter_eventual (b:OrthonormalBasis (Fin d) ℝ E) (C:FrostmanCube d)
    (δ lamDepth:ℝ) (hδ:0<δ) (hLam:0<lamDepth) :
    ∃ N₀:ℕ,∀ N≥N₀,∀ a:ℕ,lamDepth*(N:ℝ)≤a→∀ p:List (Fin d→Bool),p.length=a→
      Real.sqrt d*(C.descend p).side≤δ := by
  let Cdiam := Real.sqrt d*C.side
  let ε := δ/(Cdiam+1)
  have hCdiam : 0≤Cdiam := mul_nonneg (Real.sqrt_nonneg _) C.pos.le
  have hε : 0<ε := div_pos hδ (by linarith)
  obtain ⟨N₀,H⟩ := actualLiteral_high_depth_budget ε 1 lamDepth hε (by norm_num) hLam
  refine ⟨N₀,?_⟩
  intro N hN a ha p hp
  have H' := (H N hN a ha).1
  rw [C.descend_side,hp]
  calc
    _ = Cdiam*((2:ℝ)^a)⁻¹ := by dsimp [Cdiam]; ring
    _ ≤ Cdiam*ε := mul_le_mul_of_nonneg_left H' hCdiam
    _ ≤ (Cdiam+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    _ = δ := by dsimp [ε]; field_simp [show Cdiam+1≠0 by linarith]

/-- The actual whole original selected class union of occupied leaves is
inside the widened fixed physical patch; its occupied cut-centres are
inside the same widened ball. Lower original mass, not measure
membership of an arbitrary point, guarantees genuine occupied cells. -/
theorem actualLiteral_class_occupied_ball
    (P:ActualLiteralOuterClasses E d N) (b:OrthonormalBasis (Fin d) ℝ E) (o x₀:E)
    (C:FrostmanCube d) (μ:Measure E) (s err lam κ:ℝ)
    (hGood:P.Good b o C μ s err lam κ) (t:List ℕ) (ht:t∈P.ids)
    {r δ:ℝ} (hSupport:∀ᵐ x ∂μ,x∈closedBall x₀ r)
    (c:ℕ) (hc:c≤N)
    (hDiamN:∀ p:List (Fin d→Bool),p.length=N→Real.sqrt d*(C.descend p).side≤δ)
    (hDiamc:∀ p:List (Fin d→Bool),p.length=c→Real.sqrt d*(C.descend p).side≤δ) :
    literalCanonicalClassSupport b o C (P.leaves t)⊆closedBall x₀ (r+δ) ∧
      ∀ l:bCanonicalOccupiedPrefixes (P.leaves t) c,
        suffixPhysicalCentre b o (C.descend l.val)∈closedBall x₀ (r+δ) := by
  obtain ⟨_,_,_,hClass⟩ := hGood
  obtain ⟨_,_,_,_,_,_,_,_,hLow,_,_,_,_⟩ := hClass t ht
  let ρ := chargedOriginalClassLaw μ (P.X t)
  have hρ := chargedOriginalClassLaw_ae_ball μ (P.X t) x₀ r hSupport
  have hPos (a:ℕ) (ha:a≤N) (p:List (Fin d→Bool)) (hp:p.length=a)
      (hOcc:∃ l∈P.leaves t,l.val.take a=p) :
      0<ρ (suffixPhysicalCube b o (C.descend p)) :=
    (ENNReal.ofReal_pos.mpr (by positivity : 0<((2:ℝ)^N)^(-P.m t a-err))).trans_le (hLow a ha p hp hOcc)
  constructor
  · intro x hx
    change nearShellCoordinates b o x∈C.gridLeafUnion (P.leaves t) at hx
    simp only [FrostmanCube.gridLeafUnion,Set.mem_iUnion] at hx
    obtain ⟨l,hl,hx⟩ := hx
    have hp : l.val.length=N := l.property
    have hOcc : ∃ v∈P.leaves t,v.val.take N=l.val := ⟨l,hl,List.take_of_length_le (by rw [hp])⟩
    exact actualLiteral_occupied_cell_ball b o x₀ C ρ hρ l.val (hPos N le_rfl l.val hp hOcc) (hDiamN _ hp) hx
  · intro l
    have hp := bCanonicalOccupied_length (P.leaves t) c hc l
    have hOcc : ∃ v∈P.leaves t,v.val.take c=l.val := Finset.mem_image.mp l.property
    exact actualLiteral_occupied_cell_ball b o x₀ C ρ hρ l.val (hPos c hc l.val hp hOcc) (hDiamc _ hp)
      (suffixPhysicalCentre_mem b o _)
end
end Falconer
