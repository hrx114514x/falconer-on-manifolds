import Falconer.ActualLiteralNamedFarCoarseAE
import Falconer.ActualLiteralNamedNearGrid
import Falconer.ActualLiteralNamedFullSupport

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 500000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Restrict a genuine shared stationary array to the bandwise
frequency-valid pairs. On the comparable retained band no
coefficient is changed. -/
def actualLiteralFarClip (D : E×E→ℝ) (c P₀ S V : ℝ) (a : E×E→I→ℂ) :
    E×E→I→ℂ := fun x j=>if c/P₀≤D x ∧ S^2≤V*D x then a x j else 0

theorem actualLiteralFarClip_eq (D : E×E→ℝ) (c P₀ S V : ℝ) (a : E×E→I→ℂ)
    (x : E×E) (hx : c/P₀≤D x ∧ S^2≤V*D x) :
    actualLiteralFarClip D c P₀ S V a x=a x := by funext j; simp [actualLiteralFarClip,hx]

/-- The local pair evidence uses a true original child rectangle.
Global coefficient zeros are not needed; the pair law is supported
on its own canonical rectangle and the clipped nonzero coefficients
force membership in its true original test relation. -/
theorem actualLiteralFarPair_evidence (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (b v i : ℕ) (P Q : List (Fin d→Bool)) (c P₀ S V B : ℝ)
    (order : I→ℕ) (a : E×E→I→ℂ) (hD : Measurable ctx.distance)
    (hTest : MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q)))
    (hSupport : ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
      (∃ j,a (xy.1,xy.2) j≠0)→xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q))
    (hcoef : ∀ p∈(SuffixParent ctx.basis ctx.origin ctx.cube P)×ˢ(SuffixParent ctx.basis ctx.origin ctx.cube Q),
      c/P₀≤ctx.distance p→S^2≤V*ctx.distance p→∀ j,‖a p j‖≤B*S^(order j+order j)) :
    let α := (ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube P)).prod
      (ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube Q))
    ∃ Z : Set (E×E), MeasurableSet Z ∧
      Z⊆actualNamedFarTestSet (N:=N) ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube P Q ctx.tests (ctx.directionOn P Q) ∧
      (∀ᵐ x ∂α,x∉Z→∀ j,actualLiteralFarClip ctx.distance c P₀ S V a x j=0) ∧
      (∀ᵐ x ∂α.restrict Z,c/P₀≤ctx.distance x ∧ S^2≤V*ctx.distance x ∧
        ∀ j,‖actualLiteralFarClip ctx.distance c P₀ S V a x j‖≤B*S^(order j+order j)) := by
  dsimp only
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let α := (ctx.measure.restrict X).prod (ctx.measure.restrict Y)
  let G := actualNamedFarTestSet (N:=N) ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube P Q ctx.tests (ctx.directionOn P Q)
  let W : Set (E×E) := {p | c/P₀≤ctx.distance p ∧ S^2≤V*ctx.distance p}
  let Z := G∩W
  have hG : MeasurableSet G := actualNamedFarTestSet_measurable _ _ _ _ _ _ _ _ _ _ _ _ hTest
  have hW : MeasurableSet W := (measurableSet_le measurable_const hD).inter
    (measurableSet_le measurable_const (measurable_const.mul hD))
  have hZ : MeasurableSet Z := hG.inter hW
  have hlocal : ∀ᵐ x ∂α,x∈X×ˢY := by
    unfold α
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((suffixPhysicalCube_measurable _ _ _).prod (suffixPhysicalCube_measurable _ _ _))
  refine ⟨Z,hZ,inter_subset_left,?_,?_⟩
  · filter_upwards [hlocal] with x hx
    intro hn j
    by_cases hw : x∈W
    · rw [show actualLiteralFarClip ctx.distance c P₀ S V a x j=a x j from congrFun (actualLiteralFarClip_eq _ _ _ _ _ _ _ hw) j]
      apply Classical.byContradiction
      intro ha
      let xy : X×Y := (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩)
      have htest := hSupport xy ⟨j,ha⟩
      have hg : x∈G := ⟨xy,htest,rfl⟩
      exact hn ⟨hg,hw⟩
    · exact if_neg hw
  · filter_upwards [ae_restrict_mem hZ (μ:=α)] with x hx
    have hw := hx.2
    refine ⟨hw.1,hw.2,?_⟩
    intro j
    rw [actualLiteralFarClip_eq _ _ _ _ _ _ _ hw]
    have hg := hx.1
    obtain ⟨xy,hxy,rfl⟩ := hg
    exact hcoef _ ⟨xy.1.property,xy.2.property⟩ hw.1 hw.2 j

/-- Coefficient support on the actual signed stationary direction
implies the original tested child relation for any true child
rectangle, even when lifted words have reached coefficients. -/
theorem actualLiteralLiftedFar_coeff_support
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a b v i : ℕ)
    (hq : 0<ctx.q) (ha₀ : a₀≤a) (hab : a<b) (hvt : v≤t₀)
    (u : ActualLiteralLiftedEndpoint E V) (aCoeff : E×E→I→ℂ)
    (hc : HasCompactSupport u.cap) (he : ‖u.pole‖=1)
    (ho : ∀ z,⟪u.pole,u.tangent z⟫_ℝ=0)
    (hL : ∀ t z,u.axial (t,z)=t • u.pole+u.tangent z)
    (hs : tsupport u.cap⊆{q | 0<(u.axial.symm q).1})
    (hcoeff : ∀ x : E×E,(∃ j,aCoeff x j≠0)→
      let amp := fun w : E=>u.symbol ctx a₀ t₀ a i (x.1,w)*conj (u.symbol ctx a₀ t₀ a i (x.2,w))
      (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
    (P Q : List (Fin d→Bool))
    (xy : SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q)
    (hn : ∃ j,aCoeff (xy.1,xy.2) j≠0) :
    xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q N) (ctx.directionOn P Q) :=
  actualLiteralLiftedFar_support_relation_signed ctx P Q a₀ t₀ a b v i hq ha₀ hab hvt u u hc hc he he ho ho hL hL hs hs xy
    (hcoeff (xy.1,xy.2) hn)

end
end Falconer
