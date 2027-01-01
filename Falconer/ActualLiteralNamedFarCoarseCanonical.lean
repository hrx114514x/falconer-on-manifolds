import Falconer.ActualLiteralNamedFarPairEvidence

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 500000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}
  {I J : Type*} [Fintype I] [Fintype J]

/-- Every actual coarse quadruple automatically supplies the
canonical original four child paths, exact half-open pair laws and
a.e. coefficient support evidence. No coarse child label, boundary
nullity, extra collision law or D bound is assumed. -/
theorem actualLiteralFarCoarse_evidence_canonical
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a b v i : ℕ) (hab : a≤b)
    (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
    (V P₀ c S B₁ B₂ L : ℝ) (ord₁ : I→ℕ) (ord₂ : J→ℕ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ) (hD : Measurable ctx.distance)
    (hTest : ∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
      (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
    (hSupport₁ : ∀ P' Q' : List (Fin d→Bool),
      ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P'×SuffixParent ctx.basis ctx.origin ctx.cube Q',
      (∃ j,a₁ (xy.1,xy.2) j≠0)→xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q'))
    (hSupport₂ : ∀ P' Q' : List (Fin d→Bool),
      ∀ xy : SuffixParent ctx.basis ctx.origin ctx.cube P'×SuffixParent ctx.basis ctx.origin ctx.cube Q',
      (∃ j,a₂ (xy.1,xy.2) j≠0)→xy∈actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q'))
    (hcoef₁ : ∀ x,c/P₀≤ctx.distance x→S^2≤V*ctx.distance x→∀ j,‖a₁ x j‖≤B₁*S^(ord₁ j+ord₁ j))
    (hcoef₂ : ∀ x,c/P₀≤ctx.distance x→S^2≤V*ctx.distance x→∀ j,‖a₂ x j‖≤B₂*S^(ord₂ j+ord₂ j))
    (s₁ s₂ : Finset (Fin d→ℤ)) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
    let h := ctx.cube.side/(2:ℝ)^b
    ∀ z∈actualNamedFarCoarseQuads ctx.basis o o h L X Y s₁ s₂,
      Nonempty (ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂
        (actualLiteralFarClip ctx.distance c P₀ S V a₁) (actualLiteralFarClip ctx.distance c P₀ S V a₂)
        (actualNamedFarCoarseSource ctx.measure ctx.basis o h X z)
        (actualNamedFarCoarseTarget ctx.measure ctx.basis o h Y z)) := by
  dsimp only
  intro z hz
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^b
  obtain ⟨hz',p,hp,hclose⟩ := Finset.mem_filter.mp hz
  obtain ⟨P₁,hP₁,hpreP₁,heP₁⟩ := suffixCanonicalFloor_occupied ctx.basis ctx.origin ctx.cube P a b hP hab z.1.1
    ⟨p.1.1,hp.1.1.1,hp.1.1.2⟩
  obtain ⟨Q₁,hQ₁,hpreQ₁,heQ₁⟩ := suffixCanonicalFloor_occupied ctx.basis ctx.origin ctx.cube P a b hP hab z.2.1
    ⟨p.1.2,hp.1.2.1,hp.1.2.2⟩
  obtain ⟨P₂,hP₂,hpreP₂,heP₂⟩ := suffixCanonicalFloor_occupied ctx.basis ctx.origin ctx.cube Q a b hQ hab z.1.2
    ⟨p.2.1,hp.2.1.1,hp.2.1.2⟩
  obtain ⟨Q₂,hQ₂,hpreQ₂,heQ₂⟩ := suffixCanonicalFloor_occupied ctx.basis ctx.origin ctx.cube Q a b hQ hab z.2.2
    ⟨p.2.2,hp.2.2.1,hp.2.2.2⟩
  let α := (ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube P₁)).prod
    (ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube Q₁))
  let β := (ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube P₂)).prod
    (ctx.measure.restrict (SuffixParent ctx.basis ctx.origin ctx.cube Q₂))
  have hα : actualNamedFarCoarseSource ctx.measure ctx.basis o h X z=α := by
    unfold actualNamedFarCoarseSource
    rw [heP₁,heQ₁]
  have hβ : actualNamedFarCoarseTarget ctx.measure ctx.basis o h Y z=β := by
    unfold actualNamedFarCoarseTarget
    rw [heP₂,heQ₂]
  obtain ⟨Z₁,hZ₁m,hZ₁s,hzero₁,hbounds₁⟩ := actualLiteralFarPair_evidence ctx b v i P₁ Q₁ c P₀ S V B₁ ord₁ a₁ hD
    (hTest P₁ Q₁) (hSupport₁ P₁ Q₁) (fun x _=>hcoef₁ x)
  obtain ⟨Z₂,hZ₂m,hZ₂s,hzero₂,hbounds₂⟩ := actualLiteralFarPair_evidence ctx b v i P₂ Q₂ c P₀ S V B₂ ord₂ a₂ hD
    (hTest P₂ Q₂) (hSupport₂ P₂ Q₂) (fun x _=>hcoef₂ x)
  change Nonempty (ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂ _ _
      (actualNamedFarCoarseSource ctx.measure ctx.basis o h X z)
      (actualNamedFarCoarseTarget ctx.measure ctx.basis o h Y z))
  rw [hα,hβ]
  refine ⟨⟨P₁,Q₁,P₂,Q₂,⟨hP₁,hQ₁,hP₂,hQ₂⟩,⟨hpreP₁,hpreQ₁,hpreP₂,hpreQ₂⟩,
    hTest P₁ Q₁,hTest P₂ Q₂,Z₁,Z₂,hZ₁m,hZ₂m,hZ₁s,hZ₂s,hzero₁,hzero₂,?_⟩⟩
  haveI : IsFiniteMeasure α := by dsimp [α]; infer_instance
  haveI : IsFiniteMeasure β := by dsimp [β]; infer_instance
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=α.restrict Z₁) (ν:=β.restrict Z₂)).ae hbounds₁,
    (Measure.quasiMeasurePreserving_snd (μ:=α.restrict Z₁) (ν:=β.restrict Z₂)).ae hbounds₂] with x hx hy
  exact ⟨hx.1,hy.1,hx.2.1,hy.2.1,hx.2.2,hy.2.2⟩

end
end Falconer
