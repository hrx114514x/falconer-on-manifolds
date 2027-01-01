import Falconer.ActualLiteralNamedCarrier
import Falconer.ActualNamedFarRetainedBand

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- The local actual analytic evidence before paying any D state.
The original child paths and stationary directions are fixed by the
context; no provisional positive-energy upper bound is a field. -/
structure ActualLiteralFarCoarseEvidence
    (ctx : ActualLiteralNamedContext E d N)
    (a b v i : ℕ) (P Q : List (Fin d→Bool))
    (V P₀ c S B₁ B₂ : ℝ) (ord₁ : I→ℕ) (ord₂ : J→ℕ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (α β : Measure (E×E)) where
  P₁ : List (Fin d→Bool)
  Q₁ : List (Fin d→Bool)
  P₂ : List (Fin d→Bool)
  Q₂ : List (Fin d→Bool)
  lengths : P₁.length=b ∧ Q₁.length=b ∧ P₂.length=b ∧ Q₂.length=b
  prefixes : P₁.take a=P ∧ Q₁.take a=P ∧ P₂.take a=Q ∧ Q₂.take a=Q
  test₁ : MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
    (suffixParentLeaf ctx.basis ctx.origin ctx.cube P₁ N)
    (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q₁ N) (ctx.directionOn P₁ Q₁))
  test₂ : MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
    (suffixParentLeaf ctx.basis ctx.origin ctx.cube P₂ N)
    (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q₂ N) (ctx.directionOn P₂ Q₂))
  Z₁ : Set (E×E)
  Z₂ : Set (E×E)
  measurable₁ : MeasurableSet Z₁
  measurable₂ : MeasurableSet Z₂
  support₁ : Z₁⊆actualNamedFarTestSet (N:=N) ctx.profile ctx.q b v (i+1)
    ctx.basis ctx.origin ctx.cube P₁ Q₁ ctx.tests (ctx.directionOn P₁ Q₁)
  support₂ : Z₂⊆actualNamedFarTestSet (N:=N) ctx.profile ctx.q b v (i+1)
    ctx.basis ctx.origin ctx.cube P₂ Q₂ ctx.tests (ctx.directionOn P₂ Q₂)
  zero₁ : ∀ x∉Z₁,∀ j,a₁ x j=0
  zero₂ : ∀ y∉Z₂,∀ j,a₂ y j=0
  bounds : ∀ᵐ p ∂(α.restrict Z₁).prod (β.restrict Z₂),
      c/P₀≤ctx.distance p.1 ∧ c/P₀≤ctx.distance p.2 ∧ S^2≤V*ctx.distance p.1 ∧ S^2≤V*ctx.distance p.2 ∧
        (∀ j,‖a₁ p.1 j‖≤B₁*S^(ord₁ j+ord₁ j)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(ord₂ j+ord₂ j))

/-- Select a genuine original far child directly from the actual
local evidence, before any assumed positive D bound. The selected
literal D energy pays every coarse quadruple. -/
theorem actualLiteralNamedFar_select_evidence
    (ctx : ActualLiteralNamedContext E d N)
    {a₀ t₀ a v i b : ℕ} (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀)
    (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v) (hab : a<b) (hbv : b<v)
    (o₁ o₂ : E) (h : ℝ) (K : Finset (FarCoarseQuad d)) (hK : K.Nonempty)
    (V P₀ c S B₁ B₂ : ℝ) (ord₁ : I→ℕ) (ord₂ : J→ℕ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (data : ∀ z∈K, ActualLiteralFarCoarseEvidence ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂
      (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h (SuffixParent ctx.basis ctx.origin ctx.cube P) z)
      (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h (SuffixParent ctx.basis ctx.origin ctx.cube Q) z)) :
    ∃ P' Q' : List (Fin d→Bool),
      ActualLiteralNamedState.valid (.positive b v (i+1) P' Q' : ActualLiteralNamedState E d) ∧
      ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
      ActualNamedStep ctx.profile ctx.q ctx.s N
        (ActualLiteralNamedState.frame (.angular a₀ t₀ a v i P Q m₁ m₂ : ActualLiteralNamedState E d))
        (ActualLiteralNamedState.frame (.positive b v (i+1) P' Q' : ActualLiteralNamedState E d)) .far ∧
      (∀ z (hz : z∈K), Nonempty (ActualNamedFarCoarseData (N:=N)
        ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube ctx.tests
        ctx.distance ctx.measure ctx.cutoff (ctx.mass b) V P₀ c S B₁ B₂
        (ctx.energy (.positive b v (i+1) P' Q')) ord₁ ord₂ a₁ a₂
        (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h
          (SuffixParent ctx.basis ctx.origin ctx.cube P) z)
        (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h
          (SuffixParent ctx.basis ctx.origin ctx.cube Q) z))) := by
  let candidates : Finset (List (Fin d→Bool)×List (Fin d→Bool)) :=
    K.attach.biUnion fun z => {((data z.val z.property).P₁,(data z.val z.property).Q₁),
      ((data z.val z.property).P₂,(data z.val z.property).Q₂)}
  have hmem₁ (z) (hz : z∈K) : ((data z hz).P₁,(data z hz).Q₁)∈candidates := by
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨z,hz⟩,Finset.mem_attach _ _,?_⟩
    simp
  have hmem₂ (z) (hz : z∈K) : ((data z hz).P₂,(data z hz).Q₂)∈candidates := by
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨z,hz⟩,Finset.mem_attach _ _,?_⟩
    simp
  have hn : candidates.Nonempty := by
    obtain ⟨z,hz⟩ := hK
    exact ⟨_,hmem₁ z hz⟩
  have hl (p) (hp : p∈candidates) : p.1.length=b ∧ p.2.length=b := by
    obtain ⟨z,hz,hp⟩ := Finset.mem_biUnion.mp hp
    have H := (data z.val z.property).lengths
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨H.1,H.2.1⟩
    · exact ⟨H.2.2.1,H.2.2.2⟩
  obtain ⟨p,hp,hvalid,hmax⟩ := actualLiteralNamedFar_select ctx b v i candidates hn hl hbv.le
  have hpre : (p.1.take a=P ∧ p.2.take a=P) ∨ (p.1.take a=Q ∧ p.2.take a=Q) := by
    obtain ⟨z,hz,hp⟩ := Finset.mem_biUnion.mp hp
    have H := (data z.val z.property).prefixes
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact Or.inl ⟨H.1,H.2.1⟩
    · exact Or.inr ⟨H.2.2.1,H.2.2.2⟩
  refine ⟨p.1,p.2,hvalid,hpre,actualLiteralNamedFar_frame ctx P Q p.1 p.2 m₁ m₂
    hwidth hv ha₀ hvt hslack hsplit hab hbv,?_⟩
  intro z hz
  let D := data z hz
  have h1 := hmax (D.P₁,D.Q₁) (hmem₁ z hz)
  have h2 := hmax (D.P₂,D.Q₂) (hmem₂ z hz)
  change ctx.positiveEnergy b v (i+1) D.P₁ D.Q₁ ≤ _ at h1
  change ctx.positiveEnergy b v (i+1) D.P₂ D.Q₂ ≤ _ at h2
  exact ⟨D.P₁,D.Q₁,D.P₂,D.Q₂,ctx.directionOn D.P₁ D.Q₁,ctx.directionOn D.P₂ D.Q₂,
    D.test₁,D.test₂,D.Z₁,D.Z₂,D.measurable₁,D.measurable₂,D.support₁,D.support₂,h1,h2,D.zero₁,D.zero₂,D.bounds⟩

end
end Falconer
