import Falconer.ActualLiteralNamedCarrier

open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Replace an arbitrary preliminary upper bound in the coarse
stationary data by the energy of an actual selected positive child
from the same original finite labels. No new phase, direction, class
law, model mass, or test family is introduced. -/
theorem actualLiteralNamedFar_select_coarse_data
    (ctx : ActualLiteralNamedContext E d N)
    {a₀ t₀ a v i b : ℕ} (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀)
    (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v) (hab : a<b) (hbv : b<v)
    (o₁ o₂ : E) (h : ℝ) (K : Finset (FarCoarseQuad d)) (hK : K.Nonempty)
    (V P₀ c S B₁ B₂ Zold : ℝ) (ord₁ : I→ℕ) (ord₂ : J→ℕ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (data : ∀ z∈K, ActualNamedFarCoarseData (N:=N)
      ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube ctx.tests
      ctx.distance ctx.measure ctx.cutoff (ctx.mass b) V P₀ c S B₁ B₂ Zold ord₁ ord₂ a₁ a₂
      (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h
        (SuffixParent ctx.basis ctx.origin ctx.cube P) z)
      (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h
        (SuffixParent ctx.basis ctx.origin ctx.cube Q) z))
    (hlen : ∀ z (hz : z∈K), let D := data z hz
      D.P₁.length=b ∧ D.Q₁.length=b ∧ D.P₂.length=b ∧ D.Q₂.length=b)
    (hprefix : ∀ z (hz : z∈K), let D := data z hz
      D.P₁.take a=P ∧ D.Q₁.take a=P ∧ D.P₂.take a=Q ∧ D.Q₂.take a=Q)
    (hdir : ∀ z (hz : z∈K), let D := data z hz
      D.w₁=ctx.directionOn D.P₁ D.Q₁ ∧ D.w₂=ctx.directionOn D.P₂ D.Q₂) :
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
    have H := hlen z.val z.property
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact ⟨H.1,H.2.1⟩
    · exact ⟨H.2.2.1,H.2.2.2⟩
  obtain ⟨p,hp,hvalid,hmax⟩ := actualLiteralNamedFar_select ctx b v i candidates hn hl hbv.le
  have hpre : (p.1.take a=P ∧ p.2.take a=P) ∨ (p.1.take a=Q ∧ p.2.take a=Q) := by
    obtain ⟨z,hz,hp⟩ := Finset.mem_biUnion.mp hp
    have H := hprefix z.val z.property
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
  have hdir₁ : D.w₁=ctx.directionOn D.P₁ D.Q₁ := (hdir z hz).1
  have hdir₂ : D.w₂=ctx.directionOn D.P₂ D.Q₂ := (hdir z hz).2
  unfold ActualLiteralNamedContext.positiveEnergy at h1 h2
  rw [←hdir₁] at h1
  rw [←hdir₂] at h2
  exact ⟨D.P₁,D.Q₁,D.P₂,D.Q₂,D.w₁,D.w₂,D.test₁,D.test₂,D.Z₁,D.Z₂,
    D.measurable₁,D.measurable₂,D.support₁,D.support₂,h1,h2,D.zero₁,D.zero₂,D.bounds⟩

end
end Falconer
