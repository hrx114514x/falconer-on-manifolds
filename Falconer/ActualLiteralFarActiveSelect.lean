import Falconer.ActualLiteralNamedFarCoarseAE

open Set Metric MeasureTheory Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}
  {I J : Type} [Fintype I] [Fintype J]

/-- Actual stationary-active coarse quadruples are precisely those
whose accepted product pair law is not zero. For an inactive entry
the full original polynomial integral vanishes. No diagonal dummy
child or inadmissible D energy is used. -/
theorem actualLiteralNamedFar_select_active
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (a b v i n : ℕ) (P Q : List (Fin d→Bool))
    (o₁ o₂ : E) (h : ℝ) (K : Finset (FarCoarseQuad d))
    (R P₀ c S B₁ B₂ : ℝ) (ord₁ : I→ℕ) (ord₂ : J→ℕ)
    (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (data : ∀ z∈K, ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q R P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂
      (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h (SuffixParent ctx.basis ctx.origin ctx.cube P) z)
      (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h (SuffixParent ctx.basis ctx.origin ctx.cube Q) z))
    (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
    (hgood : ∀ z (hz:z∈K), let D := data z hz
      ((actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h (SuffixParent ctx.basis ctx.origin ctx.cube P) z).restrict D.Z₁).prod
      ((actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h (SuffixParent ctx.basis ctx.origin ctx.cube Q) z).restrict D.Z₂)≠0→
      good D.P₁ D.Q₁ ∧ good D.P₂ D.Q₂) :
    ∃ Z≥(0:ℝ),
      (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool), P'.length=b ∧ Q'.length=b ∧
        ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
        good P' Q' ∧ Z=ctx.positiveEnergy b v (i+1) P' Q') ∧
      ∀ z (hz:z∈K),
        let α := actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h
          (SuffixParent ctx.basis ctx.origin ctx.cube P) z
        let β := actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h
          (SuffixParent ctx.basis ctx.origin ctx.cube Q) z
        (∫⁻ p,‖actualNamedFarRadialPoly n ord₁ ord₂ R ctx.distance s₁ s₂ a₁ a₂ p‖ₑ ∂α.prod β)=0 ∨
          Nonempty (ActualNamedFarCoarseDataAE (N:=N)
            ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube ctx.tests ctx.distance ctx.measure ctx.cutoff
            (ctx.mass b) R P₀ c S B₁ B₂ Z ord₁ ord₂ a₁ a₂ α β) := by
  let α := fun z=>actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h (SuffixParent ctx.basis ctx.origin ctx.cube P) z
  let β := fun z=>actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h (SuffixParent ctx.basis ctx.origin ctx.cube Q) z
  let Active := fun z:K=>((α z.val).restrict (data z.val z.property).Z₁).prod ((β z.val).restrict (data z.val z.property).Z₂)≠0
  let A := K.attach.filter Active
  let candidates : Finset (List (Fin d→Bool)×List (Fin d→Bool)) :=
    A.biUnion fun z=>{((data z.val z.property).P₁,(data z.val z.property).Q₁),
      ((data z.val z.property).P₂,(data z.val z.property).Q₂)}
  have hmem₁ (z:K) (hz:Active z) : ((data z.val z.property).P₁,(data z.val z.property).Q₁)∈candidates :=
    Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hz⟩,by simp⟩
  have hmem₂ (z:K) (hz:Active z) : ((data z.val z.property).P₂,(data z.val z.property).Q₂)∈candidates :=
    Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hz⟩,by simp⟩
  have hzero (z:K) (hz:¬Active z) :
      (∫⁻ p,‖actualNamedFarRadialPoly n ord₁ ord₂ R ctx.distance s₁ s₂ a₁ a₂ p‖ₑ ∂(α z.val).prod (β z.val))=0 := by
    let D := data z.val z.property
    haveI : IsFiniteMeasure (α z.val) := by dsimp [α,actualNamedFarCoarseSource]; infer_instance
    haveI : IsFiniteMeasure (β z.val) := by dsimp [β,actualNamedFarCoarseTarget]; infer_instance
    rw [actualNamedFar_poly_restrict_ae n ord₁ ord₂ R ctx.distance s₁ s₂ a₁ a₂ (α z.val) (β z.val) D.Z₁ D.Z₂
      D.measurable₁ D.measurable₂ D.zero₁ D.zero₂]
    have H : ((α z.val).restrict D.Z₁).prod ((β z.val).restrict D.Z₂)=0 := Classical.not_not.mp hz
    rw [H,lintegral_zero_measure]
  by_cases hn:candidates.Nonempty
  · let energy := fun p:List (Fin d→Bool)×List (Fin d→Bool)=>ctx.positiveEnergy b v (i+1) p.1 p.2
    obtain ⟨p,hp,hmax⟩ := candidates.exists_max_image energy hn
    have hE : 0≤energy p := ctx.energy_nonneg (.positive b v (i+1) p.1 p.2)
    have hprops : p.1.length=b ∧ p.2.length=b ∧
      ((p.1.take a=P ∧ p.2.take a=P) ∨ (p.1.take a=Q ∧ p.2.take a=Q)) ∧ good p.1 p.2 := by
      obtain ⟨z,hz,hp'⟩ := Finset.mem_biUnion.mp hp
      have hact : Active z := (Finset.mem_filter.mp hz).2
      have H := (data z.val z.property).lengths
      have H' := (data z.val z.property).prefixes
      have HG := hgood z.val z.property hact
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp'
      rcases hp' with rfl|rfl
      · exact ⟨H.1,H.2.1,Or.inl ⟨H'.1,H'.2.1⟩,HG.1⟩
      · exact ⟨H.2.2.1,H.2.2.2,Or.inr ⟨H'.2.2.1,H'.2.2.2⟩,HG.2⟩
    refine ⟨energy p,hE,Or.inr ⟨p.1,p.2,hprops.1,hprops.2.1,hprops.2.2.1,hprops.2.2.2,rfl⟩,?_⟩
    intro z hz
    dsimp only
    let z' : K:=⟨z,hz⟩
    by_cases hact:Active z'
    · right
      let D := data z hz
      have h1 := hmax (D.P₁,D.Q₁) (hmem₁ z' hact)
      have h2 := hmax (D.P₂,D.Q₂) (hmem₂ z' hact)
      exact ⟨D.P₁,D.Q₁,D.P₂,D.Q₂,ctx.directionOn D.P₁ D.Q₁,ctx.directionOn D.P₂ D.Q₂,
        D.test₁,D.test₂,D.Z₁,D.Z₂,D.measurable₁,D.measurable₂,D.support₁,D.support₂,h1,h2,D.zero₁,D.zero₂,D.bounds⟩
    · exact Or.inl (hzero z' hact)
  · refine ⟨0,le_rfl,Or.inl rfl,?_⟩
    intro z hz
    dsimp only
    exact Or.inl (hzero ⟨z,hz⟩ (fun h=>hn ⟨_,hmem₁ ⟨z,hz⟩ h⟩))

end
end Falconer
