import Falconer.ActualNamedDNormalization
import Falconer.ActualFarPolynomialEnergyAE

open Set MeasureTheory
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical TranslatedBinCollision
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- The embedded, original ambient pair relation underlying precisely
the named positive D state. -/
def actualNamedFarTestSet (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E) : Set (E×E) :=
  (Prod.map ((↑):SuffixParent b o C P→E) ((↑):SuffixParent b o C Q→E)) ''
    actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
      (suffixParentLeaf b o C Q N) w

theorem actualNamedFarTestSet_measurable
    (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (hG : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
      (suffixParentLeaf b o C Q N) w)) :
    MeasurableSet (actualNamedFarTestSet (N:=N) A q a t i b o C P Q F w) := by
  unfold actualNamedFarTestSet
  exact ((MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable b o (C.descend P))).prodMap
    (MeasurableEmbedding.subtype_coe (suffixPhysicalCube_measurable b o (C.descend Q)))).measurableSet_image.mpr hG

/-- A restriction to any true subset of the accepted original pair
set costs only the collision of the same named D, at its literal
model mass and dyadic width. This includes arbitrary angular-support
deletion and arbitrary further original cell restrictions. -/
theorem actualNamedFar_collision_le
    (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
    (Cf M V : ℝ) (hM : 0<M) (hV : 0<V)
    (hwidth : V⁻¹ ≤ Cf*(2:ℝ)^(-(t:ℝ)))
    (hG : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
      (suffixParentLeaf b o C Q N) w))
    (Z : Set (E×E)) (hZ : Z⊆actualNamedFarTestSet (N:=N) A q a t i b o C P Q F w) :
    let α := (ρ.prod ρ).restrict Z
    (α.prod α) (Prod.map D D ⁻¹' collision V⁻¹ 1 0) ≤
      ENNReal.ofReal (M^4*((2:ℝ)^(t-a))⁻¹*
        suffixNamedD (N:=N) A q a t i b o C P Q F w D ρ Cf M) := by
  dsimp only
  let α := (ρ.prod ρ).restrict Z
  let β := (ρ.prod ρ).restrict (actualNamedFarTestSet (N:=N) A q a t i b o C P Q F w)
  let law := β.map D
  have hαβ : α ≤ β := Measure.restrict_mono_set _ hZ
  have hprod := finite_measure_prod_monotone hαβ hαβ
  have hsub : collision V⁻¹ 1 0 ⊆ collision ((2:ℝ)^(-(t:ℝ))) Cf 0 := by
    intro p hp
    change |p.1-p.2-0| ≤ Cf*(2:ℝ)^(-(t:ℝ))
    change |p.1-p.2-0| ≤ 1*V⁻¹ at hp
    simp only [one_mul] at hp
    exact hp.trans hwidth
  have hfinite : law.prod law (collision ((2:ℝ)^(-(t:ℝ))) Cf 0) ≠ ⊤ := measure_ne_top _ _
  have hn := suffixNamedD_ambient_collision (N:=N) A q a t i b o C P Q F w D hD ρ Cf M hM hG
  change (law.prod law (collision ((2:ℝ)^(-(t:ℝ))) Cf 0)).toReal = _ at hn
  calc
    _ ≤ (β.prod β) (Prod.map D D ⁻¹' collision V⁻¹ 1 0) := hprod _
    _ ≤ (β.prod β) (Prod.map D D ⁻¹' collision ((2:ℝ)^(-(t:ℝ))) Cf 0) :=
      measure_mono (preimage_mono hsub)
    _ = (law.prod law) (collision ((2:ℝ)^(-(t:ℝ))) Cf 0) := by
      unfold law
      rw [Measure.map_prod_map _ _ hD hD,Measure.map_apply (hD.prodMap hD) (measurableSet_collision ..)]
    _ = _ := by rw [← hn,ENNReal.ofReal_toReal hfinite]

/-- The literal normalized far stationary radial polynomial on one
accepted source pair and one accepted target pair. -/
def actualNamedFarRadialPoly {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) (V : ℝ) (D : E×E→ℝ)
    (s₁ : I→ℝ) (s₂ : J→ℝ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (p : (E×E)×(E×E)) : ℂ :=
  ∫ t in (1/4:ℝ)..4, (graphShellBump t:ℂ) *
    (∑ i, farStationaryTerm n (k i) V (D p.1) (s₁ i) t (a₁ p.1 i)) *
    (∑ j, farStationaryTerm n (l j) V (D p.2) (s₂ j) t (a₂ p.2 j))

/-- If the actual angular coefficients vanish outside their original
accepted pair sets, the radial polynomial integral restricts exactly.
No bound by an unrestricted distance law is introduced. -/
theorem actualNamedFar_poly_restrict {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) (V : ℝ) (D : E×E→ℝ)
    (s₁ : I→ℝ) (s₂ : J→ℝ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (μ ν : Measure (E×E)) [SFinite μ] [SFinite ν] (Z₁ Z₂ : Set (E×E))
    (hZ₁ : MeasurableSet Z₁) (hZ₂ : MeasurableSet Z₂)
    (ha₁ : ∀ x∉Z₁, ∀ i, a₁ x i=0)
    (ha₂ : ∀ y∉Z₂, ∀ j, a₂ y j=0) :
    (∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂μ.prod ν) =
    ∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ
      ∂(μ.restrict Z₁).prod (ν.restrict Z₂) := by
  rw [Measure.prod_restrict,← lintegral_indicator (hZ₁.prod hZ₂)]
  apply lintegral_congr
  intro p
  by_cases h : p∈Z₁×ˢZ₂
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_not_mem h]
    have hn : p.1∉Z₁ ∨ p.2∉Z₂ := by simpa only [mem_prod,not_and_or] using h
    rcases hn with h₁|h₂
    · simp [actualNamedFarRadialPoly,ha₁ p.1 h₁,farStationaryTerm]
    · simp [actualNamedFarRadialPoly,ha₂ p.2 h₂,farStationaryTerm]

theorem actualNamedFar_collision_le_of_measure
    (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (w : SuffixParent b o C P×SuffixParent b o C Q→DirectionSphere E)
    (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
    (Cf M V : ℝ) (hM : 0<M) (hV : 0<V)
    (hwidth : V⁻¹ ≤ Cf*(2:ℝ)^(-(t:ℝ)))
    (hG : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P N)
      (suffixParentLeaf b o C Q N) w))
    (α : Measure (E×E)) [IsFiniteMeasure α]
    (hα : α ≤ (ρ.prod ρ).restrict (actualNamedFarTestSet (N:=N) A q a t i b o C P Q F w)) :
    (α.prod α) (Prod.map D D ⁻¹' collision V⁻¹ 1 0) ≤
      ENNReal.ofReal (M^4*((2:ℝ)^(t-a))⁻¹*
        suffixNamedD (N:=N) A q a t i b o C P Q F w D ρ Cf M) := by
  exact ((finite_measure_prod_monotone hα hα) _).trans
    (actualNamedFar_collision_le A q a t i b o C P Q F w D hD ρ Cf M V hM hV hwidth hG _ Subset.rfl)

end
end Falconer
