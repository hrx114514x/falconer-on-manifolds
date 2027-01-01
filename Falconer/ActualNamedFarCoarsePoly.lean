import Falconer.ActualNamedFarCoarse
import Falconer.ActualNamedFarRawPoly

open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- A coarse quadruple's actual source and target internal pair
measures, on the same original class measure. -/
def actualNamedFarCoarseSource (ρ : Measure E) (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (h : ℝ) (X : Set E) (z : FarCoarseQuad d) : Measure (E×E) :=
  (ρ.restrict (nearShellCell b o h X z.1.1)).prod
    (ρ.restrict (nearShellCell b o h X z.2.1))

def actualNamedFarCoarseTarget (ρ : Measure E) (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (h : ℝ) (Y : Set E) (z : FarCoarseQuad d) : Measure (E×E) :=
  (ρ.restrict (nearShellCell b o h Y z.1.2)).prod
    (ρ.restrict (nearShellCell b o h Y z.2.2))

/-- The exact data on a coarse quadruple. The only remaining analytic
inputs are coefficient bounds and the physical angular support
inclusion; the latter can be proved by ActualNamedFarSupport and
the two-sign stationary support theorem. The D upper bound is the
literal selected named state bound, not an unweighted surrogate. -/
structure ActualNamedFarCoarseData
    (A : ℕ→ℝ) (q a t i : ℕ)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (D : E×E→ℝ) (ρ : Measure E) (Cf M V P c S B₁ B₂ Z : ℝ)
    (k : I→ℕ) (l : J→ℕ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (α β : Measure (E×E)) where
  P₁ : List (Fin d→Bool)
  Q₁ : List (Fin d→Bool)
  P₂ : List (Fin d→Bool)
  Q₂ : List (Fin d→Bool)
  w₁ : SuffixParent b o C P₁×SuffixParent b o C Q₁→DirectionSphere E
  w₂ : SuffixParent b o C P₂×SuffixParent b o C Q₂→DirectionSphere E
  test₁ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₁ N)
      (suffixParentLeaf b o C Q₁ N) w₁)
  test₂ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₂ N)
      (suffixParentLeaf b o C Q₂ N) w₂)
  Z₁ : Set (E×E)
  Z₂ : Set (E×E)
  measurable₁ : MeasurableSet Z₁
  measurable₂ : MeasurableSet Z₂
  support₁ : Z₁⊆actualNamedFarTestSet (N:=N) A q a t i b o C P₁ Q₁ F w₁
  support₂ : Z₂⊆actualNamedFarTestSet (N:=N) A q a t i b o C P₂ Q₂ F w₂
  state₁ : suffixNamedD (N:=N) A q a t i b o C P₁ Q₁ F w₁ D ρ Cf M≤Z
  state₂ : suffixNamedD (N:=N) A q a t i b o C P₂ Q₂ F w₂ D ρ Cf M≤Z
  zero₁ : ∀ x∉Z₁,∀ j,a₁ x j=0
  zero₂ : ∀ y∉Z₂,∀ j,a₂ y j=0
  bounds : ∀ᵐ p ∂(α.restrict Z₁).prod (β.restrict Z₂),
      c/P≤D p.1 ∧ c/P≤D p.2 ∧ S^2≤V*D p.1 ∧ S^2≤V*D p.2 ∧
        (∀ i,‖a₁ p.1 i‖≤B₁*S^(k i+k i)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(l j+l j))

/-- All actual coarse quadruples in a close-distance band are paid
by the same named D state maximum. The two free occupied-cell counts
and fixed partner degree are the entire combinatorial cost. -/
theorem actualNamedFarCoarse_stationary_bound
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀
      (A : ℕ→ℝ) (q a t i : ℕ)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (F : FullAnchorTests (SuffixAnchorIndex d) E)
      (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
      (Cf M V P c S B₁ B₂ Z : ℝ) (hM : 0<M) (hV : 0<V)
      (hP : 0<P) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (hwidth : V⁻¹≤Cf*(2:ℝ)^(-(t:ℝ)))
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (o₁ o₂ : E) (h L : ℝ) (hh : 0<h) (Kdeg : ℕ) (hL : 0≤L) (hKdeg : L+2*(d:ℝ)≤Kdeg)
      (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
      (c₁ c₂ : Finset (Fin d→ℤ)) (hc₁ : ∀ x∈X,nearShellAddress b o₁ h x∈c₁)
      (hc₂ : ∀ y∈Y,nearShellAddress b o₂ h y∈c₂)
      (data : ∀ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y c₁ c₂,
        ActualNamedFarCoarseData (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
          (actualNamedFarCoarseSource ρ b o₁ h X z) (actualNamedFarCoarseTarget ρ b o₂ h Y z)),
      (∫⁻ p in ((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h,
        ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂(ρ.prod ρ).prod (ρ.prod ρ)) ≤
        (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
        (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z) := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_polynomial_raw_energy (E:=E) (d:=d) (N:=N) n k l
  refine ⟨K,hK,?_⟩
  intro A q a t i b o C F D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth
    s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg X Y hX hY c₁ c₂ hc₁ hc₂ data
  apply actualNamedFarCoarseQuads_lintegral_bound b o₁ o₂ hh L Kdeg hL hKdeg X Y hX hY c₁ c₂ hc₁ hc₂ ρ ρ
  intro z hz
  let α := actualNamedFarCoarseSource ρ b o₁ h X z
  let β := actualNamedFarCoarseTarget ρ b o₂ h Y z
  haveI : IsFiniteMeasure α := by dsimp [α,actualNamedFarCoarseSource]; infer_instance
  haveI : IsFiniteMeasure β := by dsimp [β,actualNamedFarCoarseTarget]; infer_instance
  have hα : α≤ρ.prod ρ := finite_measure_prod_monotone Measure.restrict_le_self Measure.restrict_le_self
  have hβ : β≤ρ.prod ρ := finite_measure_prod_monotone Measure.restrict_le_self Measure.restrict_le_self
  have hdata := data z hz
  have h := HK A q a t i b o C hdata.P₁ hdata.Q₁ hdata.P₂ hdata.Q₂ F hdata.w₁ hdata.w₂ D hD ρ
    Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth hdata.test₁ hdata.test₂ α β hα hβ
    hdata.Z₁ hdata.Z₂ hdata.measurable₁ hdata.measurable₂ hdata.support₁ hdata.support₂
    hdata.state₁ hdata.state₂ s₁ s₂ a₁ a₂ hs₁ hs₂ hdata.zero₁ hdata.zero₂ hdata.bounds
  dsimp [α,β,actualNamedFarCoarseSource,actualNamedFarCoarseTarget] at h
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict] at h
  exact h

end
end Falconer
