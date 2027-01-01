import Falconer.ActualLiteralNamedFullFar

open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Stationary coefficient zeros are required only on each original
coarse pair law, not on all of the ambient pair space. This corrects
the overstrong global-zero interface when shared coefficients are
used across different original coarse child rectangles. -/
theorem actualNamedFar_poly_restrict_ae {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) (V : ℝ) (D : E×E→ℝ)
    (s₁ : I→ℝ) (s₂ : J→ℝ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (μ ν : Measure (E×E)) [SFinite μ] [SFinite ν] (Z₁ Z₂ : Set (E×E))
    (hZ₁ : MeasurableSet Z₁) (hZ₂ : MeasurableSet Z₂)
    (ha₁ : ∀ᵐ x ∂μ, x∉Z₁→∀ i,a₁ x i=0)
    (ha₂ : ∀ᵐ y ∂ν, y∉Z₂→∀ j,a₂ y j=0) :
    (∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂μ.prod ν) =
    ∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ
      ∂(μ.restrict Z₁).prod (ν.restrict Z₂) := by
  rw [Measure.prod_restrict,←lintegral_indicator (hZ₁.prod hZ₂)]
  apply lintegral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae ha₁,
    (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae ha₂] with p hp₁ hp₂
  by_cases h : p∈Z₁×ˢZ₂
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_not_mem h]
    have hn : p.1∉Z₁ ∨ p.2∉Z₂ := by simpa only [mem_prod,not_and_or] using h
    rcases hn with h₁|h₂
    · simp [actualNamedFarRadialPoly,hp₁ h₁,farStationaryTerm]
    · simp [actualNamedFarRadialPoly,hp₂ h₂,farStationaryTerm]
end
end Falconer

open Set MeasureTheory
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ}

/-- Pay the actual original raw pair laws, inserting the exact support
restriction only because the actual stationary coefficients vanish
outside the accepted named relations. -/
theorem actualNamedFar_polynomial_raw_energy_ae
    {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀
      (A : ℕ→ℝ) (q a t i : ℕ)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (P₁ Q₁ P₂ Q₂ : List (Fin d→Bool)) (F : FullAnchorTests (SuffixAnchorIndex d) E)
      (w₁ : SuffixParent b o C P₁×SuffixParent b o C Q₁→DirectionSphere E)
      (w₂ : SuffixParent b o C P₂×SuffixParent b o C Q₂→DirectionSphere E)
      (D : E×E→ℝ) (hD : Measurable D) (ρ : Measure E) [IsFiniteMeasure ρ]
      (Cf M V P c S B₁ B₂ Z : ℝ) (hM : 0<M) (hV : 0<V)
      (hP : 0<P) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (hwidth : V⁻¹≤Cf*(2:ℝ)^(-(t:ℝ)))
      (hG₁ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₁ N)
        (suffixParentLeaf b o C Q₁ N) w₁))
      (hG₂ : MeasurableSet (actualSuffixTestRelation A q a t i F (suffixParentLeaf b o C P₂ N)
        (suffixParentLeaf b o C Q₂ N) w₂))
      (α β : Measure (E×E)) [IsFiniteMeasure α] [IsFiniteMeasure β]
      (hα : α ≤ ρ.prod ρ) (hβ : β ≤ ρ.prod ρ)
      (Z₁ Z₂ : Set (E×E)) (hZ₁m : MeasurableSet Z₁) (hZ₂m : MeasurableSet Z₂)
      (hZ₁s : Z₁⊆actualNamedFarTestSet (N:=N) A q a t i b o C P₁ Q₁ F w₁)
      (hZ₂s : Z₂⊆actualNamedFarTestSet (N:=N) A q a t i b o C P₂ Q₂ F w₂)
      (hZ₁ : suffixNamedD (N:=N) A q a t i b o C P₁ Q₁ F w₁ D ρ Cf M≤Z)
      (hZ₂ : suffixNamedD (N:=N) A q a t i b o C P₂ Q₂ F w₂ D ρ Cf M≤Z)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (hz₁ : ∀ᵐ x ∂α,x∉Z₁→∀ j,a₁ x j=0) (hz₂ : ∀ᵐ y ∂β,y∉Z₂→∀ j,a₂ y j=0)
      (ha : ∀ᵐ p ∂(α.restrict Z₁).prod (β.restrict Z₂), c/P≤D p.1 ∧ c/P≤D p.2 ∧ S^2≤V*D p.1 ∧ S^2≤V*D p.2 ∧
        (∀ i,‖a₁ p.1 i‖≤B₁*S^(k i+k i)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(l j+l j))),
      (∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂α.prod β) ≤
        ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_polynomial_energy (E:=E) (d:=d) (N:=N) n k l
  refine ⟨K,hK,?_⟩
  intro A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ α β _ _ hα hβ Z₁ Z₂ hZ₁m hZ₂m hZ₁s hZ₂s hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ hz₁ hz₂ ha
  rw [actualNamedFar_poly_restrict_ae n k l V D s₁ s₂ a₁ a₂ α β Z₁ Z₂ hZ₁m hZ₂m hz₁ hz₂]
  exact HK A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ (α.restrict Z₁) (β.restrict Z₂)
    (Measure.restrict_mono hZ₁s hα) (Measure.restrict_mono hZ₂s hβ)
    hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ ha

end
end Falconer
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- The exact data on a coarse quadruple. The only remaining analytic
inputs are coefficient bounds and the physical angular support
inclusion; the latter can be proved by ActualNamedFarSupport and
the two-sign stationary support theorem. The D upper bound is the
literal selected named state bound, not an unweighted surrogate. -/
structure ActualNamedFarCoarseDataAE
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
  zero₁ : ∀ᵐ x ∂α,x∉Z₁→∀ j,a₁ x j=0
  zero₂ : ∀ᵐ y ∂β,y∉Z₂→∀ j,a₂ y j=0
  bounds : ∀ᵐ p ∂(α.restrict Z₁).prod (β.restrict Z₂),
      c/P≤D p.1 ∧ c/P≤D p.2 ∧ S^2≤V*D p.1 ∧ S^2≤V*D p.2 ∧
        (∀ i,‖a₁ p.1 i‖≤B₁*S^(k i+k i)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(l j+l j))

/-- All actual coarse quadruples in a close-distance band are paid
by the same named D state maximum. The two free occupied-cell counts
and fixed partner degree are the entire combinatorial cost. -/
theorem actualNamedFarCoarse_stationary_bound_ae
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
        ActualNamedFarCoarseDataAE (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
          (actualNamedFarCoarseSource ρ b o₁ h X z) (actualNamedFarCoarseTarget ρ b o₂ h Y z)),
      (∫⁻ p in ((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h,
        ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂(ρ.prod ρ).prod (ρ.prod ρ)) ≤
        (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
        (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z) := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_polynomial_raw_energy_ae (E:=E) (d:=d) (N:=N) n k l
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
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- One genuine retained far band of the original internal kernel,
with the actual stationary polynomial estimate and explicit direct
angular remainder. All coarse grouping, raw product-law restriction,
and named-D normalization are discharged within this theorem.
The only analytic inputs here are the actual retained coefficient
data and the two pointwise physical angular error estimates. -/
theorem actualNamedFar_retained_band_bound_ae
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
      (Φ₁ Φ₂ : E×E→ℝ) (b₁ b₂ : E×E→ℂ)
      (hΦ₁ : Measurable Φ₁) (hΦ₂ : Measurable Φ₂) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
      (hb₁B : ∀ x (w : DirectionSphere E), ‖b₁ (x,w)‖≤1)
      (hb₂B : ∀ x (w : DirectionSphere E), ‖b₂ (x,w)‖≤1)
      (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂]
      (o₁ o₂ : E) (h L : ℝ) (hh : 0<h) (Kdeg : ℕ) (hL : 0≤L) (hKdeg : L+2*(d:ℝ)≤Kdeg)
      (X Y : Set E) (hX : MeasurableSet X) (hY : MeasurableSet Y)
      (c₁ c₂ : Finset (Fin d→ℤ)) (hc₁ : ∀ x∈X,nearShellAddress b o₁ h x∈c₁)
      (hc₂ : ∀ y∈Y,nearShellAddress b o₂ h y∈c₂)
      (data : ∀ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y c₁ c₂,
        ActualNamedFarCoarseDataAE (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
          (actualNamedFarCoarseSource ρ b o₁ h X z) (actualNamedFarCoarseTarget ρ b o₂ h Y z))
      (W : Set ((E×E)×(E×E))) (hW : MeasurableSet W)
      (hsub : W⊆((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h)
      (E₁ E₂ : ℝ) (hE₁ : 0≤E₁)
      (hDpos : ∀ p∈W,0<D p.1 ∧ 0<D p.2)
      (ha₁ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4, ‖shellOriginalInternalAngular Φ₁ b₁ V t α₁ p.1 -
        ∑ i, farStationaryTerm n (k i) V (D p.1) (s₁ i) t (a₁ p.1 i)‖≤E₁)
      (ha₂ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4, ‖shellOriginalInternalAngular Φ₂ b₂ V t α₂ p.2 -
        ∑ j, farStationaryTerm n (l j) V (D p.2) (s₂ j) t (a₂ p.2 j)‖≤E₂),
      (∫⁻ p in W, ‖shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ V α₁ α₂ p‖ₑ ∂(ρ.prod ρ).prod (ρ.prod ρ)) ≤
        (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
        (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z)
        + ENNReal.ofReal ((15/4)*(E₁*α₂.real univ+(α₁.real univ+E₁)*E₂)) *
          ((ρ.prod ρ).prod (ρ.prod ρ)) W := by
  obtain ⟨K,hK,HK⟩ := actualNamedFarCoarse_stationary_bound_ae (E:=E) (d:=d) (N:=N) n k l
  refine ⟨K,hK,?_⟩
  intro A q a t i b o C F D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth
    s₁ s₂ a₁ a₂ hs₁ hs₂ Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hb₁B hb₂B α₁ α₂ _ _
    o₁ o₂ h L hh Kdeg hL hKdeg X Y hX hY c₁ c₂ hc₁ hc₂ data W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂
  let μ := (ρ.prod ρ).prod (ρ.prod ρ)
  let Poly := actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂
  let Ker := shellOriginalInternalKernel Φ₁ Φ₂ b₁ b₂ V α₁ α₂
  let Err := ENNReal.ofReal ((15/4)*(E₁*α₂.real univ+(α₁.real univ+E₁)*E₂))
  have hbound : ∀ᵐ p ∂μ.restrict W, ‖Ker p‖ₑ≤‖Poly p‖ₑ+Err := by
    filter_upwards [ae_restrict_mem hW (μ:=μ)] with p hp
    have H := shellOriginalInternalKernel_stationary_bound n k l V D s₁ s₂ a₁ a₂
      Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ α₁ α₂ p E₁ E₂ hE₁ hV
      (hDpos p hp).1 (hDpos p hp).2 hb₁B hb₂B (ha₁ p hp) (ha₂ p hp)
    rw [← ofReal_norm_eq_enorm,← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_le_ofReal H).trans ENNReal.ofReal_add_le
  have hpoly := HK A q a t i b o C F D hD ρ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth
    s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg X Y hX hY c₁ c₂ hc₁ hc₂ data
  calc
    _ ≤ ∫⁻ p in W,‖Poly p‖ₑ+Err ∂μ := lintegral_mono_ae hbound
    _ = (∫⁻ p in W,‖Poly p‖ₑ ∂μ) + Err*μ W := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := add_le_add_right ((lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl).trans hpoly) _

end
end Falconer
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
structure ActualLiteralFarCoarseEvidenceAE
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
  zero₁ : ∀ᵐ x ∂α,x∉Z₁→∀ j,a₁ x j=0
  zero₂ : ∀ᵐ y ∂β,y∉Z₂→∀ j,a₂ y j=0
  bounds : ∀ᵐ p ∂(α.restrict Z₁).prod (β.restrict Z₂),
      c/P₀≤ctx.distance p.1 ∧ c/P₀≤ctx.distance p.2 ∧ S^2≤V*ctx.distance p.1 ∧ S^2≤V*ctx.distance p.2 ∧
        (∀ j,‖a₁ p.1 j‖≤B₁*S^(ord₁ j+ord₁ j)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(ord₂ j+ord₂ j))

/-- Select a genuine original far child directly from the actual
local evidence, before any assumed positive D bound. The selected
literal D energy pays every coarse quadruple. -/
theorem actualLiteralNamedFar_select_evidence_ae
    (ctx : ActualLiteralNamedContext E d N)
    {a₀ t₀ a v i b : ℕ} (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀)
    (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v) (hab : a<b) (hbv : b<v)
    (o₁ o₂ : E) (h : ℝ) (K : Finset (FarCoarseQuad d)) (hK : K.Nonempty)
    (V P₀ c S B₁ B₂ : ℝ) (ord₁ : I→ℕ) (ord₂ : J→ℕ)
    (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
    (data : ∀ z∈K, ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂
      (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h (SuffixParent ctx.basis ctx.origin ctx.cube P) z)
      (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h (SuffixParent ctx.basis ctx.origin ctx.cube Q) z)) :
    ∃ P' Q' : List (Fin d→Bool),
      ActualLiteralNamedState.valid (.positive b v (i+1) P' Q' : ActualLiteralNamedState E d) ∧
      ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
      ActualNamedStep ctx.profile ctx.q ctx.s N
        (ActualLiteralNamedState.frame (.angular a₀ t₀ a v i P Q m₁ m₂ : ActualLiteralNamedState E d))
        (ActualLiteralNamedState.frame (.positive b v (i+1) P' Q' : ActualLiteralNamedState E d)) .far ∧
      (∀ z (hz : z∈K), Nonempty (ActualNamedFarCoarseDataAE (N:=N)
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
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
variable {E V' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Actual retained lifted far band, on the original class product
and original phase. Its selected child exits the lifted angular
episode and is a genuine same-context positive D state. -/
theorem actualLiteralLiftedFar_retained_transfer_ae
    (n : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀
      (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      (a₀ t₀ a v i b : ℕ) (P Q : List (Fin d→Bool)) (u₁ u₂ : ActualLiteralLiftedEndpoint E V')
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀)
      (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (hab : a<b) (hbv : b<v)
      (hM : 0<ctx.mass b) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (c S B₁ B₂ : ℝ) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (o₁ o₂ : E) (h L : ℝ) (hh : 0<h) (Kdeg : ℕ) (hL : 0≤L) (hKdeg : L+2*(d:ℝ)≤Kdeg)
      (c₁ c₂ : Finset (Fin d→ℤ))
      (hc₁ : ∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P,
        nearShellAddress ctx.basis o₁ h x∈c₁)
      (hc₂ : ∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,
        nearShellAddress ctx.basis o₂ h y∈c₂)
      (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂],
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let V := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let Kq := actualNamedFarCoarseQuads ctx.basis o₁ o₂ h L X Y c₁ c₂
      ∀ (hn : Kq.Nonempty)
      (data : ∀ z∈Kq, ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂
        (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h X z)
        (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h Y z))
      (W : Set ((E×E)×(E×E))) (hW : MeasurableSet W)
      (hsub : W⊆((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h)
      (E₁ E₂ : ℝ) (hE₁ : 0≤E₁)
      (hDpos : ∀ p∈W,0<ctx.distance p.1 ∧ 0<ctx.distance p.2)
      (ha₁ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₁.symbol ctx a₀ t₀ a i) V t α₁ p.1 -
          ∑ j, farStationaryTerm n (ord₁ j) V (ctx.distance p.1) (s₁ j) t (a₁ p.1 j)‖≤E₁)
      (ha₂ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₂.symbol ctx a₀ t₀ a i) V t α₂ p.2 -
          ∑ j, farStationaryTerm n (ord₂ j) V (ctx.distance p.2) (s₂ j) t (a₂ p.2 j)‖≤E₂),
      ∃ P' Q' : List (Fin d→Bool),
        ActualLiteralFullState.valid (.raw (.positive b v (i+1) P' Q') : ActualLiteralFullState E V' d) ∧
        ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
        ActualNamedStep ctx.profile ctx.q ctx.s N
          (ActualLiteralFullState.frame (.lifted a₀ t₀ a v i P Q u₁ u₂ : ActualLiteralFullState E V' d))
          (ActualLiteralFullState.frame (.raw (.positive b v (i+1) P' Q') : ActualLiteralFullState E V' d)) .far ∧
        (∫⁻ p in W, ‖shellOriginalInternalKernel ctx.phase ctx.phase
          (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
          V α₁ α₂ p‖ₑ ∂(ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) ≤
          (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
          (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P₀)^(-(n:ℝ)))*
            ((ctx.mass b)^4*((2:ℝ)^(v-b))⁻¹))*
              ENNReal.ofReal (ctx.fullEnergy (.raw (.positive b v (i+1) P' Q') : ActualLiteralFullState E V' d))) +
          ENNReal.ofReal ((15/4)*(E₁*α₂.real univ+(α₁.real univ+E₁)*E₂))*
            ((ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) W := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_retained_band_bound_ae (E:=E) (d:=d) (N:=N) n ord₁ ord₂
  refine ⟨K,hK,?_⟩
  intro ctx _ a₀ t₀ a v i b P Q u₁ u₂ hwidth hv ha₀ hvt hslack hsplit hab hbv hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂
    c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg c₁ c₂ hc₁ hc₂ α₁ α₂ _ _
  dsimp only
  intro hn data W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let V := (2:ℝ)^v
  let P₀ := (2:ℝ)^b
  have hwide : V⁻¹≤ctx.cutoff*(2:ℝ)^(-(v:ℝ)) := by
    dsimp [V]
    rw [← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    exact le_mul_of_one_le_left (by positivity) hCf
  obtain ⟨P',Q',hvalid,hpre,hframe,hdata⟩ :=
    actualLiteralNamedFar_select_evidence_ae ctx P Q u₁.spatial u₂.spatial hwidth hv ha₀ hvt hslack hsplit hab hbv
      o₁ o₂ h _ hn V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂ data
  refine ⟨P',Q',hvalid,hpre,hframe,?_⟩
  exact HK ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube ctx.tests ctx.distance hD ctx.measure
    ctx.cutoff (ctx.mass b) V P₀ c S B₁ B₂ (ctx.fullEnergy (.raw (.positive b v (i+1) P' Q') : ActualLiteralFullState E V' d))
    hM (by dsimp [V]; positivity) (by dsimp [P₀]; positivity) hc hS hB₁ hB₂ hwide
    s₁ s₂ a₁ a₂ hs₁ hs₂ ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
    hΦ hΦ hm₁ hm₂
    hmb₁ hmb₂
    α₁ α₂ o₁ o₂ h L hh Kdeg hL hKdeg X Y
    (suffixPhysicalCube_measurable ctx.basis ctx.origin _) (suffixPhysicalCube_measurable ctx.basis ctx.origin _)
    c₁ c₂ hc₁ hc₂ (fun z hz=>Classical.choice (hdata z hz)) W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂

end
end Falconer
