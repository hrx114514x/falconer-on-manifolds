import Falconer.ActualNamedFarPoly
import Falconer.ActualLiteralFarUnionOption
import Falconer.ActualLiteralFarActiveSelect
import Falconer.ActualLiteralFarQuadsNonempty
import Falconer.ActualLiteralFarActiveGeometry
import Falconer.ActualLiteralNamedFarCoarseCanonical
import Falconer.ActualLiteralNamedFarBandBuild
import Falconer.ActualLiteralFarBandPointwise
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators Interval ContDiff ComplexConjugate InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 1500000
variable {E V V' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {d : ℕ}
theorem actualNamedFar_polynomial_energy_uniformN
    {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ}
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
      (hα : α ≤ (ρ.prod ρ).restrict (actualNamedFarTestSet (N:=N) A q a t i b o C P₁ Q₁ F w₁))
      (hβ : β ≤ (ρ.prod ρ).restrict (actualNamedFarTestSet (N:=N) A q a t i b o C P₂ Q₂ F w₂))
      (hZ₁ : suffixNamedD (N:=N) A q a t i b o C P₁ Q₁ F w₁ D ρ Cf M≤Z)
      (hZ₂ : suffixNamedD (N:=N) A q a t i b o C P₂ Q₂ F w₂ D ρ Cf M≤Z)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ i,s₁ i=1 ∨ s₁ i= -1) (hs₂ : ∀ j,s₂ j=1 ∨ s₂ j= -1)
      (ha : ∀ᵐ p ∂α.prod β, c/P≤D p.1 ∧ c/P≤D p.2 ∧ S^2≤V*D p.1 ∧ S^2≤V*D p.2 ∧
        (∀ i,‖a₁ p.1 i‖≤B₁*S^(k i+k i)) ∧ (∀ j,‖a₂ p.2 j‖≤B₂*S^(l j+l j))),
      (∫⁻ p, ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂α.prod β) ≤
        ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z := by
  obtain ⟨K,hK,HK⟩ := far_stationary_polynomial_energy_ae_uniform n k l
  refine ⟨K,hK,?_⟩
  intro N A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ α β _ _ hα hβ hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ ha
  let Mfac := M^4*((2:ℝ)^(t-a))⁻¹
  have hMfac : 0≤Mfac := by dsimp [Mfac]; positivity
  have hZ : 0≤Z := (suffixNamedD_nonneg (N:=N) A q a t i b o C P₁ Q₁ F w₁ D ρ Cf M).trans hZ₁
  have h₁ := actualNamedFar_collision_le_of_measure A q a t i b o C P₁ Q₁ F w₁ D hD ρ Cf M V hM hV hwidth hG₁ α hα
  have h₂ := actualNamedFar_collision_le_of_measure A q a t i b o C P₂ Q₂ F w₂ D hD ρ Cf M V hM hV hwidth hG₂ β hβ
  have h₁' : (α.prod α) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0) ≤ ENNReal.ofReal (Mfac*Z) :=
    h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hZ₁ hMfac))
  have h₂' : (β.prod β) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0) ≤ ENNReal.ofReal (Mfac*Z) :=
    h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hZ₂ hMfac))
  have H := HK α β D D hD hD s₁ s₂ a₁ a₂ hV hP hc hS hB₁ hB₂ ha hs₁ hs₂
  unfold actualNamedFarRadialPoly
  refine H.trans ?_
  let Cfac := K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))
  have hCfac : 0≤Cfac := by dsimp [Cfac]; positivity
  change ENNReal.ofReal Cfac * _ ≤ ENNReal.ofReal (Cfac*Mfac)*ENNReal.ofReal Z
  have hprod : ((α.prod α) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) *
      ((β.prod β) (Prod.map D D ⁻¹' TranslatedBinCollision.collision V⁻¹ 1 0))^(1/2:ℝ) ≤ ENNReal.ofReal (Mfac*Z) := by
    calc
      _ ≤ (ENNReal.ofReal (Mfac*Z))^(1/2:ℝ)*(ENNReal.ofReal (Mfac*Z))^(1/2:ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow h₁' (by norm_num)) (ENNReal.rpow_le_rpow h₂' (by norm_num))
      _ = _ := by rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ ENNReal.ofReal Cfac*ENNReal.ofReal (Mfac*Z) := mul_le_mul_left' hprod _
    _ = _ := by rw [ENNReal.ofReal_mul hMfac,← mul_assoc,← ENNReal.ofReal_mul hCfac]

theorem actualNamedFar_polynomial_raw_energy_ae_uniformN
    {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ}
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
  obtain ⟨K,hK,HK⟩ := actualNamedFar_polynomial_energy_uniformN (E:=E) (d:=d) n k l
  refine ⟨K,hK,?_⟩
  intro N A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ α β _ _ hα hβ Z₁ Z₂ hZ₁m hZ₂m hZ₁s hZ₂s hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ hz₁ hz₂ ha
  rw [actualNamedFar_poly_restrict_ae n k l V D s₁ s₂ a₁ a₂ α β Z₁ Z₂ hZ₁m hZ₂m hz₁ hz₂]
  exact HK A q a t i b o C P₁ Q₁ P₂ Q₂ F w₁ w₂ D hD ρ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂
    hwidth hG₁ hG₂ (α.restrict Z₁) (β.restrict Z₂)
    (Measure.restrict_mono hZ₁s hα) (Measure.restrict_mono hZ₂s hβ)
    hZ₁ hZ₂ s₁ s₂ a₁ a₂ hs₁ hs₂ ha

variable {I J : Type} [Fintype I] [Fintype J]
theorem actualNamedFarCoarse_stationary_bound_option_uniformN
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ}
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
      (c₁ c₂ : Finset (Fin d→ℤ))
      (data : ∀ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y c₁ c₂,
        (∫⁻ p,‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ
          ∂(actualNamedFarCoarseSource ρ b o₁ h X z).prod (actualNamedFarCoarseTarget ρ b o₂ h Y z))=0 ∨
        Nonempty (ActualNamedFarCoarseDataAE (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
          (actualNamedFarCoarseSource ρ b o₁ h X z) (actualNamedFarCoarseTarget ρ b o₂ h Y z))),
      (∫⁻ p in (⋃ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y c₁ c₂,actualNamedFarFineRect b o₁ o₂ h X Y z),
        ‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ ∂(ρ.prod ρ).prod (ρ.prod ρ)) ≤
        (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
        (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z) := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_polynomial_raw_energy_ae_uniformN (E:=E) (d:=d) n k l
  refine ⟨K,hK,?_⟩
  intro N A q a t i b o C F D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth
    s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg X Y hX hY c₁ c₂ data
  let Q := actualNamedFarCoarseQuads b o₁ o₂ h L X Y c₁ c₂
  let μ := (ρ.prod ρ).prod (ρ.prod ρ)
  let f := fun p=>‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ
  let Lbound := (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P)^(-(n:ℝ)))*(M^4*((2:ℝ)^(t-a))⁻¹))*ENNReal.ofReal Z)
  have hlocal : ∀ z∈Q,(∫⁻ p in actualNamedFarFineRect b o₁ o₂ h X Y z,f p ∂μ)≤Lbound := by
    intro z hz
    let α := actualNamedFarCoarseSource ρ b o₁ h X z
    let β := actualNamedFarCoarseTarget ρ b o₂ h Y z
    haveI : IsFiniteMeasure α := by dsimp [α,actualNamedFarCoarseSource]; infer_instance
    haveI : IsFiniteMeasure β := by dsimp [β,actualNamedFarCoarseTarget]; infer_instance
    have hα : α≤ρ.prod ρ := finite_measure_prod_monotone Measure.restrict_le_self Measure.restrict_le_self
    have hβ : β≤ρ.prod ρ := finite_measure_prod_monotone Measure.restrict_le_self Measure.restrict_le_self
    rcases data z hz with hzero|hdata
    · dsimp [actualNamedFarCoarseSource,actualNamedFarCoarseTarget] at hzero
      rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict] at hzero
      change (∫⁻ p in actualNamedFarFineRect b o₁ o₂ h X Y z, f p ∂μ)=0 at hzero
      rw [hzero]
      exact zero_le _
    · obtain ⟨hdata⟩ := hdata
      have h := HK A q a t i b o C hdata.P₁ hdata.Q₁ hdata.P₂ hdata.Q₂ F hdata.w₁ hdata.w₂ D hD ρ
        Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth hdata.test₁ hdata.test₂ α β hα hβ
        hdata.Z₁ hdata.Z₂ hdata.measurable₁ hdata.measurable₂ hdata.support₁ hdata.support₂
        hdata.state₁ hdata.state₂ s₁ s₂ a₁ a₂ hs₁ hs₂ hdata.zero₁ hdata.zero₂ hdata.bounds
      dsimp [α,β,actualNamedFarCoarseSource,actualNamedFarCoarseTarget] at h
      rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict] at h
      exact h

  change (∫⁻ p in ⋃ z∈Q,actualNamedFarFineRect b o₁ o₂ h X Y z,f p ∂μ)≤_
  rw [lintegral_biUnion_finset (actualNamedFarFineRect_disjoint b o₁ o₂ h X Y Q)
    (fun z _=>actualNamedFarFineRect_measurable b o₁ o₂ hh X Y hX hY z) _]
  calc
    _ ≤ ∑ z∈Q,Lbound := Finset.sum_le_sum hlocal
    _ = (Q.card:ℝ≥0∞)*Lbound := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_right' (by exact_mod_cast actualNamedFarCoarseQuads_card b o₁ o₂ hh L Kdeg hL hKdeg X Y c₁ c₂) _


theorem actualNamedFar_retained_band_bound_option_uniformN
    (n : ℕ) (k : I→ℕ) (l : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ}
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
      (c₁ c₂ : Finset (Fin d→ℤ))
      (data : ∀ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y c₁ c₂,
        (∫⁻ p,‖actualNamedFarRadialPoly n k l V D s₁ s₂ a₁ a₂ p‖ₑ
          ∂(actualNamedFarCoarseSource ρ b o₁ h X z).prod (actualNamedFarCoarseTarget ρ b o₂ h Y z))=0 ∨
        Nonempty (ActualNamedFarCoarseDataAE (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
          (actualNamedFarCoarseSource ρ b o₁ h X z) (actualNamedFarCoarseTarget ρ b o₂ h Y z)))
      (W : Set ((E×E)×(E×E))) (hW : MeasurableSet W)
      (hsub : W⊆⋃ z∈actualNamedFarCoarseQuads b o₁ o₂ h L X Y c₁ c₂,actualNamedFarFineRect b o₁ o₂ h X Y z)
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
  obtain ⟨K,hK,HK⟩ := actualNamedFarCoarse_stationary_bound_option_uniformN (E:=E) (d:=d) n k l
  refine ⟨K,hK,?_⟩
  intro N A q a t i b o C F D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth
    s₁ s₂ a₁ a₂ hs₁ hs₂ Φ₁ Φ₂ b₁ b₂ hΦ₁ hΦ₂ hb₁ hb₂ hb₁B hb₂B α₁ α₂ _ _
    o₁ o₂ h L hh Kdeg hL hKdeg X Y hX hY c₁ c₂ data W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂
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
    s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg X Y hX hY c₁ c₂ data
  calc
    _ ≤ ∫⁻ p in W,‖Poly p‖ₑ+Err ∂μ := lintegral_mono_ae hbound
    _ = (∫⁻ p in W,‖Poly p‖ₑ ∂μ) + Err*μ W := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := add_le_add_right ((lintegral_mono' (Measure.restrict_mono_set _ hsub) le_rfl).trans hpoly) _


theorem actualLiteralLiftedFar_retained_transfer_active_uniformN
    (n : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ}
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
      (α₁ α₂ : Measure (DirectionSphere E)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂],
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let V := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let Kq := actualNamedFarCoarseQuads ctx.basis o₁ o₂ h L X Y c₁ c₂
      ∀ (data : ∀ z∈Kq, ActualLiteralFarCoarseEvidenceAE ctx a b v i P Q V P₀ c S B₁ B₂ ord₁ ord₂ a₁ a₂
        (actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h X z)
        (actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h Y z))
      (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ z (hz:z∈Kq), let D := data z hz
        ((actualNamedFarCoarseSource ctx.measure ctx.basis o₁ h X z).restrict D.Z₁).prod
        ((actualNamedFarCoarseTarget ctx.measure ctx.basis o₂ h Y z).restrict D.Z₂)≠0→
        good D.P₁ D.Q₁ ∧ good D.P₂ D.Q₂)
      (W : Set ((E×E)×(E×E))) (hW : MeasurableSet W)
      (hsub : W⊆⋃ z∈Kq,actualNamedFarFineRect ctx.basis o₁ o₂ h X Y z)
      (E₁ E₂ : ℝ) (hE₁ : 0≤E₁)
      (hDpos : ∀ p∈W,0<ctx.distance p.1 ∧ 0<ctx.distance p.2)
      (ha₁ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₁.symbol ctx a₀ t₀ a i) V t α₁ p.1 -
          ∑ j, farStationaryTerm n (ord₁ j) V (ctx.distance p.1) (s₁ j) t (a₁ p.1 j)‖≤E₁)
      (ha₂ : ∀ p∈W, ∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₂.symbol ctx a₀ t₀ a i) V t α₂ p.2 -
          ∑ j, farStationaryTerm n (ord₂ j) V (ctx.distance p.2) (s₂ j) t (a₂ p.2 j)‖≤E₂),
      ∃ Z≥(0:ℝ),
        (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool),
          P'.length=b ∧ Q'.length=b ∧
          ((P'.take a=P ∧ Q'.take a=P) ∨ (P'.take a=Q ∧ Q'.take a=Q)) ∧
          good P' Q' ∧
          Z=ctx.positiveEnergy b v (i+1) P' Q') ∧
        (∫⁻ p in W, ‖shellOriginalInternalKernel ctx.phase ctx.phase
          (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
          V α₁ α₂ p‖ₑ ∂(ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) ≤
          (↑(c₁.card*c₂.card*(2*Kdeg+1)^(2*d)):ℝ≥0∞)*
          (ENNReal.ofReal (K*(B₁*B₂)*(c^(-(n:ℝ))*(V/P₀)^(-(n:ℝ)))*
            ((ctx.mass b)^4*((2:ℝ)^(v-b))⁻¹))*
              ENNReal.ofReal Z) +
          ENNReal.ofReal ((15/4)*(E₁*α₂.real univ+(α₁.real univ+E₁)*E₂))*
            ((ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)) W := by
  obtain ⟨K,hK,HK⟩ := actualNamedFar_retained_band_bound_option_uniformN (E:=E) (d:=d) n ord₁ ord₂
  refine ⟨K,hK,?_⟩
  intro N ctx _ a₀ t₀ a v i b P Q u₁ u₂ hwidth hv ha₀ hvt hslack hsplit hab hbv hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂
    c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg c₁ c₂ α₁ α₂ _ _
  dsimp only
  intro data good hgood W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let V := (2:ℝ)^v
  let P₀ := (2:ℝ)^b
  have hwide : V⁻¹≤ctx.cutoff*(2:ℝ)^(-(v:ℝ)) := by
    dsimp [V]
    rw [← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    exact le_mul_of_one_le_left (by positivity) hCf
  obtain ⟨Z,hZ0,hZ,hdata⟩ :=
    actualLiteralNamedFar_select_active (E:=E) (d:=d) (N:=N) (I:=I) (J:=J) ctx a b v i n P Q o₁ o₂ h
      (actualNamedFarCoarseQuads ctx.basis o₁ o₂ h L X Y c₁ c₂) V P₀ c S B₁ B₂ ord₁ ord₂ s₁ s₂ a₁ a₂
      (fun z hz => data z hz) good (fun z hz => hgood z hz)
  refine ⟨Z,hZ0,hZ,?_⟩
  exact HK ctx.profile ctx.q b v (i+1) ctx.basis ctx.origin ctx.cube ctx.tests ctx.distance hD ctx.measure
      ctx.cutoff (ctx.mass b) V P₀ c S B₁ B₂ Z
      hM (by dsimp [V]; positivity) (by dsimp [P₀]; positivity) hc hS hB₁ hB₂ hwide
      s₁ s₂ a₁ a₂ hs₁ hs₂ ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i)
      hΦ hΦ hm₁ hm₂
      hmb₁ hmb₂
      α₁ α₂ o₁ o₂ h L hh Kdeg hL hKdeg X Y
      (suffixPhysicalCube_measurable ctx.basis ctx.origin _) (suffixPhysicalCube_measurable ctx.basis ctx.origin _)
      c₁ c₂ hdata W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂

theorem actualLiteralFar_band_class_active_uniformN
    (n : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K≥(0:ℝ),∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      [IsFiniteMeasure ((volume:Measure E).toSphere)]
      (mProf : ℕ→ℝ) (a₀ t₀ a v i j : ℕ)
      (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (haj : a≤j) (hbv : actualFarBandChildDepth a j<v)
      (hN : 0<N) (hd : (n:ℝ)=(d:ℝ)-1)
      (hM : 0<ctx.mass (actualFarBandChildDepth a j)) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (leaves : Finset (FrostmanCube.GridLeaf d N))
      (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
      (c S B₁ B₂ : ℝ) (hc : 0<c) (hS : 1≤S) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ l,s₁ l=1∨s₁ l= -1) (hs₂ : ∀ l,s₂ l=1∨s₂ l= -1)
      (Kdeg : ℕ) (hKdeg : 2/ctx.cube.side+2*(d:ℝ)≤Kdeg)
      (loss₁ loss₂ lossPoly : ℝ) (hpoly : K*(B₁*B₂)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly)
      (E₁ E₂ Ebad : ℝ) (hE₁ : 0≤E₁) (hEbad : 0≤Ebad),
      let b := actualFarBandChildDepth a j
      let R := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let c₁ := actualLiteralOccupiedFloorCodes leaves a b P
      let c₂ := actualLiteralOccupiedFloorCodes leaves a b Q
      let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
      let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
      let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
      let α := (volume:Measure E).toSphere
      let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
      ∀ (hne₁ : c₁.Nonempty) (hne₂ : c₂.Nonempty)
      (hcount₁ : (c₁.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₁))
      (hcount₂ : (c₂.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₂))
      (hTest : ∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
      (hSupport₁ : ∀ x:E×E,(∃ l,a₁ x l≠0)→
        let amp := fun w:E=>u₁.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₁.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hSupport₂ : ∀ x:E×E,(∃ l,a₂ x l≠0)→
        let amp := fun w:E=>u₂.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₂.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hcap₁ : HasCompactSupport u₁.cap) (he₁ : ‖u₁.pole‖=1)
      (ho₁ : ∀ z,⟪u₁.pole,u₁.tangent z⟫_ℝ=0)
      (hax₁ : ∀ t z,u₁.axial (t,z)=t • u₁.pole+u₁.tangent z)
      (hss₁ : tsupport u₁.cap⊆{q | 0<(u₁.axial.symm q).1})
      (hcap₂ : HasCompactSupport u₂.cap) (he₂ : ‖u₂.pole‖=1)
      (ho₂ : ∀ z,⟪u₂.pole,u₂.tangent z⟫_ℝ=0)
      (hax₂ : ∀ t z,u₂.axial (t,z)=t • u₂.pole+u₂.tangent z)
      (hss₂ : tsupport u₂.cap⊆{q | 0<(u₂.axial.symm q).1})
      (hq : 0<ctx.q)
      (hcoef₁ : ∀ x,c/P₀≤ctx.distance x→S^2≤R*ctx.distance x→∀ l,‖a₁ x l‖≤B₁*S^(ord₁ l+ord₁ l))
      (hcoef₂ : ∀ x,c/P₀≤ctx.distance x→S^2≤R*ctx.distance x→∀ l,‖a₂ x l‖≤B₂*S^(ord₂ l+ord₂ l))
      (hfreq : ∀ z∈Bclass∩actualFarComparable ctx.distance,
        c/P₀≤ctx.distance z.1 ∧ c/P₀≤ctx.distance z.2 ∧ S^2≤R*ctx.distance z.1 ∧ S^2≤R*ctx.distance z.2)
      (hpoly₁ : ∀ z∈Bclass∩actualFarComparable ctx.distance,∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₁.symbol ctx a₀ t₀ a i) R t α z.1-
          ∑ l,farStationaryTerm n (ord₁ l) R (ctx.distance z.1) (s₁ l) t (a₁ z.1 l)‖≤E₁)
      (hpoly₂ : ∀ z∈Bclass∩actualFarComparable ctx.distance,∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₂.symbol ctx a₀ t₀ a i) R t α z.2-
          ∑ l,farStationaryTerm n (ord₂ l) R (ctx.distance z.2) (s₂ l) t (a₂ z.2 l)‖≤E₂)
      (hbad : ∀ z∈Bclass\actualFarComparable ctx.distance,
        ‖shellOriginalInternalKernel ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i) R α α z‖≤Ebad),
      ∀ (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ (P' Q' : List (Fin d→Bool)), P'.length=b→Q'.length=b→
        ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q))→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
          p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/P₀≤ctx.distance p)→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b))→ good P' Q'),
      ∃ Z≥(0:ℝ),
        (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool), P'.length=b ∧ Q'.length=b ∧
          ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q)) ∧ good P' Q' ∧ Z=ctx.positiveEnergy b v (i+1) P' Q') ∧
        actualLiteralFarBandKernel ctx a₀ t₀ a v i u₁ u₂ P Q j≤
          actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*ENNReal.ofReal Z+
          (ENNReal.ofReal ((15/4)*(E₁*α.real univ+(α.real univ+E₁)*E₂))+ENNReal.ofReal Ebad)*ρ B := by
  obtain ⟨K,hK,HK⟩ := actualLiteralLiftedFar_retained_transfer_active_uniformN (E:=E) (V':=V) (d:=d) n ord₁ ord₂
  refine ⟨K,hK,?_⟩
  intro N ctx _ _ mProf a₀ t₀ a v i j P Q hP hQ u₁ u₂ hwidth hv ha₀ hvt hslack hsplit haj hbv
    hN hd hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁ a₂ hs₁ hs₂ Kdeg hKdeg
    loss₁ loss₂ lossPoly hpoly E₁ E₂ Ebad hE₁ hEbad
  dsimp only
  intro hne₁ hne₂ hcount₁ hcount₂ hTest hSupport₁ hSupport₂ hcap₁ he₁ ho₁ hax₁ hss₁
    hcap₂ he₂ ho₂ hax₂ hss₂ hq hcoef₁ hcoef₂ hfreq hpoly₁ hpoly₂ hbad good hgood
  let b := actualFarBandChildDepth a j
  let R := (2:ℝ)^v
  let P₀ := (2:ℝ)^b
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^b
  let L := 2/ctx.cube.side
  let c₁ := actualLiteralOccupiedFloorCodes leaves a b P
  let c₂ := actualLiteralOccupiedFloorCodes leaves a b Q
  let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
  let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
  let α := (volume:Measure E).toSphere
  let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
  let Qs := actualNamedFarCoarseQuads ctx.basis o o h L X Y c₁ c₂
  let A := ⋃ z∈Qs,actualNamedFarFineRect ctx.basis o o h X Y z
  let W := (Bclass∩actualFarComparable ctx.distance)∩A
  let f := fun z=>‖shellOriginalInternalKernel ctx.phase ctx.phase (u₁.symbol ctx a₀ t₀ a i)
    (u₂.symbol ctx a₀ t₀ a i) R α α z‖ₑ
  let Err := ENNReal.ofReal ((15/4)*(E₁*α.real univ+(α.real univ+E₁)*E₂))
  have hab : a<b := by dsimp [b,actualFarBandChildDepth]; omega
  have hbN : b≤N := hbv.le.trans hv
  have hh : 0<h := div_pos ctx.cube.pos (by positivity)
  have hL : 0≤L := div_nonneg (by norm_num) ctx.cube.pos.le
  have hXm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend P)
  have hYm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend Q)
  have hBm : MeasurableSet B := ((hXm.prod hXm).prod (hYm.prod hYm)).inter (actualFarDyadicBand_measurable j)
  have hAm : MeasurableSet A := Qs.measurableSet_biUnion fun z _=>actualNamedFarFineRect_measurable ctx.basis o o hh X Y hXm hYm z
  have hClassm := literalCanonicalClassSupport_measurable ctx.basis ctx.origin ctx.cube leaves
  have hBclassm : MeasurableSet Bclass := hBm.inter ((hClassm.prod hClassm).prod (hClassm.prod hClassm))
  have hWm : MeasurableSet W := (hBclassm.inter (actualFarComparable_measurable ctx.distance hD)).inter hAm
  have hclose : B⊆((X×ˢX)×ˢ(Y×ˢY))∩actualFarCoarseClose L h :=
    fun z hz=>⟨hz.1,actualFarBandCanonicalClose ctx.cube a j haj hz.2⟩
  have hBclassRestrict : ρ.restrict B=ρ.restrict Bclass := by
    apply Measure.restrict_congr_set
    have hAE₁ := (Measure.quasiMeasurePreserving_fst (μ:=ctx.measure) (ν:=ctx.measure)).ae hclass
    have hAE₂ := (Measure.quasiMeasurePreserving_snd (μ:=ctx.measure) (ν:=ctx.measure)).ae hclass
    have hAE₁₁ := (Measure.quasiMeasurePreserving_fst (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₁
    have hAE₁₂ := (Measure.quasiMeasurePreserving_fst (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₂
    have hAE₂₁ := (Measure.quasiMeasurePreserving_snd (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₁
    have hAE₂₂ := (Measure.quasiMeasurePreserving_snd (μ:=ctx.measure.prod ctx.measure) (ν:=ctx.measure.prod ctx.measure)).ae hAE₂
    filter_upwards [hAE₁₁,hAE₁₂,hAE₂₁,hAE₂₂] with z h₁ h₂ h₃ h₄
    change (z∈B)=(z∈Bclass)
    apply propext
    exact ⟨fun hz=>⟨hz,⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩⟩,And.left⟩
  have hcover : ρ.restrict B=ρ.restrict (Bclass∩A) :=
    hBclassRestrict.trans (actualLiteralFarOccupiedUnion_restrict ctx.basis ctx.origin ctx.cube leaves a b hab.le hbN P Q hP hQ ctx.measure hclass L Bclass
      (fun z hz=>hclose hz.1))
  have hn : Qs.Nonempty := actualLiteralOccupiedFarQuads_nonempty ctx.basis ctx.origin ctx.cube leaves a b hbN P Q hne₁ hne₂ L hL
  let a₁' := actualLiteralFarClip ctx.distance c P₀ S R a₁
  let a₂' := actualLiteralFarClip ctx.distance c P₀ S R a₂
  have hdata := actualLiteralFarCoarse_evidence_canonical ctx a b v i hab.le P Q hP hQ R P₀ c S B₁ B₂ L ord₁ ord₂ a₁ a₂ hD hTest
    (fun P' Q' xy hxy=>actualLiteralLiftedFar_coeff_support ctx a₀ t₀ a b v i hq ha₀ hab hvt u₁ a₁ hcap₁ he₁ ho₁ hax₁ hss₁ hSupport₁ P' Q' xy hxy)
    (fun P' Q' xy hxy=>actualLiteralLiftedFar_coeff_support ctx a₀ t₀ a b v i hq ha₀ hab hvt u₂ a₂ hcap₂ he₂ ho₂ hax₂ hss₂ hSupport₂ P' Q' xy hxy)
    hcoef₁ hcoef₂ c₁ c₂
  have hW₀ : W⊆Bclass∩actualFarComparable ctx.distance := inter_subset_left
  have hDpos (z) (hz:z∈W) : 0<ctx.distance z.1 ∧ 0<ctx.distance z.2 :=
    ⟨(div_pos hc (by positivity)).trans_le (hfreq z (hW₀ hz)).1,
     (div_pos hc (by positivity)).trans_le (hfreq z (hW₀ hz)).2.1⟩
  have hclip₁ (z) (hz:z∈W) : a₁' z.1=a₁ z.1 := by
    have H := hfreq z (hW₀ hz)
    exact actualLiteralFarClip_eq _ _ _ _ _ _ _ ⟨H.1,H.2.2.1⟩
  have hclip₂ (z) (hz:z∈W) : a₂' z.2=a₂ z.2 := by
    have H := hfreq z (hW₀ hz)
    exact actualLiteralFarClip_eq _ _ _ _ _ _ _ ⟨H.2.1,H.2.2.2⟩
  let data := fun z hz => Classical.choice (hdata z hz)
  have hGood (z) (hz:z∈Qs) :
      let D' := data z hz
      ((actualNamedFarCoarseSource ctx.measure ctx.basis o h X z).restrict D'.Z₁).prod
      ((actualNamedFarCoarseTarget ctx.measure ctx.basis o h Y z).restrict D'.Z₂)≠0→ good D'.P₁ D'.Q₁∧good D'.P₂ D'.Q₂ := by
    dsimp only
    intro hact
    let D' := data z hz
    obtain ⟨H₁,H₂,H₃,H₄⟩ := actualLiteralFar_active_geometry ctx a b v i P Q R c S B₁ B₂ L ord₁ ord₂ a₁' a₂'
      c₁ c₂ z Class hclass hz D' hact
    exact ⟨hgood _ _ D'.lengths.1 D'.lengths.2.1 (Or.inl ⟨D'.prefixes.1,D'.prefixes.2.1⟩) H₁ H₃,
      hgood _ _ D'.lengths.2.2.1 D'.lengths.2.2.2 (Or.inr ⟨D'.prefixes.2.2.1,D'.prefixes.2.2.2⟩) H₂ H₄⟩
  obtain ⟨Z,hZ0,hZ,hpay⟩ := HK ctx a₀ t₀ a v i b P Q u₁ u₂ hwidth hv ha₀ hvt hslack hsplit hab hbv hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂
    c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁' a₂' hs₁ hs₂ o o h L hh Kdeg hL hKdeg c₁ c₂ α α
    data good hGood W hWm (fun z hz=>hz.2) E₁ E₂ hE₁ hDpos
    (fun z hz t ht=>by rw [hclip₁ z hz]; exact hpoly₁ z (hW₀ hz) t ht)
    (fun z hz t ht=>by rw [hclip₂ z hz]; exact hpoly₂ z (hW₀ hz) t ht)
  have hlead := actualLiteralFarBand_coarse_lead ctx mProf a b v n c₁.card c₂.card Kdeg hN hbv.le hd loss₁ loss₂ lossPoly K B₁ B₂ c hK hB₁ hB₂ hc hcount₁ hcount₂ hpoly
  have hdiscard : (∫⁻ z in B\W,f z ∂ρ)≤ENNReal.ofReal Ebad*ρ B := by
    have hRstr : ρ.restrict (B\W) = ρ.restrict ((Bclass∩A)\W) := by
      rw [show B\W=Wᶜ∩B by ext z; simp [and_comm],show (Bclass∩A)\W=Wᶜ∩(Bclass∩A) by ext z; simp [and_comm],
        ←Measure.restrict_restrict hWm.compl,←Measure.restrict_restrict hWm.compl,hcover]
    rw [hRstr]
    calc
      _ ≤ ∫⁻ z in (Bclass∩A)\W,ENNReal.ofReal Ebad ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem ((hBclassm.inter hAm).diff hWm) (μ:=ρ)] with z hz
        have hz' : z∈Bclass\actualFarComparable ctx.distance :=
          ⟨hz.1.1,fun hcmp=>hz.2 ⟨⟨hz.1.1,hcmp⟩,hz.1.2⟩⟩
        dsimp [f]
        rw [←ofReal_norm_eq_enorm]
        exact ENNReal.ofReal_le_ofReal (hbad z hz')
      _ = ENNReal.ofReal Ebad*ρ ((Bclass∩A)\W) := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := mul_le_mul_left' (measure_mono (fun z hz=>hz.1.1.1)) _
  have hret : (∫⁻ z in W,f z ∂ρ)≤actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*
      ENNReal.ofReal Z+Err*ρ B := by
    rw [←mul_assoc] at hpay
    exact hpay.trans (add_le_add (mul_le_mul_right' hlead _) (mul_le_mul_left' (measure_mono (fun z hz=>hz.1.1.1)) _))
  refine ⟨Z,hZ0,?_,?_⟩
  · rcases hZ with hzero|⟨P',Q',hP',hQ',hpre,hgood',hZ'⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨P',Q',hP',hQ',hpre,hgood',hZ'⟩
  · unfold actualLiteralFarBandKernel
    change (∫⁻ z in B,f z ∂ρ)≤_
    have hWsub : W⊆B := fun z hz=>hz.1.1.1
    have he : W∪(B\W)=B := by
      ext z; by_cases hz:z∈W
      · simpa [hz] using (show z∈B from hWsub hz)
      · simp [hz]
    calc
      _ = ∫⁻ z in W∪(B\W),f z ∂ρ := by rw [he]
      _ ≤ (∫⁻ z in W,f z ∂ρ)+(∫⁻ z in B\W,f z ∂ρ) := lintegral_union_le f W (B\W)
      _ ≤ (actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*ENNReal.ofReal Z+Err*ρ B)+
          ENNReal.ofReal Ebad*ρ B := add_le_add hret hdiscard
      _ = _ := by rw [add_mul,add_assoc]

theorem actualLiteralFar_band_stationary_active_paid_uniformN
    (n Jstat Jrad : ℕ) (ord₁ : I→ℕ) (ord₂ : J→ℕ) :
    ∃ K≥(0:ℝ),∃ C≥(0:ℝ),∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
      [IsFiniteMeasure ((volume:Measure E).toSphere)]
      (mProf : ℕ→ℝ) (a₀ t₀ a v i j : ℕ)
      (P Q : List (Fin d→Bool)) (hP : P.length=a) (hQ : Q.length=a)
      (u₁ u₂ : ActualLiteralLiftedEndpoint E V)
      (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
      (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
      (haj : a≤j) (hbv : actualFarBandChildDepth a j<v)
      (hN : 0<N) (hd : (n:ℝ)=(d:ℝ)-1)
      (hM : 0<ctx.mass (actualFarBandChildDepth a j)) (hCf : 1≤ctx.cutoff)
      (hD : Measurable ctx.distance) (hΦ : Measurable ctx.phase)
      (hm₁ : Measurable (u₁.symbol ctx a₀ t₀ a i)) (hm₂ : Measurable (u₂.symbol ctx a₀ t₀ a i))
      (hmb₁ : ∀ x (w : DirectionSphere E), ‖u₁.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (hmb₂ : ∀ x (w : DirectionSphere E), ‖u₂.symbol ctx a₀ t₀ a i (x,w)‖≤1)
      (leaves : Finset (FrostmanCube.GridLeaf d N))
      (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
      (l : ℕ) (c S Bc U T : ℝ) (hc : (2:ℝ)^(-(ctx.s:ℝ))≤c) (hS : 1≤S) (hBc : 0≤Bc) (hT : 0≤T)
      (hs : 1≤ctx.s) (hsep : actualFarBandChildDepth a j+2*max l (10*ctx.s)≤v)
      (hU : 4*max 1 U≤(2:ℝ)^(19*ctx.s))
      (hscale : S≤(2:ℝ)^ctx.s*directionTestScale ((2:ℝ)^N) ((ctx.s:ℝ)/N) l)
      (s₁ : I→ℝ) (s₂ : J→ℝ) (a₁ : E×E→I→ℂ) (a₂ : E×E→J→ℂ)
      (hs₁ : ∀ l,s₁ l=1∨s₁ l= -1) (hs₂ : ∀ l,s₂ l=1∨s₂ l= -1)
      (Kdeg : ℕ) (hKdeg : 2/ctx.cube.side+2*(d:ℝ)≤Kdeg)
      (loss₁ loss₂ lossPoly : ℝ) (hpoly : K*(Bc*Bc)*c^(-(n:ℝ))*(((2*Kdeg+1)^(2*d):ℕ):ℝ)≤((2:ℝ)^N)^lossPoly),
      let b := actualFarBandChildDepth a j
      let R := (2:ℝ)^v
      let P₀ := (2:ℝ)^b
      let X := SuffixParent ctx.basis ctx.origin ctx.cube P
      let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
      let c₁ := actualLiteralOccupiedFloorCodes leaves a b P
      let c₂ := actualLiteralOccupiedFloorCodes leaves a b Q
      let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
      let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
      let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
      let α := (volume:Measure E).toSphere
      let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
      ∀ (hne₁ : c₁.Nonempty) (hne₂ : c₂.Nonempty)
      (hcount₁ : (c₁.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₁))
      (hcount₂ : (c₂.card:ℝ)≤((2:ℝ)^N)^(mProf b-mProf a+loss₂))
      (hTest : ∀ P' Q' : List (Fin d→Bool), MeasurableSet (actualSuffixTestRelation ctx.profile ctx.q b v (i+1) ctx.tests
        (suffixParentLeaf ctx.basis ctx.origin ctx.cube P' N) (suffixParentLeaf ctx.basis ctx.origin ctx.cube Q' N) (ctx.directionOn P' Q')))
      (hSupport₁ : ∀ x:E×E,(∃ l,a₁ x l≠0)→
        let amp := fun w:E=>u₁.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₁.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hSupport₂ : ∀ x:E×E,(∃ l,a₂ x l≠0)→
        let amp := fun w:E=>u₂.symbol ctx a₀ t₀ a i (x.1,w)*conj (u₂.symbol ctx a₀ t₀ a i (x.2,w))
        (ctx.direction x:E)∈tsupport amp ∨ (-ctx.direction x:E)∈tsupport amp)
      (hcap₁ : HasCompactSupport u₁.cap) (he₁ : ‖u₁.pole‖=1)
      (ho₁ : ∀ z,⟪u₁.pole,u₁.tangent z⟫_ℝ=0)
      (hax₁ : ∀ t z,u₁.axial (t,z)=t • u₁.pole+u₁.tangent z)
      (hss₁ : tsupport u₁.cap⊆{q | 0<(u₁.axial.symm q).1})
      (hcap₂ : HasCompactSupport u₂.cap) (he₂ : ‖u₂.pole‖=1)
      (ho₂ : ∀ z,⟪u₂.pole,u₂.tangent z⟫_ℝ=0)
      (hax₂ : ∀ t z,u₂.axial (t,z)=t • u₂.pole+u₂.tangent z)
      (hss₂ : tsupport u₂.cap⊆{q | 0<(u₂.axial.symm q).1})
      (hq : 0<ctx.q)
      (hcoef₁ : ∀ x l,‖a₁ x l‖≤Bc*S^(ord₁ l+ord₁ l))
      (hcoef₂ : ∀ x l,‖a₂ x l‖≤Bc*S^(ord₂ l+ord₂ l))
      (hmetric : ∀ x∈Class,∀ y∈Class,4*c*dist x y≤ctx.distance (x,y))
      (hphasegap : ∀ x∈Class,∀ y∈Class,∀ w:DirectionSphere E,|ctx.phase (w,x)-ctx.phase (w,y)|≤ctx.distance (x,y))
      (hpoly₁ : ∀ x∈Class,∀ y∈Class,0<ctx.distance (x,y)→4*max 1 U≤R*ctx.distance (x,y)→4*S^2/(R*ctx.distance (x,y))≤(2:ℝ)^(-(ctx.s:ℝ))→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₁.symbol ctx a₀ t₀ a i) R t α (x,y)-
          ∑ k,farStationaryTerm n (ord₁ k) R (ctx.distance (x,y)) (s₁ k) t (a₁ (x,y) k)‖≤T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1))
      (hpoly₂ : ∀ x∈Class,∀ y∈Class,0<ctx.distance (x,y)→4*max 1 U≤R*ctx.distance (x,y)→4*S^2/(R*ctx.distance (x,y))≤(2:ℝ)^(-(ctx.s:ℝ))→∀ t∈Icc (1/4:ℝ) 4,
        ‖shellOriginalInternalAngular ctx.phase (u₂.symbol ctx a₀ t₀ a i) R t α (x,y)-
          ∑ k,farStationaryTerm n (ord₂ k) R (ctx.distance (x,y)) (s₂ k) t (a₂ (x,y) k)‖≤T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)),
      let Err := T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
      let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
      ∀ (good : List (Fin d→Bool)→List (Fin d→Bool)→Prop)
      (hgood : ∀ (P' Q' : List (Fin d→Bool)), P'.length=b→Q'.length=b→
        ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q))→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
          p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/P₀≤ctx.distance p)→
        (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b))→ good P' Q'),
      ∃ Z≥(0:ℝ),
        (Z=0 ∨ ∃ P' Q' : List (Fin d→Bool), P'.length=b ∧ Q'.length=b ∧
          ((P'.take a=P ∧ Q'.take a=P)∨(P'.take a=Q ∧ Q'.take a=Q)) ∧ good P' Q' ∧ Z=ctx.positiveEnergy b v (i+1) P' Q') ∧
        actualLiteralFarBandKernel ctx a₀ t₀ a v i u₁ u₂ P Q j≤
          actualLiteralFarBandLead ctx mProf a b v (loss₁+loss₂+lossPoly)*ENNReal.ofReal Z+
          (ENNReal.ofReal ((15/4)*(Err*α.real univ+(α.real univ+Err)*Err))+ENNReal.ofReal Ebad)*ρ B := by
  obtain ⟨K,hK,HK⟩ := actualLiteralFar_band_class_active_uniformN (E:=E) (V:=V) (d:=d) n ord₁ ord₂
  obtain ⟨C,hC,HC⟩ := actualFar_band_actual_pointwise (E:=E) n Jstat Jrad ord₁ ord₂
  refine ⟨K,hK,C,hC,?_⟩
  intro N ctx _ _ mProf a₀ t₀ a v i j P Q hP hQ u₁ u₂ hwidth hv ha₀ hvt hslack hsplit haj hbv
    hN hd hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass l c S Bc U T hc hS hBc hT hs hsep hU hscale
    s₁ s₂ a₁ a₂ hs₁ hs₂ Kdeg hKdeg loss₁ loss₂ lossPoly hpoly
  dsimp only
  intro hne₁ hne₂ hcount₁ hcount₂ hTest hSupport₁ hSupport₂ hcap₁ he₁ ho₁ hax₁ hss₁
    hcap₂ he₂ ho₂ hax₂ hss₂ hq hcoef₁ hcoef₂ hmetric hphasegap hpoly₁ hpoly₂ good hgood
  let b := actualFarBandChildDepth a j
  let R := (2:ℝ)^v
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let B := ((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand j
  let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let Bclass := B∩((Class×ˢClass)×ˢ(Class×ˢClass))
  let α := (volume:Measure E).toSphere
  let Err := T*S^(n+3)*((2:ℝ)^(-(ctx.s:ℝ)))^(Jstat+1)
  let Ebad := C*Bc*(2:ℝ)^(-((ctx.s:ℝ)*Jrad))*(α univ).toReal+(15/4)*Err*(α univ).toReal
  have hc' : 0<c := (by positivity : 0<(2:ℝ)^(-(ctx.s:ℝ))).trans_le hc
  have hErr : 0≤Err := by dsimp [Err]; positivity
  have hEbad : 0≤Ebad := by dsimp [Ebad]; positivity
  have HP (z) (hz:z∈Bclass) := HC N ctx.s l a j v hN hs haj hsep ctx.phase hΦ ctx.distance
    (u₁.symbol ctx a₀ t₀ a i) (u₂.symbol ctx a₀ t₀ a i) hm₁ hm₂ hmb₁ hmb₂ α z hz.1.2 c S Bc U T hc hS hBc hT hU hscale
    (hmetric _ hz.2.1.1 _ hz.2.1.2) (hmetric _ hz.2.2.1 _ hz.2.2.2)
    (hphasegap _ hz.2.1.1 _ hz.2.1.2) (hphasegap _ hz.2.2.1 _ hz.2.2.2)
    (a₁ z.1) (a₂ z.2) s₁ s₂ (hcoef₁ z.1) (hcoef₂ z.2) hs₁ hs₂
    (hpoly₁ _ hz.2.1.1 _ hz.2.1.2) (hpoly₂ _ hz.2.2.1 _ hz.2.2.2)
  exact HK ctx mProf a₀ t₀ a v i j P Q hP hQ u₁ u₂ hwidth hv ha₀ hvt hslack hsplit haj hbv
    hN hd hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂ leaves hclass c S Bc Bc hc' hS hBc hBc s₁ s₂ a₁ a₂ hs₁ hs₂
    Kdeg hKdeg loss₁ loss₂ lossPoly hpoly Err Err Ebad hErr hEbad hne₁ hne₂ hcount₁ hcount₂ hTest hSupport₁ hSupport₂
    hcap₁ he₁ ho₁ hax₁ hss₁ hcap₂ he₂ ho₂ hax₂ hss₂ hq (fun x _ _=>hcoef₁ x) (fun x _ _=>hcoef₂ x)
    (fun z hz=>((HP z hz.1).1 hz.2).1)
    (fun z hz=>((HP z hz.1).1 hz.2).2.1)
    (fun z hz=>((HP z hz.1).1 hz.2).2.2)
    (fun z hz=>(HP z hz.1).2 hz.2) good hgood

end
end Falconer
