import Falconer.ActualLiteralFarOccupiedUnion
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Interval
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {E V' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {d N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

theorem actualNamedFarCoarse_stationary_bound_option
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
  obtain ⟨K,hK,HK⟩ := actualNamedFar_polynomial_raw_energy_ae (E:=E) (d:=d) (N:=N) n k l
  refine ⟨K,hK,?_⟩
  intro A q a t i b o C F D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth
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

theorem actualNamedFar_retained_band_bound_option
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
  obtain ⟨K,hK,HK⟩ := actualNamedFarCoarse_stationary_bound_option (E:=E) (d:=d) (N:=N) n k l
  refine ⟨K,hK,?_⟩
  intro A q a t i b o C F D hD ρ _ Cf M V P c S B₁ B₂ Z hM hV hP hc hS hB₁ hB₂ hwidth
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


end
end Falconer
