import Falconer.ActualNamedFarCoarsePoly
import Falconer.ActualNamedFarRemainder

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
theorem actualNamedFar_retained_band_bound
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
        ActualNamedFarCoarseData (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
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
  obtain ⟨K,hK,HK⟩ := actualNamedFarCoarse_stationary_bound (E:=E) (d:=d) (N:=N) n k l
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
