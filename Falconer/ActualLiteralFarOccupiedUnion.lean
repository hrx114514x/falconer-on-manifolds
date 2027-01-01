import Falconer.ActualLiteralNamedFarCoarseAE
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

theorem actualNamedFarCoarse_stationary_bound_union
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
        ActualNamedFarCoarseDataAE (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
          (actualNamedFarCoarseSource ρ b o₁ h X z) (actualNamedFarCoarseTarget ρ b o₂ h Y z)),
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
    have hdata := data z hz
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

theorem actualNamedFar_retained_band_bound_union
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
        ActualNamedFarCoarseDataAE (N:=N) A q a t i b o C F D ρ Cf M V P c S B₁ B₂ Z k l a₁ a₂
          (actualNamedFarCoarseSource ρ b o₁ h X z) (actualNamedFarCoarseTarget ρ b o₂ h Y z))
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
  obtain ⟨K,hK,HK⟩ := actualNamedFarCoarse_stationary_bound_union (E:=E) (d:=d) (N:=N) n k l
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

theorem actualLiteralLiftedFar_retained_transfer_union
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
      (hsub : W⊆⋃ z∈Kq,actualNamedFarFineRect ctx.basis o₁ o₂ h X Y z)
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
  obtain ⟨K,hK,HK⟩ := actualNamedFar_retained_band_bound_union (E:=E) (d:=d) (N:=N) n ord₁ ord₂
  refine ⟨K,hK,?_⟩
  intro ctx _ a₀ t₀ a v i b P Q u₁ u₂ hwidth hv ha₀ hvt hslack hsplit hab hbv hM hCf hD hΦ hm₁ hm₂ hmb₁ hmb₂
    c S B₁ B₂ hc hS hB₁ hB₂ s₁ s₂ a₁ a₂ hs₁ hs₂ o₁ o₂ h L hh Kdeg hL hKdeg c₁ c₂ α₁ α₂ _ _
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
    c₁ c₂ (fun z hz=>Classical.choice (hdata z hz)) W hW hsub E₁ E₂ hE₁ hDpos ha₁ ha₂

end
end Falconer
