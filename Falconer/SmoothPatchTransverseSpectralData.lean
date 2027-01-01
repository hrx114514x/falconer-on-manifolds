import Falconer.SmoothPatchActualBesov
import Falconer.RadialActualBootstrap

open Set MeasureTheory
open scoped ENNReal
namespace Falconer

theorem smoothPatch_positive_totalVariation
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    μ.toSignedMeasure.totalVariation = μ := by
  let j : JordanDecomposition X := ⟨μ,0,Measure.MutuallySingular.zero_right⟩
  have hj : j.toSignedMeasure = μ.toSignedMeasure := by
    change μ.toSignedMeasure - (0 : Measure X).toSignedMeasure = μ.toSignedMeasure
    simp
  rw [← hj, SignedMeasure.totalVariation,JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change μ+0 = μ
  simp

/-- Positive weighted original pushforwards obey the exact total
variation identity for nested measurable restrictions. -/
theorem smoothPatch_weighted_pushforward_tv
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (F : X → Y) (hF : Measurable F)
    (w : X → ℝ≥0∞) [IsFiniteMeasure (μ.withDensity w)] (W : ℝ≥0∞) (hW : W < ⊤)
    (hw : ∀ᵐ x ∂μ, w x ≤ W)
    (Γ G : Set X) (hG : MeasurableSet G) (hsub : G ⊆ Γ) :
    let m := μ.withDensity w
    let α := (m.restrict Γ).map F
    let β := (m.restrict G).map F
    (α.toSignedMeasure-β.toSignedMeasure).totalVariation univ = m (Γ \ G) ∧
      (α.toSignedMeasure-β.toSignedMeasure).totalVariation univ ≤ W * μ (Γ \ G) := by
  let m := μ.withDensity w
  have hm : m ≤ W • μ := by
    rw [← withDensity_const]
    exact withDensity_mono hw
  haveI : IsFiniteMeasure (W • μ) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top hW (measure_lt_top μ _)
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hm
  let α := (m.restrict Γ).map F
  let β := (m.restrict G).map F
  let δm := (m.restrict (Γ \ G)).map F
  haveI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure β := Measure.isFiniteMeasure_map _ _
  haveI : IsFiniteMeasure δm := Measure.isFiniteMeasure_map _ _
  have he : m.restrict G + m.restrict (Γ \ G) = m.restrict Γ := by
    have heq := Measure.restrict_add_restrict_compl (μ := m.restrict Γ) hG
    rw [Measure.restrict_restrict hG,Measure.restrict_restrict hG.compl,inter_eq_left.mpr hsub,
      inter_comm Gᶜ Γ] at heq
    exact heq
  have hsum : β+δm = α := by
    change (m.restrict G).map F + (m.restrict (Γ \ G)).map F = (m.restrict Γ).map F
    rw [←Measure.map_add _ _ hF,he]
  have hdiff : α.toSignedMeasure-β.toSignedMeasure = δm.toSignedMeasure := by
    have hsig : α.toSignedMeasure = (β+δm).toSignedMeasure := by
      ext t ht
      rw [Measure.toSignedMeasure_apply_measurable ht,Measure.toSignedMeasure_apply_measurable ht,hsum]
    rw [hsig,Measure.toSignedMeasure_add]
    abel
  have hTV : (α.toSignedMeasure-β.toSignedMeasure).totalVariation univ = m (Γ \ G) := by
    rw [hdiff,smoothPatch_positive_totalVariation]
    change (m.restrict (Γ \ G)).map F univ = _
    rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ⟨hTV,hTV.trans_le (hm (Γ \ G))⟩

/-- Convert the genuine geometric loss in a radial preparation into a
single deterministic sequence of retained relations at every depth.
Finitely many early depths use the empty filter and are paid in
the constant; the coarse rectangle never changes. -/
theorem smoothPatch_available_all_depth
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : E → E → E) (Γ : Set (E × E)) (S σ : ℝ) (hσ : 0 < σ)
    (h : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν π π) Γ S) :
    ∃ e > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ G : ℕ → Set (E × E),
      ∀ N, MeasurableSet (G N) ∧ G N ⊆ Γ ∧
        (μ.prod ν) (Γ \ G N) ≤ ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) ∧
        radialCapEstimate (radialOriginalPinTest μ ν π π) (G N) S σ N := by
  obtain ⟨C₀,q₀,N₀,hC₀,hq₀,hprep⟩ := h σ hσ
  let q := max q₀ (1/2)
  have hq : q < 1 := max_lt hq₀ (by norm_num)
  have hqp : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hqt : q ≠ ⊤ := ne_top_of_lt hq
  let a := q.toReal
  have hap : 0 < a := ENNReal.toReal_pos hqp.ne' hqt
  have ha1 : a < 1 := by
    exact (ENNReal.toReal_lt_toReal hqt ENNReal.one_ne_top).mpr hq
  let e := -Real.log a/Real.log 2
  have he : 0 < e := div_pos (neg_pos.mpr (Real.log_neg hap ha1)) (Real.log_pos (by norm_num))
  have hrate (N : ℕ) : q^N = ENNReal.ofReal (((2:ℝ)^N)^(-e)) := by
    rw [← ENNReal.ofReal_toReal hqt,← ENNReal.ofReal_pow (hap.le)]
    change ENNReal.ofReal (a^N) = _
    congr 1
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      Real.rpow_def_of_pos hap,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    dsimp [e]
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)]
    ring
  let C := max C₀.toReal (a^N₀)⁻¹
  have hC : 0 ≤ C := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  classical
  have hchoose (N : ℕ) : ∃ G : Set (E × E), MeasurableSet G ∧ G ⊆ Γ ∧
      (μ.prod ν) (Γ \ G) ≤ ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) ∧
      radialCapEstimate (radialOriginalPinTest μ ν π π) G S σ N := by
    by_cases hN : N₀ ≤ N
    · obtain ⟨G,hG,hGs,hGl,hGcap⟩ := hprep N hN
      refine ⟨G,hG,hGs,hGl.trans ?_,hGcap⟩
      have hqle : q₀ ≤ q := le_max_left _ _
      calc
        _ ≤ C₀*q^N := mul_le_mul_left' (pow_le_pow_left' hqle N) _
        _ = ENNReal.ofReal (C₀.toReal*((2:ℝ)^N)^(-e)) := by
          rw [hrate,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (ne_top_of_lt hC₀)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · refine ⟨∅,MeasurableSet.empty,empty_subset _,?_,?_⟩
      · apply (measure_mono (subset_univ _)).trans
        rw [measure_univ,← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hp : a^N₀ ≤ a^N := pow_le_pow_of_le_one hap.le ha1.le (le_of_not_ge hN)
        have hr : ((2:ℝ)^N)^(-e) = a^N := by
          have hh := hrate N
          rw [← ENNReal.ofReal_toReal hqt,← ENNReal.ofReal_pow hap.le] at hh
          exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hh |>.symm
        rw [hr]
        calc
          1 = (a^N₀)⁻¹ * (a^N₀) := by rw [inv_mul_cancel₀ (by positivity)]
          _ ≤ (a^N₀)⁻¹ * a^N := mul_le_mul_of_nonneg_left hp (by positivity)
          _ ≤ C*a^N := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · intro p r hr hr'
        cases p with
        | inl p => simp [radialOriginalPinTest]
        | inr p => simp [radialOriginalPinTest]
  choose G hG using hchoose
  exact ⟨e,he,C,hC,G,hG⟩

/-- The actual weighted target and all retained approximants supplied to
the annular spectral estimate. Positivity and compactness of the
intrinsic distance on the fixed original rectangle determine the
weight bound. No shell estimate is assumed or asserted. -/
theorem smoothPatch_transverse_spectral_data
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hμ : μ Aᶜ = 0) (hν : ν Bᶜ = 0)
    (D : E × E → ℝ) (hD : Measurable D)
    (hcont : ContinuousOn D (A ×ˢ B)) (hpos : ∀ p ∈ A ×ˢ B, 0 < D p)
    (π : E → E → E) (S σ n : ℝ) (hσ : 0 < σ) (hn : 0 ≤ n)
    (h : radialAvailable (μ.prod ν) (radialOriginalPinTest μ ν π π) (A ×ˢ B) S) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    ∃ e > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ G : ℕ → Set (E × E),
    ∃ α : Measure ℝ, ∃ hαf : IsFiniteMeasure α,
    ∃ β : ℕ → Measure ℝ, ∃ hβf : ∀ N, IsFiniteMeasure (β N),
      let w := fun p : E × E => ENNReal.ofReal ((D p)^(-n/2))
      α = (((μ.prod ν).restrict (A ×ˢ B)).withDensity w).map D ∧
      0 < α univ ∧ (∀ᵐ y ∂α, y ∈ Icc a b) ∧
      ∀ N, MeasurableSet (G N) ∧ G N ⊆ A ×ˢ B ∧
        radialCapEstimate (radialOriginalPinTest μ ν π π) (G N) S σ N ∧
        β N = (((μ.prod ν).restrict (G N)).withDensity w).map D ∧
        (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ ≤
          ENNReal.ofReal (C*((2:ℝ)^N)^(-e)) := by
  let Γ := A ×ˢ B
  let M := μ.prod ν
  have hΓm : MeasurableSet Γ := hA.measurableSet.prod hB.measurableSet
  have hΓc : M Γᶜ = 0 := Measure.measure_prod_compl_eq_zero hμ hν
  have hΓae : ∀ᵐ p ∂M, p ∈ Γ := ae_iff.mpr hΓc
  have hΓnon : Γ.Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he,compl_empty,measure_univ] at hΓc
    exact one_ne_zero hΓc
  obtain ⟨p,hp,hmin⟩ := (hA.prod hB).exists_isMinOn hΓnon hcont
  obtain ⟨q,hq,hmax⟩ := (hA.prod hB).exists_isMaxOn hΓnon hcont
  let a := D p
  let b := D q
  have ha : 0 < a := hpos p hp
  have hab : a ≤ b := hmax hp
  have hDab : ∀ z ∈ Γ, D z ∈ Icc a b := fun z hz => ⟨hmin hz,hmax hz⟩
  let w := fun p : E × E => ENNReal.ofReal ((D p)^(-n/2))
  have hwmeas : Measurable w := ENNReal.continuous_ofReal.measurable.comp (hD.pow_const _)
  let W := a^(-n/2)
  have hW : 0 < W := Real.rpow_pos_of_pos ha _
  have hw : ∀ᵐ z ∂M, w z ≤ ENNReal.ofReal W := by
    filter_upwards [hΓae] with z hz
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ha (hDab z hz).1 (by linarith))
  let m := M.withDensity w
  have hmb : m ≤ ENNReal.ofReal W • M := by
    rw [← withDensity_const]
    exact withDensity_mono hw
  haveI : IsFiniteMeasure (ENNReal.ofReal W • M) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure m := isFiniteMeasure_of_le _ hmb
  obtain ⟨e,he,C,hC,G,hG⟩ := smoothPatch_available_all_depth μ ν π Γ S σ hσ h
  let α := (m.restrict Γ).map D
  let β := fun N => (m.restrict (G N)).map D
  haveI hαf : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  haveI hβf (N : ℕ) : IsFiniteMeasure (β N) := Measure.isFiniteMeasure_map _ _
  refine ⟨a,b,ha,hab,e,he,W*C,by positivity,G,α,hαf,β,hβf,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · change (m.restrict Γ).map D = ((M.restrict Γ).withDensity w).map D
    rw [restrict_withDensity hΓm]
  · change 0 < (m.restrict Γ).map D univ
    rw [Measure.map_apply hD MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,withDensity_apply _ hΓm]
    by_contra! hz
    have hz0 : (∫⁻ x in Γ, w x ∂M) = 0 := le_antisymm hz (zero_le _)
    have hae := (lintegral_eq_zero_iff hwmeas).mp hz0
    have haee := ae_iff.mp hae
    have hwpos : ∀ x ∈ Γ, w x ≠ 0 := fun x hx =>
      ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hpos x hx) _))
    have hsub : Γ ⊆ {x | ¬ w x = 0} := fun x hx => hwpos x hx
    have hzero : (M.restrict Γ) Γ = 0 := measure_mono_null hsub haee
    rw [Measure.restrict_apply hΓm,inter_self] at hzero
    have htot := Measure.restrict_eq_self_of_ae_mem hΓae
    have hh := congrArg (fun m : Measure (E × E) => m univ) htot
    change (M.restrict Γ) univ = M univ at hh
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hzero,measure_univ] at hh
    exact zero_ne_one hh
  · change ∀ᵐ y ∂(m.restrict Γ).map D, y ∈ Icc a b
    apply (ae_map_iff (μ := m.restrict Γ) (p := fun y => y ∈ Icc a b) hD.aemeasurable isClosed_Icc.measurableSet).2
    filter_upwards [ae_restrict_mem hΓm] with x hx
    exact hDab x hx
  · intro N
    obtain ⟨hGm,hGs,hGl,hGcap⟩ := hG N
    refine ⟨hGm,hGs,hGcap,?_,?_⟩
    · change (m.restrict (G N)).map D = ((M.restrict (G N)).withDensity w).map D
      rw [restrict_withDensity hGm]
    · have ht := smoothPatch_weighted_pushforward_tv M D hD w (ENNReal.ofReal W)
        ENNReal.ofReal_lt_top hw Γ (G N) hGm hGs
      change (α.toSignedMeasure-(β N).toSignedMeasure).totalVariation univ ≤ _
      exact ht.2.trans ((mul_le_mul_left' hGl _).trans_eq (by
        rw [← ENNReal.ofReal_mul hW.le]; congr 1; ring))

end Falconer
