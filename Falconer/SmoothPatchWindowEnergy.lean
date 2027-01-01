import Falconer.SmoothPatchSmoothedPair
import Falconer.SmoothPatchFrequencyWindows

/-! Actual independent signed smoothings on both chart restrictions have
the normalized radial squared-energy bound, conditional only on the
polynomial bound for the actual adjoint kernel of the chosen amplitude.
The smoothing energy is derived rather than separately postulated. -/
open Set Metric MeasureTheory
open scoped ENNReal
namespace Falconer
variable {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]

theorem smoothPatch_smoothed_pair_energy_measure
    (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (σ : Measure E) [σ.IsAddHaarMeasure] (η : Measure Y) [η.IsAddHaarMeasure]
    (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (K : SchwartzMap E ℂ) (L : SchwartzMap Y ℂ)
    (S : Set E) (T : Set Y) (hS : σ S < ⊤) (hT : η T < ⊤)
    (k : ℕ) (hkE : Module.finrank ℝ E = k) (hkY : Module.finrank ℝ Y = k)
    (s B₁ B₂ : ℝ) (hs : 0 ≤ s) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hF₁ : ∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s))
    (hF₂ : ∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s))
    (A : ℝ → ((Y × ℝ) × E) → ℂ)
    (hA : ∀ R, Measurable (A R))
    (M : ℝ) (hM : 0 ≤ M) (hAb : ∀ R q, ‖A R q‖ ≤ M)
    (hAzero : ∀ R v u, u ∉ S → A R (v,u) = 0)
    (m C : ℝ) (hm : (k:ℝ) < m) (hC : 0 ≤ C)
    (hK : ∀ R > 0, ∀ x ∈ S, ∀ y ∈ S,
      ‖smoothPatchAdjointKernel ((η.restrict T).prod ρ) (A R) (x,y)‖ ≤
      C*(1+R*dist x y)^(-m)) :
    ∃ D ≥ (0:ℝ), ∀ R > 0,
      (∫⁻ t,
        ‖∫ v, smoothPatchOperator (σ.restrict S) (A R)
          (smoothPatchSignedDensity μ K R) (v,t) * smoothPatchSignedDensity ν L R v ∂η.restrict T‖ₑ^2 ∂ρ)
        ≤ ENNReal.ofReal (D*R^((k:ℝ)-2*s)) := by
  obtain ⟨_, L₁, D₁, _, hL₁, hD₁, hsm₁⟩ :=
    smoothPatch_schwartz_signed_smoothing μ σ K s B₁ hs hB₁ hF₁
  obtain ⟨_, _, D₂, _, _, hD₂, hsm₂⟩ :=
    smoothPatch_schwartz_signed_smoothing ν η L s B₂ hs hB₂ hF₂
  let P := C*(σ (ball 0 1)).toReal*(2:ℝ)^(k:ℝ)/(1-(2:ℝ)^((k:ℝ)-m))
  have hden : 0 < 1-(2:ℝ)^((k:ℝ)-m) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2:ℝ)) (by linarith : (k:ℝ)-m < 0)
    linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let D := P*(D₁*μ.real univ)*(D₂*ν.real univ)
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro R hR
  letI : IsFiniteMeasure (η.restrict T) := ⟨by rwa [Measure.restrict_apply MeasurableSet.univ, univ_inter]⟩
  have hconv (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ^2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2,ofReal_norm_eq_enorm]
  have hμ : μ univ = ENNReal.ofReal (μ.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hν : ν univ = ENNReal.ofReal (ν.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hb₁ : (∫⁻ x, ‖smoothPatchSignedDensity μ K R x‖ₑ^2 ∂σ.restrict S) ≤
      ENNReal.ofReal ((D₁*μ.real univ)*R^((k:ℝ)-s)) := by
    have hh := (hsm₁ R hR).2.2
    rw [hkE,hμ,← ENNReal.ofReal_mul (by positivity),mul_right_comm] at hh
    simp only [hconv] at hh
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hh
  have hb₂ : (∫⁻ x, ‖smoothPatchSignedDensity ν L R x‖ₑ^2 ∂η.restrict T) ≤
      ENNReal.ofReal ((D₂*ν.real univ)*R^((k:ℝ)-s)) := by
    have hh := (hsm₂ R hR).2.2
    rw [hkY,hν,← ENNReal.ofReal_mul (by positivity),mul_right_comm] at hh
    simp only [hconv] at hh
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hh
  have H := smoothPatch_pair_adjoint_radial σ (η.restrict T) ρ S hS (A R) (hA R)
    (smoothPatchSignedDensity μ K R) (smoothPatch_signed_density_measurable μ K K.continuous R)
    (smoothPatchSignedDensity ν L R) (smoothPatch_signed_density_measurable ν L L.continuous R)
    M (L₁*R^((k:ℝ)-s)) hM (by positivity) (hAb R) (by simpa [hkE] using (hsm₁ R hR).1)
    (hAzero R) R m C hR (by simpa [hkE] using hm) hC (hK R hR)
    _ _ hb₁ hb₂ ENNReal.ofReal_ne_top
  rw [hkE] at H
  change _ ≤ ENNReal.ofReal ((D₂*ν.real univ)*R^((k:ℝ)-s)) *
    (ENNReal.ofReal (P*R^(-(k:ℝ))) * ENNReal.ofReal ((D₁*μ.real univ)*R^((k:ℝ)-s))) at H
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ P*R^(-(k:ℝ))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (D₂*ν.real univ)*R^((k:ℝ)-s))] at H
  have hpow := smoothPatch_operator_exponent R (k:ℝ) s P (D₁*μ.real univ) (D₂*ν.real univ) hR
  have he : (D₂*ν.real univ)*R^((k:ℝ)-s) *
      (P*R^(-(k:ℝ)) * ((D₁*μ.real univ)*R^((k:ℝ)-s))) =
      D*R^((k:ℝ)-2*s) := by
    rw [← hpow]
    ring
  rw [he] at H
  exact H


noncomputable def patchSmoothedPair
    (σ : Measure E) (η : Measure Y) (A : (Y × ℝ) × E → ℂ)
    (f : E → ℂ) (g : Y → ℂ) (t : ℝ) : ℂ :=
  ∫ v, smoothPatchOperator σ A f (v,t) * g v ∂η

theorem patchSmoothedPair_measurable
    (σ : Measure E) [SFinite σ] (η : Measure Y) [SFinite η]
    (A : (Y × ℝ) × E → ℂ) (hA : Measurable A)
    (f : E → ℂ) (hf : Measurable f) (g : Y → ℂ) (hg : Measurable g) :
    Measurable (patchSmoothedPair σ η A f g) := by
  have hF := smoothPatch_operator_measurable σ A hA f hf
  exact (((hF.comp measurable_swap).mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

theorem patchSmoothedPair_window
    (σ : Measure E) (η : Measure Y) (A : (Y × ℝ) × E → ℂ)
    (f : E → ℂ) (g : Y → ℂ) (b : ℝ → ℝ) (t : ℝ) :
    patchSmoothedPair σ η (fun q => (b q.1.2 : ℂ)*A q) f g t =
      b t • patchSmoothedPair σ η A f g t := by
  unfold patchSmoothedPair smoothPatchOperator
  simp_rw [mul_assoc,integral_const_mul]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp [Complex.real_smul]

/-- A finite window cover need not disjointize anything. Each adjoint
estimate is on the whole smooth window interval, not a hard truncation
of that interval at the slab endpoints. -/
theorem patchWindow_energy
    {ι : Type*} (J : Finset ι) (b : ι → ℝ → ℝ)
    (g : ℝ → ℂ) (hg : Measurable g) (V : ι → Set ℝ) (U : Set ℝ)
    (hU : MeasurableSet U) (hV : ∀ j ∈ J, MeasurableSet (V j))
    (hb : ∀ j ∈ J, Measurable (b j))
    (hzero : ∀ j ∈ J, ∀ t ∉ V j, b j t = 0)
    (hcover : ∀ t ∈ U, 1 ≤ ∑ j ∈ J, (b j t)^2) (D : ι → ℝ)
    (hbound : ∀ j ∈ J, (∫⁻ t in V j, ‖b j t • g t‖ₑ^2) ≤ ENNReal.ofReal (D j))
    (hD : ∀ j ∈ J, 0 ≤ D j) :
    (∫⁻ t in U, ‖g t‖ₑ^2) ≤ ENNReal.ofReal (∑ j ∈ J, D j) := by
  classical
  have hmeas (j) (hj : j ∈ J) : Measurable (fun t => ‖b j t • g t‖ₑ^2) :=
    ((hb j hj).smul hg).enorm.pow_const _
  have he (z : ℂ) : ENNReal.ofReal (‖z‖^2) = ‖z‖ₑ^2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm_eq_enorm]
  have hpoint (t : ℝ) (ht : t ∈ U) : ‖g t‖ₑ^2 ≤ ∑ j ∈ J, ‖b j t • g t‖ₑ^2 := by
    simp_rw [← he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖g t‖^2 = 1*‖g t‖^2 := by ring
      _ ≤ (∑ j ∈ J,(b j t)^2)*‖g t‖^2 := mul_le_mul_of_nonneg_right (hcover t ht) (sq_nonneg _)
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hswitch (j) (hj : j ∈ J) :
      (∫⁻ t in U, ‖b j t • g t‖ₑ^2) ≤ ∫⁻ t in V j, ‖b j t • g t‖ₑ^2 := by
    rw [← lintegral_indicator hU, ← lintegral_indicator (hV j hj)]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      by_cases hv : t ∈ V j
      · simp [hv]
      · simp [hv,hzero j hj t hv]
    · simp [ht]
  calc
    _ ≤ ∫⁻ t in U, ∑ j ∈ J, ‖b j t • g t‖ₑ^2 :=
      lintegral_mono_ae ((ae_restrict_mem hU).mono hpoint)
    _ = ∑ j ∈ J, ∫⁻ t in U, ‖b j t • g t‖ₑ^2 := by
      rw [lintegral_finset_sum _ hmeas]
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (D j) :=
      Finset.sum_le_sum fun j hj => (hswitch j hj).trans (hbound j hj)
    _ = _ := (ENNReal.ofReal_sum_of_nonneg hD).symm


/-- A finite family of genuine full-window adjoint bounds implies
the full normalized shell estimate for the actual two signed
smoothed laws. Hard restriction to the radial slab is applied after
each smooth-window energy, not inside the oscillatory IBP kernel. -/
theorem patchWindow_smoothed_pair_energy
    {ι : Type*} [Fintype ι]
    (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (σ : Measure E) [σ.IsAddHaarMeasure] (η : Measure Y) [η.IsAddHaarMeasure]
    (K : SchwartzMap E ℂ) (L : SchwartzMap Y ℂ)
    (S : Set E) (T : Set Y) (hS : σ S < ⊤) (hT : η T < ⊤)
    (k : ℕ) (hkE : Module.finrank ℝ E = k) (hkY : Module.finrank ℝ Y = k)
    (s B₁ B₂ : ℝ) (hs : 0 ≤ s) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hF₁ : ∀ x a, 0 < a → μ (closedBall x a) ≤ ENNReal.ofReal (B₁*a^s))
    (hF₂ : ∀ x a, 0 < a → ν (closedBall x a) ≤ ENNReal.ofReal (B₂*a^s))
    (A : ℝ → ((Y × ℝ) × E) → ℂ)
    (hA : ∀ R, Measurable (A R))
    (M : ℝ) (hM : 0 ≤ M) (hAb : ∀ R q, ‖A R q‖ ≤ M)
    (hAzero : ∀ R v u, u ∉ S → A R (v,u) = 0)
    (b : ι → ℝ → ℝ) (lo hi : ι → ℝ) (hb : ∀ j, Measurable (b j))
    (hbBound : ∀ j t, |b j t| ≤ 1)
    (hbzero : ∀ j t, t ∉ Ioc (lo j) (hi j) → b j t = 0)
    (hcover : ∀ t ∈ Icc ((1:ℝ)/2) 2, 1 ≤ ∑ j : ι, (b j t)^2)
    (m : ℝ) (C : ι → ℝ) (hm : (k:ℝ) < m) (hC : ∀ j, 0 ≤ C j)
    (hK : ∀ j R, 0 < R → ∀ x ∈ S, ∀ y ∈ S,
      ‖smoothPatchAdjointKernel ((η.restrict T).prod
        (volume.restrict (Ioc (lo j) (hi j))))
        (fun q => (b j q.1.2 : ℂ)*A R q) (x,y)‖ ≤ C j*(1+R*dist x y)^(-m)) :
    ∃ D ≥ (0:ℝ), ∀ R > 0,
      (∫⁻ t in Ioc ((1:ℝ)/2) 2,
        ‖patchSmoothedPair (σ.restrict S) (η.restrict T) (A R)
          (smoothPatchSignedDensity μ K R) (smoothPatchSignedDensity ν L R) t‖ₑ^2)
      ≤ ENNReal.ofReal (D*R^((k:ℝ)-2*s)) := by
  classical
  let V (j : ι) := Ioc (lo j) (hi j)
  let F (R : ℝ) := patchSmoothedPair (σ.restrict S) (η.restrict T) (A R)
          (smoothPatchSignedDensity μ K R) (smoothPatchSignedDensity ν L R)
  have hper (j : ι) : ∃ D ≥ (0:ℝ), ∀ R > 0,
      (∫⁻ t in V j, ‖b j t • F R t‖ₑ^2) ≤ ENNReal.ofReal (D*R^((k:ℝ)-2*s)) := by
    let ρ := volume.restrict (V j)
    letI : IsFiniteMeasure ρ := ⟨by
      dsimp [ρ,V]
      rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
    let W (R : ℝ) (q : (Y × ℝ) × E) := (b j q.1.2 : ℂ)*A R q
    have hW (R : ℝ) : Measurable (W R) :=
      (Complex.continuous_ofReal.measurable.comp ((hb j).comp measurable_fst.snd)).mul (hA R)
    have hWB (R : ℝ) (q : (Y × ℝ) × E) : ‖W R q‖ ≤ M := by
      dsimp [W]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hbBound j q.1.2) (norm_nonneg _)).trans
        (by simpa using hAb R q)
    have hWZ (R : ℝ) (v : Y × ℝ) (u : E) (hu : u ∉ S) : W R (v,u) = 0 := by
      simp [W,hAzero R v u hu]
    obtain ⟨D,hD,H⟩ := smoothPatch_smoothed_pair_energy_measure μ ν σ η ρ K L S T hS hT
      k hkE hkY s B₁ B₂ hs hB₁ hB₂ hF₁ hF₂ W hW M hM hWB hWZ m (C j) hm (hC j) (hK j)
    refine ⟨D,hD,?_⟩
    intro R hR
    have hh := H R hR
    change (∫⁻ t in V j, ‖patchSmoothedPair (σ.restrict S) (η.restrict T) (W R)
          (smoothPatchSignedDensity μ K R) (smoothPatchSignedDensity ν L R) t‖ₑ^2) ≤ _ at hh
    simp_rw [W,patchSmoothedPair_window] at hh
    exact hh
  choose D hD hbound using hper
  refine ⟨∑ j, D j, Finset.sum_nonneg fun j _ => hD j,?_⟩
  intro R hR
  letI : IsFiniteMeasure (σ.restrict S) := ⟨by rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩
  letI : IsFiniteMeasure (η.restrict T) := ⟨by rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩
  have hF : Measurable (F R) :=
    patchSmoothedPair_measurable _ _ _ (hA R) _ (smoothPatch_signed_density_measurable μ K K.continuous R)
      _ (smoothPatch_signed_density_measurable ν L L.continuous R)
  have hh := patchWindow_energy Finset.univ b (F R) hF V (Ioc ((1:ℝ)/2) 2) measurableSet_Ioc
    (fun j _ => measurableSet_Ioc) (fun j _ => hb j) (fun j _ t ht => hbzero j t ht)
    (fun t ht => hcover t (Ioc_subset_Icc_self ht)) (fun j => D j*R^((k:ℝ)-2*s))
    (fun j _ => hbound j R hR) (fun j _ => mul_nonneg (hD j) (Real.rpow_nonneg hR.le _))
  rw [← Finset.sum_mul] at hh
  exact hh

end Falconer
