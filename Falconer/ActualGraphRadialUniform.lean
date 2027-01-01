import Falconer.ActualGraphRadialPhysical
open Set Filter MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology Interval ENNReal
namespace Falconer
noncomputable section
variable {X : Type*} [MeasurableSpace X]
def graphRadialCutoffConstant (J : ℕ) : ℝ :=
  ∫ t in (1/4:ℝ)..4, ‖iteratedDeriv J (fun t => (graphShellBump t:ℂ)) t‖
theorem graphRadialCutoffConstant_nonneg (J : ℕ) : 0 ≤ graphRadialCutoffConstant J :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
theorem rejectedGraph_actual_radial_cutoff_uniform
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    (J : ℕ) :
    ∀ {R τ S₀ B : ℝ}, 0 < R → 0 < τ → 0 ≤ B → τ < |S₀| →
      ∀ (S : X → ℝ) (A : X → ℂ), Measurable S → Measurable A →
      (∀ z, ‖A z‖ ≤ B) → (∀ᵐ z ∂μ.restrict s, |S z-S₀| ≤ τ/2) →
      ‖∫ p in s ×ˢ Ioc (1/4:ℝ) 4,
        Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ)) *
          (graphShellBump p.2:ℂ)*A p.1 ∂(μ.prod volume)‖ ≤
        μ.real s * (B*graphRadialCutoffConstant J/(R*(τ/2))^J) := by
  let f : ℝ → ℂ := fun t => (graphShellBump t:ℂ)
  let g := fun j => iteratedDeriv j f
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp graphShellBump.contDiff
  let C := graphRadialCutoffConstant J
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  intro R τ S₀ B hR hτ hB hfail S A hS hA hAb hP
  have hc (n : ℕ) : ContinuousOn (g n) [[(1/4:ℝ),4]] :=
    (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).continuousOn
  have hd (n : ℕ) (x : ℝ) (_ : x ∈ Ioo (min (1/4:ℝ) 4) (max (1/4:ℝ) 4)) :
      HasDerivAt (g n) (g (n+1) x) x := by
    dsimp [g]
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast (show (n:ℕ∞) < ⊤ from ENat.coe_lt_top n))) x).hasDerivAt
  have hz (n : ℕ) : g n (1/4) = 0 ∧ g n 4 = 0 :=
    ⟨graphShellBump_deriv_zero _ (Or.inl rfl) n,graphShellBump_deriv_zero _ (Or.inr rfl) n⟩
  have hI : IntegrableOn (fun p : X × ℝ =>
      Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))*g 0 p.2*A p.1)
      (s ×ˢ Ioc (1/4:ℝ) 4) (μ.prod volume) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
    letI : IsFiniteMeasure (volume.restrict (Ioc (1/4:ℝ) 4)) :=
      ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
    have hmeas : Measurable (fun p : X × ℝ =>
      Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))*g 0 p.2*A p.1) := by
      have hm : Measurable (fun p : X × ℝ => (((R*S p.1:ℝ):ℂ)*Complex.I)) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hS.comp measurable_fst))).mul measurable_const
      exact ((Complex.continuous_exp.measurable.comp (hm.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).mul
        ((hf.continuous_iteratedDeriv 0 (by simp)).measurable.comp measurable_snd)).mul (hA.comp measurable_fst)
    apply (integrable_const B).mono' hmeas.aestronglyMeasurable
    filter_upwards [] with p
    rw [norm_mul,norm_mul]
    have hn : ‖Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))‖ = 1 := by
      rw [show (((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ) = ((R*S p.1*p.2:ℝ):ℂ)*Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hn,one_mul]
    have hnorm : ‖g 0 p.2‖ ≤ 1 := by
      simp only [g,iteratedDeriv_zero,f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg graphShellBump.nonneg]
      exact graphShellBump.le_one
    exact (mul_le_mul hnorm (hAb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  have H := rejectedGraph_radial_integral μ hs (by norm_num : (1/4:ℝ) ≤ 4) hR hτ hfail hC hB
    S A g hc hd hz J (le_rfl : (∫ t in (1/4:ℝ)..4, ‖g J t‖) ≤ C)
    (hP.mono (fun z hz => ⟨hz,hAb z⟩)) hI
  simpa [g,f,C] using H



variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem actualGraph_radial_rejection_kernel_uniform {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcS : Convex ℝ S) (hdom : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U) :
    ∃ M ≥ (0:ℝ), ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
      [IsFiniteMeasure μ] (J : ℕ),
      ∀ e∈I, ∀ q₁₀ q₂₀ : DirectionSphere E,
      ∀ x₁₀ y₁₀ x₂₀ y₂₀ : S,
      ∀ (q₁ q₂ : Z→DirectionSphere E) (x₁ y₁ x₂ y₂ : Z→S) (amp : Z→ℂ),
      Measurable q₁ → Measurable q₂ → Measurable x₁ → Measurable y₁ →
      Measurable x₂ → Measurable y₂ → Measurable amp →
      ∀ {R τ s ρ₁ ρ₂ δ₁ δ₂ B : ℝ}, 0 < R → 0 < τ →
      0 ≤ s → 0 ≤ ρ₁ → 0 ≤ ρ₂ → 0 ≤ δ₁ → 0 ≤ δ₂ → 0 ≤ B →
      (∀ z, ‖amp z‖ ≤ B) →
      ‖e • (x₁₀:E)-e • (y₁₀:E)‖≤ρ₁ →
      ‖e • (x₂₀:E)-e • (y₂₀:E)‖≤ρ₂ →
      M*(4*s+ρ₁*δ₁+ρ₂*δ₂)≤τ/2 →
      τ < |actualGraphScalarSum ψ e q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀| →
      (∀ᵐ z ∂μ,
        dist (q₁ z) q₁₀ ≤ δ₁ ∧ dist (q₂ z) q₂₀ ≤ δ₂ ∧
        ‖e • (x₁ z:E)-e • (x₁₀:E)‖≤s ∧
        ‖e • (y₁ z:E)-e • (y₁₀:E)‖≤s ∧
        ‖e • (x₂ z:E)-e • (x₂₀:E)‖≤s ∧
        ‖e • (y₂ z:E)-e • (y₂₀:E)‖≤s) →
      ‖∫ p in (univ:Set Z) ×ˢ Ioc (1/4:ℝ) 4,
        Complex.exp ((((R*actualGraphScalarSum ψ e (q₁ p.1) (q₂ p.1)
          (x₁ p.1) (y₁ p.1) (x₂ p.1) (y₂ p.1):ℝ):ℂ)*Complex.I)*(p.2:ℂ)) *
            (graphShellBump p.2:ℂ)*amp p.1 ∂(μ.prod volume)‖ ≤
        μ.real univ*(B*graphRadialCutoffConstant J/(R*(τ/2))^J) := by
  obtain ⟨M,hM,HM⟩ := actualRejected_scalar_physical_nonconvex hU hψ hI
    (isCompact_sphere (0:E) 1) hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro Z iZ μ iμ J
  intro e he q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀ q₁ q₂ x₁ y₁ x₂ y₂ amp
    hq₁ hq₂ hx₁ hy₁ hx₂ hy₂ hAmp R τ s ρ₁ ρ₂ δ₁ δ₂ B hR hτ hs hρ₁ hρ₂ hδ₁ hδ₂ hB
    hAb hpair₁ hpair₂ hbudget hfail hclose
  let P₀ := actualGraphScalarSum ψ e q₁₀ q₂₀ x₁₀ y₁₀ x₂₀ y₂₀
  let P := fun z : Z => actualGraphScalarSum ψ e (q₁ z) (q₂ z) (x₁ z) (y₁ z) (x₂ z) (y₂ z)
  have hcont := actualGraphPhysicalScalar_continuous hU hψ (hdom e he)
  have hMeas : Measurable P := by
    exact ((hcont.measurable.comp (hq₁.prodMk hx₁)).sub (hcont.measurable.comp (hq₁.prodMk hy₁))).add
      ((hcont.measurable.comp (hq₂.prodMk hx₂)).sub (hcont.measurable.comp (hq₂.prodMk hy₂)))
  have hP : ∀ᵐ z ∂μ.restrict (univ:Set Z), |P z-P₀|≤τ/2 := by
    rw [Measure.restrict_univ]
    filter_upwards [hclose] with z hz
    rcases hz with ⟨hq₁z,hq₂z,hx₁z,hy₁z,hx₂z,hy₂z⟩
    have h₁ := HM e he (q₁ z:E) (q₁ z).property (q₁₀:E) q₁₀.property
      (x₁ z:E) (x₁ z).property (y₁ z:E) (y₁ z).property
      (x₁₀:E) x₁₀.property (y₁₀:E) y₁₀.property
    have h₂ := HM e he (q₂ z:E) (q₂ z).property (q₂₀:E) q₂₀.property
      (x₂ z:E) (x₂ z).property (y₂ z:E) (y₂ z).property
      (x₂₀:E) x₂₀.property (y₂₀:E) y₂₀.property
    have hq₁' : ‖(q₁ z:E)-(q₁₀:E)‖≤δ₁ := by rw [← dist_eq_norm]; exact hq₁z
    have hq₂' : ‖(q₂ z:E)-(q₂₀:E)‖≤δ₂ := by rw [← dist_eq_norm]; exact hq₂z
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hx₁z hy₁z)
        (mul_le_mul hpair₁ hq₁' (norm_nonneg _) hρ₁)) hM)
    have h₂' := h₂.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hx₂z hy₂z)
        (mul_le_mul hpair₂ hq₂' (norm_nonneg _) hρ₂)) hM)
    dsimp [P,P₀,actualGraphScalarSum]
    rw [show
      (actualGraphPhysicalScalar ψ e (q₁ z) (x₁ z)-actualGraphPhysicalScalar ψ e (q₁ z) (y₁ z)+
        (actualGraphPhysicalScalar ψ e (q₂ z) (x₂ z)-actualGraphPhysicalScalar ψ e (q₂ z) (y₂ z)))-
      (actualGraphPhysicalScalar ψ e q₁₀ x₁₀-actualGraphPhysicalScalar ψ e q₁₀ y₁₀+
        (actualGraphPhysicalScalar ψ e q₂₀ x₂₀-actualGraphPhysicalScalar ψ e q₂₀ y₂₀)) =
      ((actualGraphPhysicalScalar ψ e (q₁ z) (x₁ z)-actualGraphPhysicalScalar ψ e (q₁ z) (y₁ z))-
        (actualGraphPhysicalScalar ψ e q₁₀ x₁₀-actualGraphPhysicalScalar ψ e q₁₀ y₁₀))+
      ((actualGraphPhysicalScalar ψ e (q₂ z) (x₂ z)-actualGraphPhysicalScalar ψ e (q₂ z) (y₂ z))-
        (actualGraphPhysicalScalar ψ e q₂₀ x₂₀-actualGraphPhysicalScalar ψ e q₂₀ y₂₀)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add h₁' h₂').trans ?_)
    linarith
  exact rejectedGraph_actual_radial_cutoff_uniform μ (s:=(univ:Set Z)) (measure_lt_top μ _) J hR hτ hB hfail P amp hMeas hAmp hAb hP

end
end Falconer
