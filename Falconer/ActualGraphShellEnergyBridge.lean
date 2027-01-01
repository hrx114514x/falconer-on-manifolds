import Falconer.ActualGraphFourTransform
import Falconer.ActualGraphEnergyAssembly

open Set MeasureTheory
open scoped ComplexConjugate ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The radial window belongs to the actual positive parameter measure,
so the angular cap partition still sums to one in the graph energy. -/
def actualGraphParameterMeasure (α : Measure (ActualGraphAngles E)) :
    Measure (ActualGraphAngles E × ℝ) :=
  (α.prod (volume.restrict (Ioc (1/4:ℝ) 4))).withDensity
    (fun p => ENNReal.ofReal (graphShellBump p.2))

theorem actualGraphParameterMeasure_finite (α : Measure (ActualGraphAngles E)) [IsFiniteMeasure α] :
    IsFiniteMeasure (actualGraphParameterMeasure α) := by
  constructor
  rw [actualGraphParameterMeasure,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have h := lintegral_mono (μ := α.prod (volume.restrict (Ioc (1/4:ℝ) 4)))
    (show ∀ p : ActualGraphAngles E × ℝ, ENNReal.ofReal (graphShellBump p.2) ≤ (1:ℝ≥0∞) from
      fun p => by simpa using ENNReal.ofReal_le_ofReal (graphShellBump.le_one (x:=p.2)))
  exact h.trans_lt (by simp)

def actualGraphChild {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (μ₁ μ₂ : Measure S) (b₁ b₂ : DirectionSphere E → S → ℂ)
    (p : ActualGraphAngles E × ℝ) : ℂ :=
  (∫ x, actualGraphEndpoint ψ e R b₁ p.1.1 p.2 x ∂μ₁) *
  (∫ x, actualGraphEndpoint ψ e R b₂ p.1.2 p.2 x ∂μ₂)

theorem actualGraphFourTransforms_eq_graph_edge {S : Set E}
    (ψ : ℝ × (E × E) → ℝ) (e R : ℝ) (α : Measure (ActualGraphAngles E))
    (μ₁ μ₂ ν₁ ν₂ : Measure S) (w : ActualGraphAngles E → ℂ)
    (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ) :
    actualGraphFourTransforms ψ e R α μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ =
      ∫ p, w p.1 * (actualGraphChild ψ e R μ₁ μ₂ b₁ b₂ p *
        conj (actualGraphChild ψ e R ν₁ ν₂ c₁ c₂ p)) ∂actualGraphParameterMeasure α := by
  have hd : Measurable (fun p : ActualGraphAngles E × ℝ => ENNReal.ofReal (graphShellBump p.2)) :=
    ENNReal.measurable_ofReal.comp (graphShellBump.continuous.measurable.comp measurable_snd)
  rw [actualGraphParameterMeasure, integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top))]
  unfold actualGraphFourTransforms actualGraphChild
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal graphShellBump.nonneg,Complex.real_smul]
  ring

theorem actualGraphEndpoint_norm_le {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (b : DirectionSphere E → S → ℂ) (hb : ∀ q x, ‖b q x‖≤1)
    (q : DirectionSphere E) (t : ℝ) (x : S) :
    ‖actualGraphEndpoint ψ e R b q t x‖≤1 := by
  simpa only [actualGraphEndpoint,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul] using hb q x

theorem actualGraphEndpoint_joint_measurable {S : Set E} {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (e R : ℝ) (hdom : ∀ a∈Metric.sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (b : DirectionSphere E → S → ℂ)
    (hb : Measurable (fun p : DirectionSphere E × S => b p.1 p.2)) :
    Measurable (fun p : (DirectionSphere E × ℝ) × S =>
      actualGraphEndpoint ψ e R b p.1.1 p.1.2 p.2) := by
  have hS := (actualGraphPhysicalScalar_continuous hU hψ hdom).measurable
  have hP : Measurable (fun p : (DirectionSphere E × ℝ) × S =>
      actualGraphPhysicalScalar ψ e p.1.1 p.2) := hS.comp (by fun_prop : Measurable (fun p : (DirectionSphere E × ℝ) × S => (p.1.1,p.2)))
  have he : Measurable (fun p : (DirectionSphere E × ℝ) × S =>
      (((R*p.1.2*actualGraphPhysicalScalar ψ e p.1.1 p.2:ℝ):ℂ)*Complex.I)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_snd.comp measurable_fst)).mul hP)).mul measurable_const
  exact (Complex.continuous_exp.measurable.comp he).mul (hb.comp (by fun_prop : Measurable (fun p : (DirectionSphere E × ℝ) × S => (p.1.1,p.2))))

theorem actualGraphEndpointIntegral_measurable {S : Set E} {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (e R : ℝ) (hdom : ∀ a∈Metric.sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (μ : Measure S) [IsFiniteMeasure μ] (b : DirectionSphere E → S → ℂ)
    (hb : Measurable (fun p : DirectionSphere E × S => b p.1 p.2)) :
    Measurable (fun p : DirectionSphere E × ℝ => ∫ x, actualGraphEndpoint ψ e R b p.1 p.2 x ∂μ) := by
  let F (p : (DirectionSphere E × ℝ) × S) := actualGraphEndpoint ψ e R b p.1.1 p.1.2 p.2
  have hF : Measurable F := actualGraphEndpoint_joint_measurable hU hψ e R hdom b hb
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem actualGraphChild_measurable {S : Set E} {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (e R : ℝ) (hdom : ∀ a∈Metric.sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (μ₁ μ₂ : Measure S) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (b₁ b₂ : DirectionSphere E → S → ℂ)
    (hb₁ : Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2)) :
    Measurable (actualGraphChild ψ e R μ₁ μ₂ b₁ b₂) := by
  let f₁ : DirectionSphere E × ℝ → ℂ := fun p => ∫ x, actualGraphEndpoint ψ e R b₁ p.1 p.2 x ∂μ₁
  let f₂ : DirectionSphere E × ℝ → ℂ := fun p => ∫ x, actualGraphEndpoint ψ e R b₂ p.1 p.2 x ∂μ₂
  let p₁ : ActualGraphAngles E × ℝ → DirectionSphere E × ℝ := fun p => (p.1.1,p.2)
  let p₂ : ActualGraphAngles E × ℝ → DirectionSphere E × ℝ := fun p => (p.1.2,p.2)
  have h₁ : Measurable f₁ := actualGraphEndpointIntegral_measurable hU hψ e R hdom μ₁ b₁ hb₁
  have h₂ : Measurable f₂ := actualGraphEndpointIntegral_measurable hU hψ e R hdom μ₂ b₂ hb₂
  have hp₁ : Measurable p₁ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hp₂ : Measurable p₂ := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  change Measurable (fun p => (f₁ ∘ p₁) p * (f₂ ∘ p₂) p)
  exact (h₁.comp hp₁).mul (h₂.comp hp₂)

theorem actualGraphChild_norm_le {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (μ₁ μ₂ : Measure S) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (b₁ b₂ : DirectionSphere E → S → ℂ)
    (hb₁ : ∀ q x, ‖b₁ q x‖≤1) (hb₂ : ∀ q x, ‖b₂ q x‖≤1)
    (p : ActualGraphAngles E × ℝ) :
    ‖actualGraphChild ψ e R μ₁ μ₂ b₁ b₂ p‖ ≤ μ₁.real univ*μ₂.real univ := by
  unfold actualGraphChild
  rw [norm_mul]
  exact mul_le_mul
    (by simpa only [one_mul] using (norm_integral_le_of_norm_le_const (μ := μ₁) (Filter.Eventually.of_forall (actualGraphEndpoint_norm_le ψ e R b₁ hb₁ p.1.1 p.2))))
    (by simpa only [one_mul] using (norm_integral_le_of_norm_le_const (μ := μ₂) (Filter.Eventually.of_forall (actualGraphEndpoint_norm_le ψ e R b₂ hb₂ p.1.2 p.2))))
    (norm_nonneg _) measureReal_nonneg

end
end Falconer
