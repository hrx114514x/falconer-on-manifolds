import Falconer.ActualGraphRadialPhysical
import Falconer.IntegratedEdgeKernel

open Set MeasureTheory
open scoped ComplexConjugate ContDiff
namespace Falconer
noncomputable section

/-- Exact measure-preserving exchange of radial and held spatial blocks. -/
theorem integral_middle_swap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (α : Measure A) (β : Measure B) (γ : Measure C)
    [SFinite α] [SFinite β] [SFinite γ] (f : (A × C) × B → ℂ) :
    (∫ p : (A × B) × C, f ((p.1.1,p.2),p.1.2) ∂(α.prod β).prod γ) =
      ∫ p : (A × C) × B, f p ∂(α.prod γ).prod β := by
  let F : (A × B) × C ≃ᵐ A × (B × C) := MeasurableEquiv.prodAssoc
  let G : A × (B × C) ≃ᵐ A × (C × B) :=
    (MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm
  let H : A × (C × B) ≃ᵐ (A × C) × B := MeasurableEquiv.prodAssoc.symm
  have hF : MeasurePreserving F ((α.prod β).prod γ) (α.prod (β.prod γ)) :=
    measurePreserving_prodAssoc α β γ
  have hG : MeasurePreserving G (α.prod (β.prod γ)) (α.prod (γ.prod β)) :=
    (MeasurePreserving.id α).prod (Measure.measurePreserving_swap (μ := β) (ν := γ))
  have hH : MeasurePreserving H (α.prod (γ.prod β)) ((α.prod γ).prod β) :=
    (measurePreserving_prodAssoc α γ β).symm MeasurableEquiv.prodAssoc
  let L := (F.trans G).trans H
  have hp : MeasurePreserving L ((α.prod β).prod γ) ((α.prod γ).prod β) :=
    (hF.trans hG).trans hH
  exact hp.integral_comp L.measurableEmbedding f

/-- Fubini for the actual four child transforms, before oscillator
estimation. Spatial quadruples are held together with both angles. -/
theorem graph_four_transform_middle_swap
    {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    (α : Measure A) (β : Measure B)
    (μ₁ μ₂ ν₁ ν₂ : Measure X)
    [SFinite α] [SFinite β] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (w : A × B → ℂ) (f₁ f₂ g₁ g₂ : A × B → X → ℂ)
    (hi : Integrable (fun q : (A × B) × ((X × X) × (X × X)) =>
      w q.1 * ((f₁ q.1 q.2.1.1 * f₂ q.1 q.2.1.2) *
        conj (g₁ q.1 q.2.2.1 * g₂ q.1 q.2.2.2)))
      ((α.prod β).prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂)))) :
    (∫ p, w p * (((∫ x, f₁ p x ∂μ₁) * (∫ x, f₂ p x ∂μ₂)) *
      conj ((∫ x, g₁ p x ∂ν₁) * (∫ x, g₂ p x ∂ν₂))) ∂α.prod β) =
    ∫ z : (A × ((X × X) × (X × X))) × B,
      w (z.1.1,z.2) * ((f₁ (z.1.1,z.2) z.1.2.1.1 * f₂ (z.1.1,z.2) z.1.2.1.2) *
        conj (g₁ (z.1.1,z.2) z.1.2.2.1 * g₂ (z.1.1,z.2) z.1.2.2.2))
        ∂(α.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))).prod β := by
  let F (q : (A × B) × ((X × X) × (X × X))) :=
    w q.1 * ((f₁ q.1 q.2.1.1*f₂ q.1 q.2.1.2) * conj (g₁ q.1 q.2.2.1*g₂ q.1 q.2.2.2))
  calc
    _ = ∫ p, ∫ z, F (p,z) ∂(μ₁.prod μ₂).prod (ν₁.prod ν₂) ∂α.prod β := by
      apply integral_congr_ae
      filter_upwards with p
      dsimp only [F]
      rw [integral_const_mul, integral_prod_mul
        (fun v : X × X => f₁ p v.1*f₂ p v.2)
        (fun v : X × X => conj (g₁ p v.1*g₂ p v.2)), integral_conj]
      rw [integral_prod_mul, integral_prod_mul]
    _ = ∫ z, F z ∂(α.prod β).prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) :=
      (integral_prod F hi).symm
    _ = _ := integral_middle_swap α β ((μ₁.prod μ₂).prod (ν₁.prod ν₂))
      (fun z => F ((z.1.1,z.2),z.1.2))

open scoped ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev ActualGraphAngles (E : Type) [NormedAddCommGroup E] :=
  DirectionSphere E × DirectionSphere E
abbrev ActualGraphPoints {E : Type} (S : Set E) := (S × S) × (S × S)

def actualGraphEndpoint (ψ : ℝ × (E × E) → ℝ) (e R : ℝ) {S : Set E}
    (b : DirectionSphere E → S → ℂ) (q : DirectionSphere E) (t : ℝ) (x : S) : ℂ :=
  Complex.exp ((((R*t*actualGraphPhysicalScalar ψ e q x:ℝ):ℂ)*Complex.I))*b q x

def actualGraphPairAmplitude {S : Set E} (w : ActualGraphAngles E → ℂ)
    (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (q : ActualGraphAngles E) (x : ActualGraphPoints S) : ℂ :=
  w q * ((b₁ q.1 x.1.1*b₂ q.2 x.1.2) * conj (c₁ q.1 x.2.1*c₂ q.2 x.2.2))

def actualGraphFourTransforms {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (α : Measure (ActualGraphAngles E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ) : ℂ :=
  ∫ p : ActualGraphAngles E × ℝ,
    ((graphShellBump p.2:ℂ)*w p.1) *
      (((∫ x, actualGraphEndpoint ψ e R b₁ p.1.1 p.2 x ∂μ₁) *
        (∫ x, actualGraphEndpoint ψ e R b₂ p.1.2 p.2 x ∂μ₂)) *
        conj ((∫ x, actualGraphEndpoint ψ e R c₁ p.1.1 p.2 x ∂ν₁) *
          (∫ x, actualGraphEndpoint ψ e R c₂ p.1.2 p.2 x ∂ν₂)))
    ∂α.prod (volume.restrict (Ioc (1/4:ℝ) 4))

def actualGraphFourKernel {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (z : (ActualGraphAngles E × ActualGraphPoints S) × ℝ) : ℂ :=
  Complex.exp ((((R*actualGraphScalarSum ψ e z.1.1.1 z.1.1.2
      z.1.2.1.1 z.1.2.2.1 z.1.2.1.2 z.1.2.2.2:ℝ):ℂ)*Complex.I)*(z.2:ℂ)) *
    (graphShellBump z.2:ℂ)*actualGraphPairAmplitude w b₁ b₂ c₁ c₂ z.1.1 z.1.2

theorem actualGraph_four_expand {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (q : ActualGraphAngles E) (t : ℝ) (x : ActualGraphPoints S) :
    ((graphShellBump t:ℂ)*w q) *
      ((actualGraphEndpoint ψ e R b₁ q.1 t x.1.1 * actualGraphEndpoint ψ e R b₂ q.2 t x.1.2) *
      conj (actualGraphEndpoint ψ e R c₁ q.1 t x.2.1 * actualGraphEndpoint ψ e R c₂ q.2 t x.2.2)) =
    actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂ ((q,x),t) := by
  simp only [actualGraphEndpoint,actualGraphFourKernel,actualGraphPairAmplitude,map_mul]
  let P₁ := R*t*actualGraphPhysicalScalar ψ e q.1 x.1.1
  let P₂ := R*t*actualGraphPhysicalScalar ψ e q.2 x.1.2
  let P₃ := R*t*actualGraphPhysicalScalar ψ e q.1 x.2.1
  let P₄ := R*t*actualGraphPhysicalScalar ψ e q.2 x.2.2
  have h := four_phase_mul_conj P₁ P₂ P₃ P₄
  rw [map_mul] at h
  have hphase : (((((P₁-P₃)+(P₂-P₄):ℝ):ℂ)*Complex.I)) =
      (((R*actualGraphScalarSum ψ e q.1 q.2 x.1.1 x.2.1 x.1.2 x.2.2:ℝ):ℂ)*Complex.I)*(t:ℂ) := by
    dsimp [P₁,P₂,P₃,P₄,actualGraphScalarSum]
    push_cast
    ring
  rw [hphase] at h
  rw [← h]
  dsimp [P₁,P₂,P₃,P₄]
  ring

/-- Fubini turns the original four Fourier transforms into the true
paired physical graph phase and four-mask amplitude. -/
theorem actualGraphFourTransforms_eq_kernel {S : Set E}
    (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (α : Measure (ActualGraphAngles E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
    [IsFiniteMeasure α] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (hi : Integrable (fun z : (ActualGraphAngles E × ℝ) × ActualGraphPoints S =>
      actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂ ((z.1.1,z.2),z.1.2))
      ((α.prod (volume.restrict (Ioc (1/4:ℝ) 4))).prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂)))) :
    actualGraphFourTransforms ψ e R α μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ =
      ∫ z, actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂ z
        ∂(α.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))).prod (volume.restrict (Ioc (1/4:ℝ) 4)) := by
  let f₁ (p : ActualGraphAngles E × ℝ) := actualGraphEndpoint ψ e R b₁ p.1.1 p.2
  let f₂ (p : ActualGraphAngles E × ℝ) := actualGraphEndpoint ψ e R b₂ p.1.2 p.2
  let g₁ (p : ActualGraphAngles E × ℝ) := actualGraphEndpoint ψ e R c₁ p.1.1 p.2
  let g₂ (p : ActualGraphAngles E × ℝ) := actualGraphEndpoint ψ e R c₂ p.1.2 p.2
  let W (p : ActualGraphAngles E × ℝ) := (graphShellBump p.2:ℂ)*w p.1
  have H (p : ActualGraphAngles E × ℝ) (x : ActualGraphPoints S) :
    W p*((f₁ p x.1.1*f₂ p x.1.2)*conj (g₁ p x.2.1*g₂ p x.2.2)) =
      actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂ ((p.1,x),p.2) :=
    actualGraph_four_expand ψ e R w b₁ b₂ c₁ c₂ p.1 p.2 x
  unfold actualGraphFourTransforms
  calc
    _ = ∫ z : (ActualGraphAngles E × ActualGraphPoints S) × ℝ,
      W (z.1.1,z.2)*((f₁ (z.1.1,z.2) z.1.2.1.1*f₂ (z.1.1,z.2) z.1.2.1.2) *
        conj (g₁ (z.1.1,z.2) z.1.2.2.1*g₂ (z.1.1,z.2) z.1.2.2.2))
      ∂(α.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))).prod (volume.restrict (Ioc (1/4:ℝ) 4)) := by
        exact graph_four_transform_middle_swap α (volume.restrict (Ioc (1/4:ℝ) 4))
          μ₁ μ₂ ν₁ ν₂ W f₁ f₂ g₁ g₂ (by simpa only [H] using hi)
    _ = _ := by apply integral_congr_ae; filter_upwards with z; exact H (z.1.1,z.2) z.1.2

theorem actualGraphPairAmplitude_measurable {S : Set E}
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (hw : Measurable w)
    (hb₁ : Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2))
    (hc₁ : Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2))
    (hc₂ : Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2)) :
    Measurable (fun p : ActualGraphAngles E × ActualGraphPoints S =>
      actualGraphPairAmplitude w b₁ b₂ c₁ c₂ p.1 p.2) := by
  unfold actualGraphPairAmplitude
  apply (hw.comp measurable_fst).mul
  apply Measurable.mul
  · exact (hb₁.comp (by fun_prop : Measurable (fun p : ActualGraphAngles E × ActualGraphPoints S => (p.1.1,p.2.1.1)))).mul
      (hb₂.comp (by fun_prop : Measurable (fun p : ActualGraphAngles E × ActualGraphPoints S => (p.1.2,p.2.1.2))))
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.measurable.comp
      ((hc₁.comp (by fun_prop : Measurable (fun p : ActualGraphAngles E × ActualGraphPoints S => (p.1.1,p.2.2.1)))).mul
        (hc₂.comp (by fun_prop : Measurable (fun p : ActualGraphAngles E × ActualGraphPoints S => (p.1.2,p.2.2.2)))))

theorem actualGraphFourKernel_measurable {S : Set E}
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (e R : ℝ)
    (hdom : ∀ a∈Metric.sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (hw : Measurable w)
    (hb₁ : Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2))
    (hc₁ : Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2))
    (hc₂ : Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2)) :
    Measurable (actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂) := by
  let Z := (ActualGraphAngles E × ActualGraphPoints S) × ℝ
  have H := (actualGraphPhysicalScalar_continuous hU hψ hdom).measurable
  have h₁ : Measurable (fun z : Z => actualGraphPhysicalScalar ψ e z.1.1.1 z.1.2.1.1) :=
    H.comp (by fun_prop : Measurable (fun z : Z => (z.1.1.1,z.1.2.1.1)))
  have h₂ : Measurable (fun z : Z => actualGraphPhysicalScalar ψ e z.1.1.2 z.1.2.1.2) :=
    H.comp (by fun_prop : Measurable (fun z : Z => (z.1.1.2,z.1.2.1.2)))
  have h₃ : Measurable (fun z : Z => actualGraphPhysicalScalar ψ e z.1.1.1 z.1.2.2.1) :=
    H.comp (by fun_prop : Measurable (fun z : Z => (z.1.1.1,z.1.2.2.1)))
  have h₄ : Measurable (fun z : Z => actualGraphPhysicalScalar ψ e z.1.1.2 z.1.2.2.2) :=
    H.comp (by fun_prop : Measurable (fun z : Z => (z.1.1.2,z.1.2.2.2)))
  have hP : Measurable (fun z : Z => actualGraphScalarSum ψ e z.1.1.1 z.1.1.2
      z.1.2.1.1 z.1.2.2.1 z.1.2.1.2 z.1.2.2.2) :=
    (h₁.sub h₃).add (h₂.sub h₄)
  have hExp : Measurable (fun z : Z => Complex.exp ((((R*actualGraphScalarSum ψ e z.1.1.1 z.1.1.2 z.1.2.1.1 z.1.2.2.1 z.1.2.1.2 z.1.2.2.2:ℝ):ℂ)*Complex.I)*(z.2:ℂ))) := Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hP)).mul measurable_const).mul
       (Complex.continuous_ofReal.measurable.comp (measurable_snd : Measurable (fun z : Z => z.2))))
  exact (hExp.mul (Complex.continuous_ofReal.measurable.comp
    (graphShellBump.continuous.measurable.comp measurable_snd))).mul
      ((actualGraphPairAmplitude_measurable w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂).comp measurable_fst)

theorem actualGraphPairAmplitude_norm_le {S : Set E}
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (hw : ∀ q, ‖w q‖ ≤ 1) (hb₁ : ∀ q x, ‖b₁ q x‖ ≤ 1)
    (hb₂ : ∀ q x, ‖b₂ q x‖ ≤ 1) (hc₁ : ∀ q x, ‖c₁ q x‖ ≤ 1)
    (hc₂ : ∀ q x, ‖c₂ q x‖ ≤ 1) (q : ActualGraphAngles E) (x : ActualGraphPoints S) :
    ‖actualGraphPairAmplitude w b₁ b₂ c₁ c₂ q x‖ ≤ 1 := by
  simp only [actualGraphPairAmplitude,norm_mul,Complex.norm_conj]
  calc
    _ ≤ 1*((1:ℝ)*1*((1:ℝ)*1)) :=
      mul_le_mul (hw _) (mul_le_mul (mul_le_mul (hb₁ _ _) (hb₂ _ _) (norm_nonneg _) zero_le_one)
        (mul_le_mul (hc₁ _ _) (hc₂ _ _) (norm_nonneg _) zero_le_one) (by positivity) (by positivity))
        (by positivity) zero_le_one
    _ = _ := by norm_num

theorem actualGraphFourKernel_norm_le {S : Set E} (ψ : ℝ × (E × E) → ℝ) (e R : ℝ)
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (hw : ∀ q, ‖w q‖ ≤ 1) (hb₁ : ∀ q x, ‖b₁ q x‖ ≤ 1)
    (hb₂ : ∀ q x, ‖b₂ q x‖ ≤ 1) (hc₁ : ∀ q x, ‖c₁ q x‖ ≤ 1)
    (hc₂ : ∀ q x, ‖c₂ q x‖ ≤ 1) (p : (ActualGraphAngles E × ActualGraphPoints S) × ℝ) :
    ‖actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂ p‖ ≤ 1 := by
  rw [actualGraphFourKernel, norm_mul,norm_mul,mul_right_comm _ Complex.I,
    ← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg graphShellBump.nonneg]
  exact (mul_le_mul graphShellBump.le_one
    (actualGraphPairAmplitude_norm_le w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂ _ _) (norm_nonneg _) zero_le_one).trans_eq (by norm_num)

/-- Bounded measurable actual endpoint masks give precisely the Fubini
integrability needed by the original four transforms. -/
theorem actualGraphFourTransforms_eq_kernel_of_masks {S : Set E}
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) (e R : ℝ)
    (hdom : ∀ a∈Metric.sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (α : Measure (ActualGraphAngles E)) (μ₁ μ₂ ν₁ ν₂ : Measure S)
    [IsFiniteMeasure α] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (w : ActualGraphAngles E → ℂ) (b₁ b₂ c₁ c₂ : DirectionSphere E → S → ℂ)
    (hw : Measurable w)
    (hb₁ : Measurable (fun p : DirectionSphere E × S => b₁ p.1 p.2))
    (hb₂ : Measurable (fun p : DirectionSphere E × S => b₂ p.1 p.2))
    (hc₁ : Measurable (fun p : DirectionSphere E × S => c₁ p.1 p.2))
    (hc₂ : Measurable (fun p : DirectionSphere E × S => c₂ p.1 p.2))
    (hwB : ∀ q, ‖w q‖ ≤ 1) (hb₁B : ∀ q x, ‖b₁ q x‖ ≤ 1)
    (hb₂B : ∀ q x, ‖b₂ q x‖ ≤ 1) (hc₁B : ∀ q x, ‖c₁ q x‖ ≤ 1)
    (hc₂B : ∀ q x, ‖c₂ q x‖ ≤ 1) :
    actualGraphFourTransforms ψ e R α μ₁ μ₂ ν₁ ν₂ w b₁ b₂ c₁ c₂ =
      ∫ z, actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂ z
        ∂(α.prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))).prod (volume.restrict (Ioc (1/4:ℝ) 4)) := by
  apply actualGraphFourTransforms_eq_kernel
  let F (z : (ActualGraphAngles E × ℝ) × ActualGraphPoints S) :=
    actualGraphFourKernel ψ e R w b₁ b₂ c₁ c₂ ((z.1.1,z.2),z.1.2)
  let ρ := (α.prod (volume.restrict (Ioc (1/4:ℝ) 4))).prod ((μ₁.prod μ₂).prod (ν₁.prod ν₂))
  have hF : Measurable F :=
    (actualGraphFourKernel_measurable hU hψ e R hdom w b₁ b₂ c₁ c₂ hw hb₁ hb₂ hc₁ hc₂).comp
      (by fun_prop)
  have hf : IntegrableOn F (univ : Set ((ActualGraphAngles E × ℝ) × ActualGraphPoints S)) ρ :=
    Measure.integrableOn_of_bounded (measure_ne_top ρ _) hF.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => actualGraphFourKernel_norm_le ψ e R w b₁ b₂ c₁ c₂
        hwB hb₁B hb₂B hc₁B hc₂B ((z.1.1,z.2),z.1.2)))
  exact integrableOn_univ.mp hf

end
end Falconer
