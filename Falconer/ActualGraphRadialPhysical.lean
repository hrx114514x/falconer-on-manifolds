import Falconer.ActualRetainedSphereMask
import Falconer.ActualGraphRejectionIntegral
import Falconer.ActualRejectedRadialDrift

/-! True signed scalar radial rejection on the full compact angular
sphere. The previously proved compact nonconvex mixed estimate avoids
extending the eikonal phase through the singular zero direction. -/
open Set Filter MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology Interval ENNReal
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def actualGraphPhysicalScalar (ψ : ℝ × (E × E) → ℝ)
    (e : ℝ) (q x : E) : ℝ := e * ψ (e,(q,x))

/-- Actual paired scalar phase transfer, uniform on any compact
angular subset, including the full sphere, and compact zoom interval. -/
theorem actualRejected_scalar_physical_nonconvex {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {Q S : Set E} (hI : IsCompact I) (hQ : IsCompact Q)
    (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ a∈Q, ∀ x∈S, (e,(a,x))∈U) :
    ∃ C ≥ (0:ℝ), ∀ e∈I, ∀ a∈Q, ∀ a₀∈Q,
      ∀ x∈S, ∀ y∈S, ∀ x₀∈S, ∀ y₀∈S,
      |(actualGraphPhysicalScalar ψ e a x-actualGraphPhysicalScalar ψ e a y)-
        (actualGraphPhysicalScalar ψ e a₀ x₀-actualGraphPhysicalScalar ψ e a₀ y₀)| ≤
        C*(‖e • x-e • x₀‖+‖e • y-e • y₀‖+
          ‖e • x₀-e • y₀‖*‖a-a₀‖) := by
  let M : (ℝ × E) × E → ℝ × (E × E) := fun p => (p.1.1,(p.1.2,p.2))
  have hM : ContDiff ℝ ∞ M := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  let G : (ℝ × E) × E → ℝ := fun p => ψ (M p)
  let O := M ⁻¹' U
  have hO : IsOpen O := hU.preimage hM.continuous
  have hG : ContDiffOn ℝ ∞ G O := hψ.comp hM.contDiffOn (fun _ h => h)
  have hsub : (I ×ˢ Q) ×ˢ S ⊆ O := fun p hp =>
    hdom p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2
  obtain ⟨C,hC,HC⟩ := compact_spatial_difference_le hO hG (hI.prod hQ) hS hcS hsub
  obtain ⟨D,hD,HD⟩ := compact_mixed_difference_nonconvex hO hG (hI.prod hQ) hS hcS hsub
  let B := max C D
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro e he a ha a₀ ha₀ x hx y hy x₀ hx₀ y₀ hy₀
  let L := fun p : E => G ((e,a),p)
  let L₀ := fun p : E => G ((e,a₀),p)
  have h₁ := HC (e,a) ⟨he,ha⟩ x hx x₀ hx₀
  have h₂ := HC (e,a) ⟨he,ha⟩ y hy y₀ hy₀
  have h₃ := HD (e,a) ⟨he,ha⟩ (e,a₀) ⟨he,ha₀⟩ x₀ hx₀ y₀ hy₀
  change ‖(L x₀-L y₀)-(L₀ x₀-L₀ y₀)‖ ≤ _ at h₃
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h₃
  have heq : (L x-L y)-(L₀ x₀-L₀ y₀) =
      ((L x-L x₀)-(L y-L y₀))+((L x₀-L y₀)-(L₀ x₀-L₀ y₀)) := by abel
  have hdist : ‖(L x-L y)-(L₀ x₀-L₀ y₀)‖ ≤
      B*(‖x-x₀‖+‖y-y₀‖+‖x₀-y₀‖*‖a-a₀‖) := by
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans (by
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg (x-x₀)),
        mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg (y-y₀)),
        mul_le_mul_of_nonneg_right (le_max_right C D) (mul_nonneg (norm_nonneg (x₀-y₀)) (norm_nonneg (a-a₀)))])
  change ‖(e • L x-e • L y)-(e • L₀ x₀-e • L₀ y₀)‖ ≤ _
  simp only [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans_eq (by ring)

def actualGraphScalarSum (ψ : ℝ × (E × E) → ℝ) (e : ℝ)
    (q₁ q₂ x₁ y₁ x₂ y₂ : E) : ℝ :=
  (actualGraphPhysicalScalar ψ e q₁ x₁-actualGraphPhysicalScalar ψ e q₁ y₁)+
  (actualGraphPhysicalScalar ψ e q₂ x₂-actualGraphPhysicalScalar ψ e q₂ y₂)

/-- On the genuine compact phase collar, the actual scalar phase
is continuous as a function of the angular and spatial subtypes. -/
theorem actualGraphPhysicalScalar_continuous {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {S : Set E} {e : ℝ}
    (hdom : ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U) :
    Continuous (fun p : DirectionSphere E × S =>
      actualGraphPhysicalScalar ψ e (p.1:E) (p.2:E)) := by
  let M : DirectionSphere E × S → ℝ × (E × E) := fun p => (e,((p.1:E),(p.2:E)))
  have hM : Continuous M := continuous_const.prodMk
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hm : ∀ p, M p∈U := fun p => hdom p.1 p.1.property p.2 p.2.property
  have hc : Continuous (fun p => ψ (M p)) := continuous_iff_continuousAt.mpr fun p =>
    (hψ.continuousOn.continuousAt (hU.mem_nhds (hm p))).comp hM.continuousAt
  exact continuous_const.mul hc

/-- Actual whole radial-rejected physical graph kernel, with arbitrary
original held measure (in particular the genuine angle×four-point
product). The failed fixed centre scalar test and genuine physical
cap/cell diameters imply the complete radial IBP bound. No independent
phase closeness or scalar smooth extension premise remains. -/
theorem actualGraph_radial_rejection_kernel {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcS : Convex ℝ S) (hdom : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U) :
    ∃ M ≥ (0:ℝ), ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
      [IsFiniteMeasure μ] (J : ℕ),
      ∃ C ≥ (0:ℝ), ∀ e∈I, ∀ q₁₀ q₂₀ : DirectionSphere E,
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
        μ.real univ*(B*C/(R*(τ/2))^J) := by
  obtain ⟨M,hM,HM⟩ := actualRejected_scalar_physical_nonconvex hU hψ hI
    (isCompact_sphere (0:E) 1) hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro Z iZ μ iμ J
  obtain ⟨C,hC,HC⟩ := rejectedGraph_actual_radial_cutoff μ
    (s:=(univ:Set Z)) (measure_lt_top μ _) J
  refine ⟨C,hC,?_⟩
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
  exact HC hR hτ hB hfail P amp hMeas hAmp hAb hP

end
end Falconer
