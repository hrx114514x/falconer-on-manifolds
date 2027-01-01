import Falconer.ActualIntrinsicCompactCoordinatePair
import Falconer.ActualFrostmanExponentBudget
import Falconer.ActualChargedOriginalBesov
open Set MeasureTheory Metric ChartedSpace
open scoped ENNReal NNReal Manifold
namespace Falconer
noncomputable section
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M] [PreconnectedSpace M]
  [SecondCountableTopology M]

/-- Reduce the common exponent of two original finite laws to the
strict narrow interval used by the even/odd radial bootstrap. -/
theorem actual_frostman_strict_common_exponent
    (d : ℕ) (hd : 2≤d) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) (hs : (d:ℝ)/2<s) (hμ : FrostmanBound μ s) (hν : FrostmanBound ν s) :
    ∃ t : ℝ,(d:ℝ)/2<t ∧ t<(d:ℝ)/2+1/2 ∧ FrostmanBound μ t ∧ FrostmanBound ν t := by
  let t := min ((s+(d:ℝ)/2)/2) ((d:ℝ)/2+1/4)
  have ht : (d:ℝ)/2<t := lt_min (by linarith) (by linarith)
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  have htp : 0<t := by linarith
  have hts : t≤s := (min_le_left _ _).trans (by linarith)
  exact ⟨t,ht,(min_le_right _ _).trans_lt (by linarith),
    hμ.lower_positive_of_finite htp hts,hν.lower_positive_of_finite htp hts⟩

/-- The stronger compact distance-set conclusion (a probability with
positive Besov modulus and Fourier power decay) follows from one
genuine local original probability law in the selected intrinsic
collar. No density or mass is assumed for the global distance set. -/
theorem intrinsic_compact_besov_of_local_probability
    {Q : M→E→ℝ} (hzero : ∀ p,Q p 0=0)
    (heven : ∀ p v,Q p (-v)=Q p v)
    (hhom : ∀ p v,Q p ((2:ℝ) • v)=4*Q p v)
    (hcover : ∀ x:M,∃ C : ShiftedIntrinsicMetricCollar Q,x∈C.carrier)
    (P : ShiftedIntrinsicMetricCollar Q → Prop)
    (hcoverP : ∀ x:M,∃ C : ShiftedIntrinsicMetricCollar Q,x∈C.carrier ∧ P C)
    (d : ℕ) (hd : 2≤d) (b : OrthonormalBasis (Fin d) ℝ E)
    (hlocal : ∀ C : ShiftedIntrinsicMetricCollar Q,P C →
      ∀ S T:Set E,IsCompact S → IsCompact T → S⊆closedBall C.center C.r → T⊆closedBall C.center C.r →
      UniformlySeparated S T → ∀ t:ℝ,(d:ℝ)/2<t → t<(d:ℝ)/2+1/2 →
      ∀ μ ν:Measure E,IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        FrostmanBound μ t → FrostmanBound ν t → μ Sᶜ=0 → ν Tᶜ=0 →
        ∃ β:Measure ℝ,IsProbabilityMeasure β ∧
          β ((fun p:E×E=>intrinsicPathInfimum Q ((chartAt E C.z).symm p.1) ((chartAt E C.z).symm p.2)) '' (S×ˢT))ᶜ=0 ∧
          ActualBesovPowerLaw β) :
    letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover hzero heven hhom hcover
    ∀ K:Set M,IsCompact K → (d:ℝ≥0∞)/2<dimH K →
      ∃ β:Measure ℝ,IsProbabilityMeasure β ∧ β (distanceImage K K)ᶜ=0 ∧ ActualBesovPowerLaw β := by
  letI : MetricSpace M := intrinsicMetricSpace_of_shifted_collar_cover hzero heven hhom hcover
  intro K hK hdim
  obtain ⟨C,hPC,S,T,hS,hT,hSc,hTc,hsep,hSK,hTK,s,hs,μ,ν,hμ,hν,hFμ,hFν,hμS,hνT⟩ :=
    exists_actual_intrinsic_compact_coordinate_pair hzero heven hhom hcover P hcoverP d hd b K hK hdim
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨t,ht,ht',hFμ',hFν'⟩ := actual_frostman_strict_common_exponent d hd μ ν s hs hFμ hFν
  obtain ⟨β,hβ,hβs,hBesov⟩ := hlocal C hPC S T hS hT hSc hTc hsep t ht ht' μ ν hμ hν hFμ' hFν' hμS hνT
  have hsub : (fun p:E×E=>intrinsicPathInfimum Q ((chartAt E C.z).symm p.1) ((chartAt E C.z).symm p.2)) '' (S×ˢT) ⊆ distanceImage K K := by
    rintro r ⟨p,hp,rfl⟩
    exact mem_distanceImage.mpr ⟨_,hSK (mem_image_of_mem _ hp.1),_,hTK (mem_image_of_mem _ hp.2),rfl⟩
  exact ⟨β,hβ,measure_mono_null (compl_subset_compl.mpr hsub) hβs,hBesov⟩
end
end Falconer
