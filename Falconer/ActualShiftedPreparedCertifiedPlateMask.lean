import Falconer.ActualPositivePreparedVariableWeightedMask
import Falconer.ActualPlateSameAngleAllDepth
import Falconer.ActualSharedSprayCompactPairLaw
import Falconer.ActualShiftedPhysicalMaskScale
import Falconer.PlateAmbientActual
open Set MeasureTheory Metric
open scoped ENNReal symmDiff
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
/-- The exact odd diffuse geometry needs only the variable weighted
masked-shell estimate itself. The true compact phase range and the
original fixed-relation plate tail follow from the actual certified
spray and original half-open coarse family. -/
theorem actual_shifted_positive_prepared_of_certified_plate_mask
    (C D : FrostmanCube d) (coord : E≃L[ℝ] (Fin d→ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (R : Set (E×E)) (k : ℕ) (omegaVal b : ℝ)
    {Gmetric : E→E→L[ℝ] E} {U : Set E} {Exp Log : E×E→E} {S T : Set (E×E)}
    {Ray : ℝ×(E×E)→E×E} {δ : ℝ} {distLaw : E×E→ℝ}
    (hCert : ActualSharedSprayCertificate Gmetric U Exp Log S T Ray δ distLaw)
    (hGmetric : ContinuousOn Gmetric U) (hLog : ContinuousOn Log T)
    (hT : ball (0:E×E) δ⊆T) (hLaw : Measurable distLaw)
    (A B : Set E) (hA : IsCompact A) (hB : IsCompact B)
    (hAr : A⊆ball (0:E) δ) (hBr : B⊆ball (0:E) δ) (hsep : Disjoint A B)
    (hC : ∀ x∈C.carrier,coord.symm x∈A) (hD : ∀ y∈D.carrier,coord.symm y∈B)
    (Fam : PlateAmbientFamily C D coord μ ν Log R k omegaVal b)
    (Gs : ℕ→Set (E×E)) (hGs : ∀ N,Gs N⊆Fam.ΓN N) (nθ : ℕ)
    (hMask : ActualVariablePreparedMaskShell (μ.prod ν) (shiftedPhysicalDistance distLaw) nθ Fam.ΓN Gs) :
    ActualPositivePreparedShell (μ.prod ν) (shiftedPhysicalDistance distLaw) R := by
  have hsub : ∀ N,Fam.ΓN N⊆A×ˢB := Fam.subset_box C D coord μ ν Log R k omegaVal b A B hC hD
  have hsubΓ : Fam.Γ⊆A×ˢB := (Fam.subset_N 0).trans (hsub 0)
  have hnon : (A×ˢB).Nonempty := by
    by_contra h
    have he : (μ.prod ν) Fam.Γ ≤ (μ.prod ν) (A×ˢB) := measure_mono hsubΓ
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at he
    exact not_lt_of_ge he Fam.positive_limit
  obtain ⟨hc0,hpos0⟩ := actual_shared_spray_compact_pair_law hCert hGmetric hLog hT A B hAr hBr hsep
  let D' := shiftedPhysicalDistance distLaw
  have hLaw' : Measurable D' := shiftedPhysicalDistance_measurable hLaw
  have hc : ContinuousOn D' (A×ˢB) := continuousOn_const.mul hc0
  have hpos : ∀ p∈A×ˢB,0<D' p := fun p hp=>mul_pos (by positivity) (hpos0 p hp)
  obtain ⟨x,hx,hmin⟩ := (hA.prod hB).exists_isMinOn hnon hc
  obtain ⟨y,hy,hmax⟩ := (hA.prod hB).exists_isMaxOn hnon hc
  have hSupp : ∀ᵐ p ∂(μ.prod ν).restrict Fam.Γ,D' p∈Icc (D' x) (D' y) :=
    (ae_restrict_mem Fam.measurable_limit).mono (fun p hp=>⟨hmin (hsubΓ hp),hmax (hsubΓ hp)⟩)
  have hSuppN (N:ℕ) : ∀ᵐ p ∂(μ.prod ν).restrict (Fam.ΓN N),D' p∈Icc (D' x) (D' y) :=
    (ae_restrict_mem (Fam.measurable_N N)).mono (fun p hp=>⟨hmin (hsub N hp),hmax (hsub N hp)⟩)
  obtain ⟨c,hcpos,K,hK,hTail⟩ := plateAmbientFamily_all_depth_tail C D coord μ ν Log R k omegaVal b Fam
  exact actual_positive_prepared_of_variable_weighted_mask (μ.prod ν) Fam.Γ R Fam.measurable_limit
    (by simpa [inter_comm] using Fam.positive_intersection) Fam.ΓN Gs Fam.measurable_N hGs
    c K hcpos hK hTail D' hLaw' nθ (hpos x hx) (hmax hx) hSupp hSuppN hMask
end
end FrostmanCube
end Falconer
