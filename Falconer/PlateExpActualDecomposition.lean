import Falconer.SmoothPatchDecomposition
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual measurable rank-k exponential patch decomposition. Restricting
to compact portions of genuine open Exp domains suffices for diffuse
nullity of the full rank-k images. No countability of pins or planes is
assumed. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Function
open scoped ContDiff NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E]

def plateExpRankFamily (Exp : E × E → E) (S : Set (E × E)) (k : ℕ) :
    Set (Set E) :=
  {A | ∃ (x : E) (H : Submodule ℝ E) (K : Set E),
    Module.finrank ℝ H = k ∧ IsCompact K ∧ K ⊆ ({v | (x,v) ∈ S} ∩ H) ∧
    A = (fun v => Exp (x,v)) '' K}

theorem plateExpRankFamily_compact
    (Exp : E × E → E) (S : Set (E × E)) (hExp : ContinuousOn Exp S)
    (k : ℕ) {A : Set E} (hA : A ∈ plateExpRankFamily Exp S k) :
    IsCompact A := by
  obtain ⟨x,H,K,hH,hK,hsub,rfl⟩ := hA
  apply hK.image_of_continuousOn
  exact hExp.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun v hv => (hsub hv).1)

theorem plateExpRankFamily_measurable
    (Exp : E × E → E) (S : Set (E × E)) (hExp : ContinuousOn Exp S)
    (k : ℕ) {A : Set E} (hA : A ∈ plateExpRankFamily Exp S k) :
    MeasurableSet A := (plateExpRankFamily_compact Exp S hExp k hA).measurableSet

/-- A full open rank-k exponential image is a countable union of
compact images from the very same pin and plane. The source plane's
open slice is locally compact and second countable. -/
theorem plateExpRank_image_cover
    (Exp : E × E → E) (S : Set (E × E)) (hS : IsOpen S)
    (x : E) (H : Submodule ℝ E) :
    ∃ K : ℕ → Set E, (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ ({v | (x,v) ∈ S} ∩ H)) ∧
      (fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H) =
        ⋃ n, (fun v => Exp (x,v)) '' K n := by
  let W : Set H := (fun v : H => (x,(v:E))) ⁻¹' S
  have hW : IsOpen W := hS.preimage (continuous_const.prodMk continuous_subtype_val)
  letI : LocallyCompactSpace W := hW.locallyCompactSpace
  letI : SigmaCompactSpace W := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨C,hC,hCU⟩ := SigmaCompactSpace.exists_compact_covering (X:=W)
  let coeW := fun v : W => ((v.1:H):E)
  have hcoe : Continuous coeW := continuous_subtype_val.comp continuous_subtype_val
  let K := fun n => coeW '' C n
  refine ⟨K,fun n => (hC n).image hcoe,?_,?_⟩
  · intro n v hv
    obtain ⟨w,hw,rfl⟩ := hv
    exact ⟨w.2,w.1.2⟩
  · ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      let w : W := ⟨⟨v,hv.2⟩,hv.1⟩
      have hw : w ∈ ⋃ n, C n := by rw [hCU]; trivial
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨n,v,⟨w,hn,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨n,v,hv,rfl⟩ := mem_iUnion.mp hz
      obtain ⟨w,hw,rfl⟩ := hv
      exact ⟨coeW w,⟨w.2,w.1.2⟩,rfl⟩

/-- Measurability of genuine full open exponential plane images. -/
theorem plateExpRank_image_measurable
    (Exp : E × E → E) (S : Set (E × E)) (hS : IsOpen S)
    (hExp : ContinuousOn Exp S) (x : E) (H : Submodule ℝ E) :
    MeasurableSet ((fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H)) := by
  obtain ⟨K,hK,hsub,he⟩ := plateExpRank_image_cover Exp S hS x H
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  exact ((hK n).image_of_continuousOn
    (hExp.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => (hsub n hv).1))).measurableSet

theorem plateExpRank_full_null_of_compact_null
    (μ : Measure E) (Exp : E × E → E) (S : Set (E × E)) (hS : IsOpen S)
    (k : ℕ) (hNull : ∀ A ∈ plateExpRankFamily Exp S k, μ A = 0)
    (x : E) (H : Submodule ℝ E) (hk : Module.finrank ℝ H = k) :
    μ ((fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H)) = 0 := by
  obtain ⟨K,hK,hsub,he⟩ := plateExpRank_image_cover Exp S hS x H
  rw [he]
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∑' n, μ ((fun v => Exp (x,v)) '' K n) := measure_iUnion_le _
    _ = 0 := by
      simp only [hNull _ ⟨x,H,K _,hk,hK _,hsub _,rfl⟩,tsum_zero]

/-- The original finite measure decomposes into restrictions carried by
compact pieces of genuine rank-k exponential patches and one residual
restriction satisfying the exact full-image nullity used in the actual
near-full curved plate theorem. -/
theorem plateExpRank_measure_decomposition
    (μ : Measure E) [IsFiniteMeasure μ]
    (Exp : E × E → E) (S : Set (E × E)) (hS : IsOpen S)
    (hExp : ContinuousOn Exp S) (k : ℕ) :
    ∃ P : ℕ → Set E, (∀ n, P n ∈ plateExpRankFamily Exp S k ∨ P n = ∅) ∧
      (∀ n, MeasurableSet (P n)) ∧ (∀ n, disjointed P n ⊆ P n) ∧
      Pairwise (Disjoint on disjointed P) ∧
      (∀ x : E, ∀ H : Submodule ℝ E, Module.finrank ℝ H = k →
        (μ.restrict (⋃ n, P n)ᶜ) ((fun v => Exp (x,v)) '' ({v | (x,v) ∈ S} ∩ H)) = 0) ∧
      μ = μ.restrict (⋃ n, P n)ᶜ + Measure.sum (fun n => μ.restrict (disjointed P n)) := by
  obtain ⟨P,hP,hPm,hPd,hPair,hNull,hEq⟩ := exists_patch_measure_decomposition μ
    (plateExpRankFamily Exp S k) (fun A hA => plateExpRankFamily_measurable Exp S hExp k hA)
  exact ⟨P,hP,hPm,hPd,hPair,fun x H hk =>
    plateExpRank_full_null_of_compact_null _ Exp S hS k hNull x H hk,hEq⟩

end
end Falconer
