import Falconer.SmoothPatchPreparedMaskShell
import Falconer.ActualChargedTransfer
open Set MeasureTheory Filter
open scoped ENNReal
namespace Falconer
noncomputable section
/-- Aggregate one full original rectangle's actual normalized
classwise masks with no rectangle-cardinality loss. The integrated
shell bound and full-test deficit are exactly the inputs required by
the intrinsic charged AC gluing theorem. -/
theorem smoothPatch_prepared_one_rectangle_of_class_shells
    {E I : Type*} [MeasurableSpace E]
    (m : Measure (E×E)) [IsFiniteMeasure m] (hm : m univ≤1)
    (D : E×E→ℝ) (hD : Measurable D)
    (w : E×E→ℝ≥0∞) (hw : Measurable w) {W : ℝ} (hW : 0≤W)
    (hwW : ∀ p,w p≤ENNReal.ofReal W)
    (G K : ℕ→Set (E×E)) (hK : ∀ N,MeasurableSet (K N) ∧ K N⊆G N)
    (classes : ℕ→Finset I) (C : ℕ→I→Set (E×E))
    (hC : ∀ N i,i∈classes N→MeasurableSet (C N i))
    (hdis : ∀ N i,i∈classes N→∀ j,j∈classes N→i≠j→Disjoint (C N i) (C N j))
    (ν : ℕ→I→Measure (E×E)) [∀ N i,IsFiniteMeasure (ν N i)]
    (hnorm : ∀ N i,i∈classes N→m.restrict (C N i)=ENNReal.ofReal ((m (C N i)).toReal) • ν N i)
    (mask : ℕ→I→E×E→ℝ≥0∞)
    (hmask : ∀ N i,i∈classes N→Measurable (mask N i))
    (hmask1 : ∀ N i,i∈classes N→∀ p,mask N i p≤1)
    (hplateau : ∀ N p,p∈K N→∃ i∈classes N,p∈C N i∧mask N i p=1)
    {A e B γ : ℝ} (hA : 0≤A) (he : 0<e) (hB : 0≤B) (hγ : 0<γ)
    (hRate : ∀ N,m (K N)ᶜ≤ENNReal.ofReal (A*((2:ℝ)^N)^(-e)))
    (hShell : ∀ n : ℕ,∀ i∈classes (n+1),let R := (2:ℝ)^(n+1)
      let law := ((ν (n+1) i).withDensity (fun p=>w p*mask (n+1) i p)).map D
      (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier law r‖^2))≤
        ENNReal.ofReal (B*R^(-γ))) :
    SmoothPatchPreparedMaskShell (m.withDensity w) D G := by
  classical
  let Θ := fun N=>chargedClassMask (classes N) (C N) (mask N)
  have hΘ : ∀ N,Measurable (Θ N) := fun N=>chargedClassMask_measurable _ _ _ (hC N) (hmask N)
  have hΘ1 : ∀ N p, Θ N p≤1 := fun N p=>chargedClassMask_le_one _ _ _ (hdis N) (hmask1 N) p
  refine ⟨K,hK,Θ,hΘ,hΘ1,(fun N p hp=>chargedClassMask_plateau _ _ _ (hdis N) p (hplateau N p hp)),
    W*A,e,B,γ,by positivity,he,hB,hγ,?_,?_⟩
  · intro N
    rw [withDensity_apply _ (hK N).1.compl]
    calc
      _ ≤ ∫⁻ _ in (K N)ᶜ,ENNReal.ofReal W ∂m := lintegral_mono hwW
      _ = ENNReal.ofReal W*m (K N)ᶜ := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      _ ≤ _ := by
        refine (mul_le_mul_left' (hRate N) _).trans_eq ?_
        rw [←ENNReal.ofReal_mul hW]
        congr 1
        ring
  intro n
  dsimp only
  let k:=n+1
  let R:ℝ := (2:ℝ)^k
  let law (i:I) : Measure ℝ := ((ν k i).withDensity (fun p=>w p*mask k i p)).map D
  let law' (i:I) (_j:Unit) : Measure ℝ := if i∈classes k then law i else 0
  haveI hLawFinite : ∀ i j,IsFiniteMeasure (law' i j) := by
    intro i j
    by_cases hi : i∈classes k
    · dsimp [law']; rw [if_pos hi]
      haveI : IsFiniteMeasure ((ν k i).withDensity (fun p=>w p*mask k i p)) :=
        charged_bounded_density_finite _ _ _ ENNReal.ofReal_lt_top
          (fun p=>(mul_le_of_le_one_right (zero_le _) (hmask1 k i hi p)).trans (hwW p))
      dsimp [law]
      infer_instance
    · dsimp [law']; rw [if_neg hi]; infer_instance
  have heq :
      ((m.withDensity w).withDensity (Θ k)).map D =
        ∑ i∈classes k,ENNReal.ofReal ((m (C k i)).toReal) • ∑ j∈({()} : Finset Unit),law' i j := by
    have H := charged_class_rectangle_law_eq m D hD (classes k) (C k) (hC k)
      (fun i=>ENNReal.ofReal ((m (C k i)).toReal)) (ν k) (hnorm k) w hw (mask k) (hmask k)
      ({()} : Finset Unit) (fun _=>univ) (fun _ _=>MeasurableSet.univ)
      (fun i _ j _ h=>False.elim (h (Subsingleton.elim i j)))
    simp at H
    have hu : (⋃ _ : Unit,(univ : Set (E×E)))=univ := by ext p; simp
    rw [hu,indicator_univ] at H
    rw [←withDensity_mul _ hw (hΘ k)]
    change (m.withDensity (fun p=>w p*chargedClassMask (classes k) (C k) (mask k) p)).map D = _
    rw [H]
    apply Finset.sum_congr rfl
    intro i hi
    simp [law',if_pos hi,law,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change (∫⁻ r in Icc (R/2) (2*R),
    ENNReal.ofReal (‖spatialMeasureFourier (((m.withDensity w).withDensity (Θ k)).map D) r‖^2))≤_
  rw [heq]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  have H := @charged_class_rectangle_measure_shell I Unit (volume.restrict (Icc (R/2) (2*R)))
    (classes k) (fun _=>({()} : Finset Unit))
    (fun i=>(m (C k i)).toReal) (fun _ _=>ENNReal.toReal_nonneg)
    (charged_original_class_weights m hm _ _ (hC k) (hdis k))
    law' hLawFinite 1 (ENNReal.ofReal (B*R^(-γ))) (by simp)
    (fun i hi j hj=>by
      change (∫⁻ r in Icc (R/2) (2*R),‖spatialMeasureFourier (law' i j) r‖ₑ^2)≤_
      simp only [law',if_pos hi,←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
      exact hShell n i hi)
  simpa using H
end
end Falconer
