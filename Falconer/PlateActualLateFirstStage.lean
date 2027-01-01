import Falconer.PlateActualLateComplete
import Falconer.PlateActualLateScale

/-! Direct actual late-stage table estimate in the first orientation.
The exact stage trace, its event count and the earlier cap come from
the delayed greedy sequence itself. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff Topology
namespace Falconer
namespace FrostmanCube
noncomputable section
open Classical

variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem plateActualLate_firstStage
    (C D : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (Exp Log : E × E → E) (S T K K' : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ p ∈ S, (p.1,Exp p) ∈ T ∧ Log (p.1,Exp p) = p.2)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hKT : K ⊆ T)
    (hK' : IsCompact K') (hcK' : Convex ℝ K') (hKT' : K' ⊆ T)
    (hbox : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, (coord.symm x,coord.symm y) ∈ K)
    (hbox' : ∀ x ∈ C.carrier, ∀ y ∈ D.carrier, (coord.symm y,coord.symm x) ∈ K')
    (δ B : ℝ) (hδ : 0 < δ) (hB : 1 ≤ B)
    (hγ : ∀ p ∈ K, fderiv ℝ (fun q => Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p)
    (hsep : ∀ p ∈ K', δ ≤ ‖Log p‖)
    (k : ℕ) :
    ∃ A ≥ (0:ℝ), ∃ M > (0:ℝ), ∃ Lrad > (0:ℝ),
    ∀ (Y : Set E) (c R α s L : ℝ) (η : Measure E)
      [IsProbabilityMeasure η],
      Convex ℝ Y → (∀ y ∈ D.carrier, coord.symm y ∈ Y) →
      (∀ x ∈ C.carrier, ∀ y ∈ Y, (coord.symm x,y) ∈ K) →
      Y ⊆ closedBall 0 R →
      1 ≤ k → 0 < c → max 1 M*(A*c) ≤ 1/(4*(2*M+2)) →
      0 ≤ R → 0 < α → α < 1 → 0 ≤ L → s ≤ (Module.finrank ℝ E:ℝ) →
      (∀ y ρ, 0 ≤ ρ → η (closedBall y ρ) ≤ ENNReal.ofReal (L*ρ^s)) →
      ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
      (M₀ L₀ M₁ L₁ : ℝ), 0 ≤ L₀ → 0 ≤ L₁ →
      M₀+L₀*C.side+L₀*D.side ≤ B →
      (∀ y ∈ D.carrier, ∀ x ∈ C.carrier, ‖Log (coord.symm y,coord.symm x)‖ ≤ M₁) →
      (∀ H : Submodule ℝ E, ∀ x ∈ C.carrier, ∀ y ∈ D.carrier,
        ∀ x' ∈ C.carrier, ∀ y' ∈ D.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x y -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H x' y'| ≤
          L₀*max (dist x x') (dist y y')) →
      (∀ H : Submodule ℝ E, ∀ y ∈ D.carrier, ∀ x ∈ C.carrier,
        ∀ y' ∈ D.carrier, ∀ x' ∈ C.carrier,
        |plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H y x -
          plateGridLogNorm (fun p => Log (coord.symm p.1,coord.symm p.2)) H y' x'| ≤
          L₁*max (dist y y') (dist x x')) →
      ∀ (start : ℕ) (b : ℝ), 0 < b →
      let ν := η.map coord
      letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
      let logCoord := fun p : (Fin d → ℝ) × (Fin d → ℝ) => Log (coord.symm p.1,coord.symm p.2)
      let band := plateGridScaleBand C logCoord M₀ L₀ k
      let revBand := plateGridScaleBand D logCoord M₁ L₁ k
      let τ := fun n => (plateScale n)^b
      let hτ : ∀ n, 0 < τ n := fun n => by unfold τ plateScale; positivity
      let p := s-(k:ℝ)+1-2*(Module.finrank ℝ E:ℝ)*α
      let cost := ((4*R/c+1)^Module.finrank ℝ E*(8*R+1)^(k-1)*
        L*(8*(max 1 M)*(2*M+2))^s)
      2*b < p →
      ∀ᶠ j : ℕ in atTop,
        (μ.prod ν) (plateDelayedFirstLoss C D μ ν band revBand τ hτ start j) ≤
          ENNReal.ofReal (((2:ℝ)^b+(cost*B^p)^(1/(2:ℝ)))*
            (plateScale (j+1))^(min (α*b/2) ((p-2*b)/2))) := by
  obtain ⟨A,hA,M,hM,Lrad,hLrad,hpay⟩ := plateActualLateComplete C D coord Exp Log S T K K'
    hS hT hExp hLog hright hleft hK hcK hKT hK' hcK' hKT' hbox hbox' δ B hδ (by linarith) hγ hsep k
  refine ⟨A,hA,M,hM,Lrad,hLrad,?_⟩
  intro Y c R α s L η hη hY hYD hdom hball hk hc hsmall hR hα hα1 hL0 hs hfrost
    μ hμ M₀ L₀ M₁ L₁ hLip0 hLip1 hwidthB hsize1 hLip hLip' start b hb
    ν logCoord band revBand τ hτ p cost hgap
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map coord.continuous.measurable.aemeasurable
  have hcst : 0 ≤ cost := by dsimp [cost]; positivity
  have hEV := plateActualLate_scales hB hLrad.le hα hα1.le
  have hshift : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  have hE := hshift.eventually hEV
  filter_upwards [hE, Filter.eventually_ge_atTop (plateInitialEnd α (start+1))] with j hj hjstart
  change B*plateScale (j+1) ≤ 1 ∧ Lrad*plateScale (j+1)+(B*plateScale (j+1))^α ≤
      plateScale (plateReverseDepth α (j+1)) at hj
  have hh := plate_reverse_depth_bounds hα hα1 (j₀:=start+1) (j:=j+1) (by omega)
  have hdepth : start < plateReverseDepth α (j+1) := by omega
  have hdepth' : plateReverseDepth α (j+1) ≤ j := by omega
  let prev := (plateDelayedSeq C D μ ν band revBand τ hτ start j).1
  let G := plateRefine prev 1
  let stage := plateDelayedChoice C D μ ν band revBand τ hτ start j
  have hd : plateDepth (j+1) G := plateRefine_depth _ j 1
    (plateDelayedSeq C D μ ν band revBand τ hτ start j).2
  let Earlier := plateDelayedSet C D μ ν band revBand τ hτ start (plateReverseDepth α (j+1))
  have hEarlier : plateTableSet C D (G \ stage.firstTable) ⊆ Earlier := by
    apply (plateTable_mono C D Finset.sdiff_subset).trans
    change plateTableSet C D (plateRefine prev 1) ⊆ Earlier
    rw [plateRefine_exact]
    exact plateDelayedSet_antitone C D μ ν band revBand τ hτ start hdepth'
  have hEarlierBox : Earlier ⊆ C.carrier ×ˢ D.carrier := by
    intro z hz
    obtain ⟨a,b,hab,hx,hy⟩ := (plateTable_mem C D _ _ _).mp hz
    exact ⟨C.descend_subset a hx,D.descend_subset b hy⟩
  let J := ⌊(2:ℝ)^(b*(j+1:ℕ))⌋₊
  have hJ : (J:ℝ) ≤ (2:ℝ)^(b*(j+1:ℕ)) := Nat.floor_le (by positivity)
  have hcount (a) : (stage.first a).length ≤ J := by
    apply Nat.le_floor
    have hh := stage.countFirst a
    have he : 1/τ (j+1) = (2:ℝ)^(b*(j+1:ℕ)) := by
      dsimp [τ,plateScale]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2),one_div,← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      congr 1
      push_cast
      ring
    exact hh.trans_eq he
  have hcap := plateActualEarlier_reverse_cap C D μ ν logCoord logCoord (M:=M₀) (L:=L₀) (M':=M₁) (L':=L₁) hLip1 hsize1 hLip'
    k start (plateReverseDepth α (j+1)) b (Lrad/2^(j+1)+(B*plateScale (j+1))^α) hdepth
    (by rw [show Lrad/2^(j+1) = Lrad*plateScale (j+1) by rw [← plateGrid_scale_eq]; ring]; exact hj.2) Earlier (by rfl)
  have hwidth : (M₀+L₀*C.side+L₀*D.side)/2^(j+1) ≤ B*plateScale (j+1) := by
    rw [← plateGrid_scale_eq]
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hwidthB (by positivity : 0 ≤ (2:ℝ)^(j+1))
  have hpay' := hpay Y c R (B*plateScale (j+1)) α s L η hY hYD hdom hball hk hc hsmall
    hR (mul_pos (by linarith) (plateScale_pos _)) hj.1 hα.le hL0 hs hfrost μ (j+1) G
    stage.firstTable hd stage.first M₀ L₀ (τ (j+1)) hLip0 hLip stage.traceFirst
    hwidth hwidthB J (ENNReal.ofReal ((plateScale (plateReverseDepth α (j+1)))^b)) ENNReal.ofReal_ne_top
    hcount Earlier hEarlier hEarlierBox hcap
  have hpow := plateActualLate_common_power (α:=α) (b:=b) (p:=p) (B:=B) (C:=cost)
    hα.le hb.le (by linarith) hcst (j+1) J (by simpa only [Nat.cast_add, Nat.cast_one] using hJ)
  change (μ.prod ν) (plateTableSet C D (G \ stage.firstTable)) ≤ _
  rw [← Measure.prod_swap (μ:=ν) (ν:=μ), Measure.map_apply measurable_swap (plateTableSet_measurable C D _)]
  exact hpay'.trans hpow

end
end FrostmanCube
end Falconer
