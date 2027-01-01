import Falconer.ActualRetainedCellCount
import Falconer.ActualTwoCapIncidence
import Falconer.ParallelDirectionMean

/-! The geometric parallel test at the actual occupied translated
physical grid. The coarse ball counts and separation come from the
same original class law. The angular test is measurable on the actual
unit sphere; no artificial global smooth extension is needed. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

theorem retainedPhysical_dyadic_parent_side {j p : ℕ} (hj : j ≤ p) :
    (2:ℝ)^(-(p:ℝ)) * (2:ℝ)^(p-j : ℕ) = (2:ℝ)^(-(j:ℝ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num : 0 < (2:ℝ)),Nat.cast_sub hj]
  congr 1
  ring

/-- The actual ball count in §2 follows from the original occupied
mass profile at every coarse depth, with the full coarse-grid
multiplicity and profile loss displayed. -/
theorem retainedPhysical_profile_ball_count
    (μ : Measure E) (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (s : Finset (Fin d → ℤ)) (a : Fin d → ℤ) (m : ℕ → ℝ)
    {j p : ℕ} (hj : j ≤ p) {R ε : ℝ} (hR : 0 ≤ R)
    (hFine : ∀ z ∈ s, ENNReal.ofReal ((2:ℝ)^(-m p-ε)) ≤
      μ (retainedPhysicalCell b o ((2:ℝ)^(-(p:ℝ))) z))
    (hCoarse : ∀ z ∈ s, μ (retainedPhysicalCell b o ((2:ℝ)^(-(j:ℝ)))
      (retainedPhysicalParent (p-j) z)) ≤ ENNReal.ofReal ((2:ℝ)^(-m j+ε))) :
    let c := retainedGridCenter b o ((2:ℝ)^(-(p:ℝ)))
    (((s.filter fun z => dist (c z) (c a) ≤ R*(2:ℝ)^(-(j:ℝ))).card : ℝ)) ≤
      ((2*(R+2)+1)^d * (2:ℝ)^(2*ε))*(2:ℝ)^(m p-m j) := by
  dsimp only
  have hs := retainedPhysical_dyadic_parent_side hj
  have hc := retainedPhysicalCell_ball_count μ b o (h := (2:ℝ)^(-(p:ℝ))) (by positivity)
    (p-j) s a R hR (L := (2:ℝ)^(-m p-ε)) (U := (2:ℝ)^(-m j+ε))
    (by positivity) (by positivity) hFine (by simpa only [hs] using hCoarse)
  rw [hs] at hc
  refine hc.trans_eq ?_
  rw [mul_div_assoc, ← Real.rpow_sub (by norm_num : 0 < (2:ℝ)), mul_assoc,
    ← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
  congr 2
  ring

/-- Measurability only on the unit sphere requires continuity only
there, as is available from the genuine compact phase chart. -/
theorem parallelDirectionEvent_measurable_on_sphere {L : Type*}
    (B : E → L → E) (a l : L) (τ : ℝ)
    (hB : ∀ l, ContinuousOn (fun ang => B ang l) {ang | ‖ang‖ = 1}) :
    MeasurableSet (parallelDirectionEvent B a l τ) := by
  have hs : IsClosed {ang : E | ‖ang‖ = 1} := isClosed_eq continuous_norm continuous_const
  have hc := ((hB l).sub (hB a)).norm
  obtain ⟨F,hF⟩ := (continuousOn_iff_isClosed.mp hc) (Iic τ) isClosed_Iic
  have hEq : parallelDirectionEvent B a l τ = {ang | ‖ang‖ = 1} ∩ F := by
    rw [inter_comm _ F,← hF.2]
    ext ang
    simp only [parallelDirectionEvent,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Iic]
    tauto
  rw [hEq]
  exact hs.measurableSet.inter hF.1.measurableSet

/-- For the normalized physical angular covectors, continuity on
the sphere is automatic from the actual smooth phase. -/
theorem retainedAngular_continuousOn_sphere
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (e : ℝ) (x : E) (hdom : ∀ ang, ‖ang‖ = 1 → (e,(ang,x)) ∈ U) :
    ContinuousOn (fun ang => e • retainedAngular ψ (e,(ang,x))) {ang | ‖ang‖ = 1} := by
  have h := (contDiffOn_actualRetainedPair hU hψ).continuousOn
  let M : E → ℝ × (E × E) := fun ang => (e,(ang,x))
  have hM : Continuous M := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hB : ContinuousOn (fun t => retainedAngular ψ t) U := continuous_snd.comp_continuousOn h
  exact continuous_const.continuousOn.smul (hB.comp hM.continuousOn (fun ang hang => hdom ang hang))

/-- Actual direction test estimate with original normalized class mass
bounds and the genuine metric angular phase. The only geometric
input consists of the compact two-cap implication already established
for the actual phase; no annulus count or center separation is assumed. -/
theorem actual_retained_parallel_class_bad_mass
    (μ : Measure E) (ν : Measure E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (s : Finset (Fin d → ℤ)) (a : Fin d → ℤ) (ha : a ∈ s)
    (m : ℕ → ℝ) {g p N : ℕ} (hgp : g ≤ p) (hp : p ≤ N)
    {R ε S C A k c w τ : ℝ}
    (hR : 2 ≤ R) (hS : 0 ≤ S) (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hcw : c*w ≤ A) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hτ : τ ≤ w*(2:ℝ)^(-(p:ℝ))) (hsub : ν univ ≤ 1)
    (hF : ∀ x : E, ∀ r, (2:ℝ)^(-(N:ℝ)) ≤ r → r ≤ 1 →
      ν (closedBall x r) ≤ ENNReal.ofReal (C*r^S))
    (hFine : ∀ z ∈ s, ENNReal.ofReal ((2:ℝ)^(-m p-ε)) ≤
      μ (retainedPhysicalCell b o ((2:ℝ)^(-(p:ℝ))) z))
    (hCoarse : ∀ j ∈ Finset.Icc g p, ∀ z ∈ s,
      μ (retainedPhysicalCell b o ((2:ℝ)^(-(j:ℝ)))
        (retainedPhysicalParent (p-j) z)) ≤ ENNReal.ofReal ((2:ℝ)^(-m j+ε)))
    (hprof : ∀ j ∈ Finset.Icc g p, m p-S*(p:ℝ)-(m j-S*(j:ℝ)) ≤ k)
    (B : E → (Fin d → ℤ) → E)
    (hB : ∀ l, ContinuousOn (fun ang => B ang l) {ang | ‖ang‖ = 1})
    (q : (Fin d → ℤ) → E)
    (hactual : let center := retainedGridCenter b o ((2:ℝ)^(-(p:ℝ)))
      ∀ z ∈ s.erase a, ∀ ang, ‖ang‖ = 1 → ‖B ang z-B ang a‖ ≤ τ →
        dist ang (q z) ≤ c*τ/dist (center z) (center a) ∨
        dist ang (-q z) ≤ c*τ/dist (center z) (center a))
    (T : ℝ≥0∞) :
    let center := retainedGridCenter b o ((2:ℝ)^(-(p:ℝ)))
    let near := s.filter (fun z => dist (center z) (center a) ≤ R*(2:ℝ)^(-(g:ℝ)))
    T * ν {ang | T ≤ parallelTestCount near (fun z => parallelDirectionEvent B a z τ) ang} ≤
      1 + ((Finset.Icc g p).card : ℝ≥0∞) *
        ENNReal.ofReal ((((2*(R+2)+1)^d*(2:ℝ)^(2*ε))*(2*C*A^S))*(2:ℝ)^k) := by
  classical
  let h := (2:ℝ)^(-(p:ℝ))
  let center := retainedGridCenter b o h
  let near := s.filter (fun z => dist (center z) (center a) ≤ R*(2:ℝ)^(-(g:ℝ)))
  let D := fun z => parallelDirectionEvent B a z τ
  have ha' : a ∈ near := Finset.mem_filter.mpr ⟨ha,by simp [center]; positivity⟩
  have hs (z : Fin d → ℤ) (hz : z ∈ near.erase a) : z ∈ s.erase a := by
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,(Finset.mem_filter.mp
      (Finset.mem_erase.mp hz).2).1⟩
  refine parallelTest_actual_annuli_bad_mass near a ha' center B D ν
    (fun z _ => parallelDirectionEvent_measurable_on_sphere B a z τ hB)
    q m hgp hp hsub hS (by positivity) hC hA hcw hc hw hR hτ hF
    (fun z hz => parallelGrid_separation b o (by positivity) (Finset.mem_erase.mp hz).1)
    (fun z hz => (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2)
    (fun z hz => hactual z (hs z hz))
    (fun z hz ang hang => hang) ?_ hprof T
  intro j hj
  have hc' := retainedPhysical_profile_ball_count μ b o s a m (Finset.mem_Icc.mp hj).2
    (show 0 ≤ R by linarith) hFine (hCoarse j hj)
  apply le_trans ?_ hc'
  have hle : (near.filter (fun z => dist (center z) (center a) ≤ R*(2:ℝ)^(-(j:ℝ)))).card ≤
      (s.filter (fun z => dist (center z) (center a) ≤ R*(2:ℝ)^(-(j:ℝ)))).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  change ((near.filter (fun z => dist (center z) (center a) ≤ R*(2:ℝ)^(-(j:ℝ)))).card:ℝ) ≤
    ((s.filter (fun z => dist (center z) (center a) ≤ R*(2:ℝ)^(-(j:ℝ)))).card:ℝ)
  exact_mod_cast hle

end
end Falconer
