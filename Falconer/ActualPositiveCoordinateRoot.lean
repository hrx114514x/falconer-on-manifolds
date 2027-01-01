import Falconer.RegularConditionalFrostman
import Falconer.SmoothPatchTransverseOriginalAC
import Falconer.PlateGenuineDiffuseRadialEndpoint
open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {d : ℕ}
namespace FrostmanCube
def centered (c : Fin d→ℝ) (r : ℝ) (hr : 0<r) : FrostmanCube d :=
  ⟨fun i=>c i-r,2*r,by positivity⟩

theorem ball_subset_centered (c : Fin d→ℝ) (r : ℝ) (hr : 0<r) :
    ball c r ⊆ (centered c r hr).carrier := by
  intro y hy i
  have h := (dist_pi_lt_iff hr).mp (mem_ball.mp hy) i
  rw [Real.dist_eq,abs_lt] at h
  change c i-r≤y i ∧ y i<c i-r+2*r
  constructor <;> linarith

theorem centered_subset_closedBall (c : Fin d→ℝ) (r : ℝ) (hr : 0<r) :
    (centered c r hr).carrier ⊆ closedBall c r := by
  intro y hy
  apply mem_closedBall.mpr
  apply (dist_pi_le_iff hr.le).mpr
  intro i
  have h := hy i
  change c i-r≤y i ∧ y i<c i-r+2*r at h
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [h.1,h.2]
end FrostmanCube

/-- Positive original mass in a compact set can be localized to a
genuine small half-open root cube. Its normalized marginal retains
the original Frostman exponent and is supported in a compact convex
closed coordinate box, with no auxiliary Frostman selection. -/
theorem exists_positive_coordinate_root
    (coord : E ≃L[ℝ] (Fin d→ℝ)) (μ : Measure E) [IsFiniteMeasure μ]
    (S : Set E) (hS : IsCompact S) (hpos : 0<μ S)
    (s : ℝ) (hF : FrostmanBound μ s) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ x∈S, ∃ C : FrostmanCube d, ∃ P A : Set E,
      IsCompact P ∧ Convex ℝ P ∧ P⊆closedBall x ρ ∧
      (∀ y∈C.carrier,coord.symm y∈P) ∧ A⊆S ∧ A⊆P ∧
      MeasurableSet A ∧ 0<μ A ∧
      let μ' := (μ A)⁻¹ • μ.restrict A
      IsProbabilityMeasure μ' ∧ μ' Aᶜ=0 ∧ μ' Pᶜ=0 ∧
      (μ'.map coord) C.carrier=1 ∧ FrostmanBound μ' s := by
  let K := max 1 ‖coord.symm.toContinuousLinearMap‖
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  let r := ρ/(2*K)
  have hr : 0<r := div_pos hρ (by positivity)
  let U := fun x : S=>coord ⁻¹' ball (coord x.1) r
  have hU (x:S) : IsOpen (U x) := isOpen_ball.preimage coord.continuous
  have hcov : S⊆⋃ x:S,U x := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hr⟩
  obtain ⟨I,hI⟩ := hS.elim_finite_subcover U hU hcov
  have hchoose : ∃ x∈I,0<μ (S∩U x) := by
    by_contra! hn
    have hnull (x:I) : μ (S∩U x)=0 := le_antisymm (hn x x.2) (zero_le _)
    have hsub : S⊆⋃ x:I,S∩U x := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hI hx)
      obtain ⟨hiI,hix⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,hiI⟩,hx,hix⟩
    exact (not_lt_of_ge ((measure_mono_null hsub (measure_iUnion_null hnull)).le)) hpos
  obtain ⟨x,hxI,hxpos⟩ := hchoose
  let C := FrostmanCube.centered (coord x.1) r hr
  let P := coord.symm '' closedBall (coord x.1) r
  let A := S∩coord ⁻¹' C.carrier
  have hPc : IsCompact P := (isCompact_closedBall _ _).image coord.symm.continuous
  have hPv : Convex ℝ P := (convex_closedBall _ _).linear_image coord.symm.toLinearMap
  have hPsub : P⊆closedBall x.1 ρ := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_closedBall.mpr
    have hdist : ‖y-coord x.1‖≤r := by simpa [dist_eq_norm] using hy
    have hx : coord.symm y-x.1=coord.symm (y-coord x.1) := by simp
    rw [dist_eq_norm,hx]
    calc
      _ ≤ ‖coord.symm.toContinuousLinearMap‖*‖y-coord x.1‖ :=
        coord.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ K*r := mul_le_mul (le_max_right _ _) hdist (norm_nonneg _) hK.le
      _ = ρ/2 := by dsimp only [r]; field_simp [hK.ne']; ring
      _ ≤ ρ := half_le_self hρ.le
  have hRoot : ∀ y∈C.carrier,coord.symm y∈P := fun y hy=>
    mem_image_of_mem _ (FrostmanCube.centered_subset_closedBall _ _ _ hy)
  have hAP : A⊆P := fun y hy=>⟨coord y,FrostmanCube.centered_subset_closedBall _ _ _ hy.2,coord.symm_apply_apply y⟩
  have hAm : MeasurableSet A := hS.measurableSet.inter (coord.continuous.measurable (FrostmanCube.carrier_measurable C))
  have hApos : 0<μ A := hxpos.trans_le (measure_mono (fun y hy=>⟨hy.1,FrostmanCube.ball_subset_centered _ _ _ hy.2⟩))
  let μ' := (μ A)⁻¹ • μ.restrict A
  obtain ⟨hμ'p,hμ's,hμ'F⟩ := smoothPatch_normalized_restrict_frostman μ A hAm hApos hF
  letI : IsProbabilityMeasure μ' := hμ'p
  have hμ'P : μ' Pᶜ=0 := measure_mono_null (compl_subset_compl.mpr hAP) hμ's
  have hμ'C : (μ'.map coord) C.carrier=1 := by
    rw [Measure.map_apply coord.continuous.measurable (FrostmanCube.carrier_measurable C)]
    have hnull : μ' (coord ⁻¹' C.carrier)ᶜ=0 :=
      measure_mono_null (compl_subset_compl.mpr (show A⊆coord ⁻¹' C.carrier from inter_subset_right)) hμ's
    have hh := measure_add_measure_compl (μ:=μ') (coord.continuous.measurable (FrostmanCube.carrier_measurable C))
    rw [hnull,add_zero,measure_univ] at hh
    exact hh
  exact ⟨x.1,x.2,C,P,A,hPc,hPv,hPsub,hRoot,inter_subset_left,hAP,hAm,hApos,
    hμ'p,hμ's,hμ'P,hμ'C,hμ'F⟩
end
end Falconer
