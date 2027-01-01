import Falconer.ActualPositiveCoordinateRoot
import Falconer.SmoothPatchCountableCover
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
variable {d : ℕ}
/-- Every point in a prescribed compact root collar has a genuine small
half-open coordinate cube containing a sufficiently small closed ball,
and its compact convex closure is in the same collar. -/
theorem actual_coordinate_root_at
    (coord : E≃L[ℝ] (Fin d→ℝ)) (x : E) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ C : FrostmanCube d,∃ P : Set E,∃ r>0,
      IsCompact P ∧ Convex ℝ P ∧ P⊆closedBall x ρ ∧
      (∀ y∈C.carrier,coord.symm y∈P) ∧ closedBall x r⊆coord ⁻¹' C.carrier := by
  let K := max 1 ‖coord.symm.toContinuousLinearMap‖
  have hK : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  let q := ρ/(2*K)
  have hq : 0<q := div_pos hρ (by positivity)
  let C := FrostmanCube.centered (coord x) q hq
  let P := coord.symm '' closedBall (coord x) q
  have hPc : IsCompact P := (isCompact_closedBall _ _).image coord.symm.continuous
  have hPv : Convex ℝ P := (convex_closedBall _ _).linear_image coord.symm.toLinearMap
  have hPsub : P⊆closedBall x ρ := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_closedBall.mpr
    have hdist : ‖y-coord x‖≤q := by simpa [dist_eq_norm] using hy
    have hx : coord.symm y-x=coord.symm (y-coord x) := by simp
    rw [dist_eq_norm,hx]
    calc
      _≤‖coord.symm.toContinuousLinearMap‖*‖y-coord x‖ := coord.symm.toContinuousLinearMap.le_opNorm _
      _≤K*q := mul_le_mul (le_max_right _ _) hdist (norm_nonneg _) hK.le
      _=ρ/2 := by dsimp only [q]; field_simp [hK.ne']; ring
      _≤ρ := half_le_self hρ.le
  have hRoot : ∀ y∈C.carrier,coord.symm y∈P := fun y hy=>mem_image_of_mem _ (FrostmanCube.centered_subset_closedBall _ _ _ hy)
  have hO : IsOpen (coord ⁻¹' ball (coord x) q) := isOpen_ball.preimage coord.continuous
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hO x (mem_ball_self hq)
  exact ⟨C,P,r/2,half_pos hr,hPc,hPv,hPsub,hRoot,
    (closedBall_subset_ball (half_lt_self hr)).trans (hsub.trans (preimage_mono (FrostmanCube.ball_subset_centered _ _ _)))⟩

/-- One literal pair of normalized original restrictions preserves
positive mass of an arbitrary measured off-diagonal relation in a
small original collar. Both marginals are supported in genuine small
half-open root cubes, with compact convex coordinate closures and
unchanged Frostman exponent. -/
theorem exists_positive_coordinate_root_pair_relation
    (coord : E≃L[ℝ] (Fin d→ℝ)) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) (hFμ : FrostmanBound μ s) (hFν : FrostmanBound ν s)
    (o : E) (δ : ℝ) (hδ : 0<δ)
    (R : Set (E×E)) (hR : MeasurableSet R) (hpos : 0 < (μ.prod ν) R)
    (hsub : R⊆{p | p.1∈ball o δ ∧ p.2∈ball o δ ∧ p.1≠p.2}) :
    ∃ C D : FrostmanCube d,∃ P Z A B : Set E,
      IsCompact P ∧ IsCompact Z ∧ Convex ℝ P ∧ Convex ℝ Z ∧ Disjoint P Z ∧
      P⊆closedBall o δ ∧ Z⊆closedBall o δ ∧
      (∀ x∈C.carrier,coord.symm x∈P) ∧ (∀ y∈D.carrier,coord.symm y∈Z) ∧
      MeasurableSet A ∧ MeasurableSet B ∧ 0<μ A ∧ 0<ν B ∧
      let μ' := (μ A)⁻¹ • μ.restrict A
      let ν' := (ν B)⁻¹ • ν.restrict B
      IsProbabilityMeasure μ' ∧ IsProbabilityMeasure ν' ∧ μ' Pᶜ=0 ∧ ν' Zᶜ=0 ∧
      (μ'.map coord) C.carrier=1 ∧ (ν'.map coord) D.carrier=1 ∧
      FrostmanBound μ' s ∧ FrostmanBound ν' s ∧ 0 < (μ'.prod ν') R := by
  let prop (A B : Set E) := ∃ C D : FrostmanCube d,∃ P Z : Set E,
    IsCompact P ∧ IsCompact Z ∧ Convex ℝ P ∧ Convex ℝ Z ∧ Disjoint P Z ∧
    P⊆closedBall o δ ∧ Z⊆closedBall o δ ∧
    (∀ x∈C.carrier,coord.symm x∈P) ∧ (∀ y∈D.carrier,coord.symm y∈Z) ∧
    A⊆coord ⁻¹' C.carrier ∧ B⊆coord ⁻¹' D.carrier
  have hLoc : ∀ p∈R,∃ r>0,prop (closedBall p.1 r) (closedBall p.2 r) := by
    intro p hp
    have hp' := hsub hp
    have hx : dist p.1 o<δ := mem_ball.mp hp'.1
    have hy : dist p.2 o<δ := mem_ball.mp hp'.2.1
    have hd : 0<dist p.1 p.2 := dist_pos.mpr hp'.2.2
    let ρ := min (dist p.1 p.2/4) (min (δ-dist p.1 o) (δ-dist p.2 o))
    have hρ : 0<ρ := lt_min (div_pos hd (by norm_num)) (lt_min (sub_pos.mpr hx) (sub_pos.mpr hy))
    obtain ⟨C,P,r,hr,hPc,hPv,hPsub,hRoot,hC⟩ := actual_coordinate_root_at coord p.1 ρ hρ
    obtain ⟨D,Z,t,ht,hZc,hZv,hZsub,hRoot',hD⟩ := actual_coordinate_root_at coord p.2 ρ hρ
    have hdis : Disjoint P Z := by
      apply Set.disjoint_left.mpr
      intro u hu huz
      have h₁ := mem_closedBall.mp (hPsub hu)
      have h₂ := mem_closedBall.mp (hZsub huz)
      have hdist := dist_triangle p.1 u p.2
      rw [dist_comm p.1 u] at hdist
      have hρd : ρ≤dist p.1 p.2/4 := min_le_left _ _
      linarith
    have hPo : P⊆closedBall o δ := by
      intro u hu
      apply mem_closedBall.mpr
      have h₁ := mem_closedBall.mp (hPsub hu)
      have h₂ := dist_triangle u p.1 o
      have hρx : ρ≤δ-dist p.1 o := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hZo : Z⊆closedBall o δ := by
      intro u hu
      apply mem_closedBall.mpr
      have h₁ := mem_closedBall.mp (hZsub hu)
      have h₂ := dist_triangle u p.2 o
      have hρy : ρ≤δ-dist p.2 o := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    exact ⟨min r t,lt_min hr ht,C,D,P,Z,hPc,hZc,hPv,hZv,hdis,hPo,hZo,hRoot,hRoot',
      (closedBall_subset_closedBall (min_le_left _ _)).trans hC,
      (closedBall_subset_closedBall (min_le_right _ _)).trans hD⟩
  obtain ⟨p,r,hr,hprop,hAc,hBc,hRpos,hApos,hBpos⟩ := smoothPatch_positive_compact_rectangle μ ν R hpos prop hLoc
  let A := closedBall p.1 r
  let B := closedBall p.2 r
  obtain ⟨C,D,P,Z,hPc,hZc,hPv,hZv,hdis,hPo,hZo,hRoot,hRoot',hCA,hDB⟩ := hprop
  have hAP : A⊆P := fun x hx=>by simpa using hRoot (coord x) (hCA hx)
  have hBZ : B⊆Z := fun x hx=>by simpa using hRoot' (coord x) (hDB hx)
  let μ' := (μ A)⁻¹ • μ.restrict A
  let ν' := (ν B)⁻¹ • ν.restrict B
  have hAm : MeasurableSet A := hAc.measurableSet
  have hBm : MeasurableSet B := hBc.measurableSet
  obtain ⟨hμ'p,hμ'A,hμ'F⟩ := smoothPatch_normalized_restrict_frostman μ A hAm hApos hFμ
  obtain ⟨hν'p,hν'B,hν'F⟩ := smoothPatch_normalized_restrict_frostman ν B hBm hBpos hFν
  letI : IsProbabilityMeasure μ' := hμ'p
  letI : IsProbabilityMeasure ν' := hν'p
  have hμ'P : μ' Pᶜ=0 := measure_mono_null (compl_subset_compl.mpr hAP) hμ'A
  have hν'Z : ν' Zᶜ=0 := measure_mono_null (compl_subset_compl.mpr hBZ) hν'B
  have hμ'C : (μ'.map coord) C.carrier=1 := by
    rw [Measure.map_apply coord.continuous.measurable C.carrier_measurable]
    have hnull : μ' (coord ⁻¹' C.carrier)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr hCA) hμ'A
    have hh := measure_add_measure_compl (μ:=μ') (coord.continuous.measurable C.carrier_measurable)
    rw [hnull,add_zero,measure_univ] at hh
    exact hh
  have hν'D : (ν'.map coord) D.carrier=1 := by
    rw [Measure.map_apply coord.continuous.measurable D.carrier_measurable]
    have hnull : ν' (coord ⁻¹' D.carrier)ᶜ=0 := measure_mono_null (compl_subset_compl.mpr hDB) hν'B
    have hh := measure_add_measure_compl (μ:=ν') (coord.continuous.measurable D.carrier_measurable)
    rw [hnull,add_zero,measure_univ] at hh
    exact hh
  have hμr : μ.restrict A≪μ' := by
    have he : μ A • μ'=μ.restrict A := by
      dsimp [μ']; rw [smul_smul,ENNReal.mul_inv_cancel hApos.ne' (measure_ne_top _ _),one_smul]
    conv_lhs=>rw [←he]
    exact Measure.smul_absolutelyContinuous
  have hνr : ν.restrict B≪ν' := by
    have he : ν B • ν'=ν.restrict B := by
      dsimp [ν']; rw [smul_smul,ENNReal.mul_inv_cancel hBpos.ne' (measure_ne_top _ _),one_smul]
    conv_lhs=>rw [←he]
    exact Measure.smul_absolutelyContinuous
  have hpos' : 0 < (μ'.prod ν') R := by
    by_contra! hn
    have hnull := (hμr.prod hνr) (nonpos_iff_eq_zero.mp hn)
    rw [Measure.prod_restrict,Measure.restrict_apply hR] at hnull
    exact hRpos.ne' hnull
  exact ⟨C,D,P,Z,A,B,hPc,hZc,hPv,hZv,hdis,hPo,hZo,hRoot,hRoot',hAm,hBm,hApos,hBpos,
    hμ'p,hν'p,hμ'P,hν'Z,hμ'C,hν'D,hμ'F,hν'F,hpos'⟩
end
end Falconer
