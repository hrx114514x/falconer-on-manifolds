import Falconer.ActualPlateAnalyticFilters
open Set MeasureTheory Metric
open scoped ENNReal symmDiff
namespace Falconer
namespace FrostmanCube
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Pay the finitely many initial depths of the actual plate tail,
preserving the same fixed positive limit and exact coarse family. -/
theorem plateAmbientFamily_all_depth_tail
    (C D : FrostmanCube d) (coord : E≃L[ℝ] (Fin d→ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E→E) (R : Set (E×E)) (k : ℕ) (ω b : ℝ)
    (Fam : PlateAmbientFamily C D coord μ ν Log R k ω b) :
    ∃ c:ℝ,0<c ∧ ∃ K≥(0:ℝ),∀ N,
      (μ.prod ν) (Fam.Γ∆Fam.ΓN N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-c)) := by
  let c := Fam.tail_exp
  let a := (2:ℝ)^(-c)
  have hc : 0<c := Fam.tail_exp_pos
  have ha : 0<a := by positivity
  have ha1 : a<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hc)
  have hpow (N:ℕ) : ((2:ℝ)^N)^(-c)=a^N := by
    dsimp [a]
    rw [← Real.rpow_natCast,← Real.rpow_natCast ((2:ℝ)^(-c)),←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm]
  let K := max Fam.tail_const.toReal (a^Fam.tail_depth)⁻¹
  have hK : 0≤K := ENNReal.toReal_nonneg.trans (le_max_left _ _)
  refine ⟨c,hc,K,hK,?_⟩
  intro N
  have hsym : Fam.Γ∆Fam.ΓN N=Fam.ΓN N\Fam.Γ := by
    rw [symmDiff_def,Set.diff_eq_empty.mpr (Fam.subset_N N)]
    simp
  rw [hsym]
  by_cases hN : Fam.tail_depth≤N
  · have h := Fam.tail N hN
    refine h.trans ?_
    have hscale : (plateScale N)^Fam.tail_exp=((2:ℝ)^N)^(-c) := by
      dsimp [plateScale,c]
      rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
      congr 1
      ring
    rw [hscale,←ENNReal.ofReal_toReal (ne_top_of_lt Fam.tail_const_fin),←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply (measure_mono (subset_univ _)).trans
    rw [measure_univ,←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [hpow]
    calc
      1=(a^Fam.tail_depth)⁻¹*(a^Fam.tail_depth) := by rw [inv_mul_cancel₀ (by positivity)]
      _≤(a^Fam.tail_depth)⁻¹*a^N := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha1.le (le_of_not_ge hN)) (by positivity)
      _≤K*a^N := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
/-- The original finite-resolution analytic data: disjoint actual
half-open rows and one fixed positive limit, with total original mass
error at every depth and same-A two-sided directional cap tests. -/
theorem plateAmbientFamily_same_angle_all_depth
    (C D : FrostmanCube d) (coord : E≃L[ℝ] (Fin d→ℝ))
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Log : E×E→E) (R : Set (E×E)) (k : ℕ) (ω b ξ : ℝ)
    (hω : 0≤ω) (hω1 : ω≤1) (hξ : (d:ℝ)*ω≤ξ)
    (Fam : PlateAmbientFamily C D coord μ ν Log R k ω b)
    (w : E→E→E) (S σ : ℝ)
    (G : ℕ→Set (E×E)) (hG : ∀ N,MeasurableSet (G N) ∧ G N⊆Fam.ΓN N ∧
      radialCapEstimate (radialOriginalPinTest μ ν w (fun y x=>w x y)) (G N) S σ N)
    (e K : ℝ) (he : 0<e) (hK : 0≤K)
    (hloss : ∀ N,(μ.prod ν) (Fam.ΓN N\G N)≤ENNReal.ofReal (K*((2:ℝ)^N)^(-e))) :
    ∃ I : ℕ→Finset (PlateAddr d), ∃ A B : ℕ→PlateAddr d→Set E,
      (∀ N,(I N).card≤((2:ℝ)^N)^ξ) ∧
      (∀ N i,i∈I N→MeasurableSet (A N i) ∧ MeasurableSet (B N i)) ∧
      (∀ N i,i∈I N→∀ j,j∈I N→i≠j→Disjoint (A N i×ˢB N i) (A N j×ˢB N j)) ∧
      (∀ N,Fam.ΓN N=⋃ i∈I N,A N i×ˢB N i) ∧
      ∃ c:ℝ,0<c ∧ ∃ H≥(0:ℝ),∀ N,
        (μ.prod ν) (Fam.Γ∆Fam.ΓN N)+(μ.prod ν) (Fam.ΓN N\G N)≤
          ENNReal.ofReal (H*((2:ℝ)^N)^(-c)) ∧
        radialCapEstimate (radialOriginalPinTest μ ν w (fun y x=>w x y)) (G N) S σ N := by
  classical
  have hr N := plateAmbientCoarse_disjoint_rectangles C D coord Fam.grid ω hω hω1 Fam.depth N
  choose I hI A B hAB hdis heq using hr
  refine ⟨I,A,B,?_,hAB,?_,?_,?_⟩
  · intro N
    refine (hI N).trans ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg (α:=ℝ) N)])
  · intro N i hi j hj hij
    exact hdis N i hi j hj hij
  · intro N
    rw [Fam.ΓN_exact N,heq N]
  · obtain ⟨p,hp,B,hB,hTail⟩ := plateAmbientFamily_all_depth_tail C D coord μ ν Log R k ω b Fam
    let c := min p e
    have hc : 0<c := lt_min hp he
    refine ⟨c,hc,B+K,add_nonneg hB hK,?_⟩
    intro N
    refine ⟨?_,(hG N).2.2⟩
    have hbase : (1:ℝ)≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
    have hpc : ((2:ℝ)^N)^(-p)≤((2:ℝ)^N)^(-c) :=
      Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_left _ _))
    have hec : ((2:ℝ)^N)^(-e)≤((2:ℝ)^N)^(-c) :=
      Real.rpow_le_rpow_of_exponent_le hbase (neg_le_neg (min_le_right _ _))
    calc
      _≤ENNReal.ofReal (B*((2:ℝ)^N)^(-p))+ENNReal.ofReal (K*((2:ℝ)^N)^(-e)) :=
        add_le_add (hTail N) (hloss N)
      _≤ENNReal.ofReal (B*((2:ℝ)^N)^(-c))+ENNReal.ofReal (K*((2:ℝ)^N)^(-c)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpc hB))
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hec hK))
      _=_ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
end
end FrostmanCube
end Falconer
