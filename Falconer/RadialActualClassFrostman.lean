import Falconer.RadialActualClassDensity

/-! The manuscript's conditional ball bound (4a) for the actual original
class and the true parent containing a retained witness. Only the two
profile bounds are used internally; the concrete retained-label bracket
lemma supplies them from one original representative. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}

/-- Every member path of the retained labelled class has both true
ancestor mass bounds, derived from the same representative's envelope.
The supplied brackets are an actual list of sample depths, with maximal
normalized gap. -/
theorem radialRetainedLabel_profile (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier=1)
    (lam : ℝ) (hlam : 0≤lam) (N : ℕ) (hN : 0<N)
    (step gap : ℝ) (hstep : 0<step)
    (depths : List ℕ)
    (hbracket : ∀ j ≤ N, ∃ l v : ℕ, l≤j ∧ j≤v ∧ v≤N ∧
      l∈depths ∧ v∈depths ∧ (v:ℝ)/N-(l:ℝ)/N≤gap)
    (p q : List (Fin d → Bool))
    (hp : p∈C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (hq : q∈C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (heq : C.radialOriginalLabel μ ((2:ℝ)^N) step depths p =
      C.radialOriginalLabel μ ((2:ℝ)^N) step depths q)
    (j : ℕ) (hj : j≤N) :
    let R := (2:ℝ)^N
    let m := dyadicAncestryEnvelope N (d:ℝ)
      (fun k => ancestryLogMass R (C.radialAncestorMass μ p k))
    let e := step + (d:ℝ)*gap + 2*lam
    R^(-m ((j:ℝ)/N)-e) ≤ C.radialAncestorMass μ q j ∧
      C.radialAncestorMass μ q j ≤ R^(-m ((j:ℝ)/N)+e) := by
  classical
  have hR : 1<(2:ℝ)^N := one_lt_pow₀ (by norm_num) hN.ne'
  have hpl := C.radialRetainedLeaves_length μ _ _ p hp
  have hql := C.radialRetainedLeaves_length μ _ _ q hq
  have hpp := (Real.rpow_pos_of_pos (by linarith : 0<(2:ℝ)^N) (-(d:ℝ)-lam)).trans_le
    (C.radialRetainedLeaves_lower μ hroot lam N hN p hp)
  have hqq := (Real.rpow_pos_of_pos (by linarith : 0<(2:ℝ)^N) (-(d:ℝ)-lam)).trans_le
    (C.radialRetainedLeaves_lower μ hroot lam N hN q hq)
  obtain ⟨z,hz,hgood⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨l,v,hlj,hjv,hv,hl,hvs,hgap⟩ := hbracket j hj
  exact C.radialOriginalLabel_bracket_mass μ ((2:ℝ)^N) step d lam gap hR hstep
    (by positivity) hlam depths p q N hN hpl hql hpp hqq
    (fun i _ k hk hik => C.radialAncestorBad_avoid_childReal μ lam N hN p hpl hz hgood i k hik hk)
    heq l j v hlj hjv hv hl hvs hgap

/-- A nonempty intersection of an original labelled class with a true
depth-j cell identifies a class terminal path having that ancestor. -/
theorem radialOriginalClass_meets_prefix (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool)))
    (N : ℕ) (hlen : ∀ p∈P, p.length=N) (L : List ℕ)
    (v : List (Fin d → Bool)) (hv : v.length≤N)
    (h : (C.radialOriginalClass μ R step depths P L ∩ (C.descend v).carrier).Nonempty) :
    ∃ p ∈ P, C.radialOriginalLabel μ R step depths p = L ∧ p.take v.length=v := by
  classical
  obtain ⟨x,hx,hxv⟩ := h
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
  have hpl := hlen p (Finset.mem_filter.mp hp).1
  refine ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,?_⟩
  exact C.descend_eq_of_mem _ _ (by simp [List.length_take,hpl,Nat.min_eq_left hv])
    (C.descend_take_subset p v.length hxp) hxv

/-- The actual class law has a uniform upper bound on every cell at the
given depth. Empty intersections cost zero, while a nonempty one gives
an actual full original terminal path (not a chosen surviving witness). -/
theorem radialOriginalClass_prefix_upper (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool)))
    (N : ℕ) (hlen : ∀ p∈P, p.length=N) (L : List ℕ)
    (j : ℕ) (hj : j≤N) (M : ℝ) (hM : 0≤M)
    (hupper : ∀ p∈P, C.radialOriginalLabel μ R step depths p=L →
      C.radialAncestorMass μ p j ≤ M)
    (v : List (Fin d → Bool)) (hv : v.length=j) :
    (μ.restrict (C.radialOriginalClass μ R step depths P L)) (C.descend v).carrier ≤ ENNReal.ofReal M := by
  let K := C.radialOriginalClass μ R step depths P L
  have hKm := C.radialOriginalClass_measurable μ R step depths P L
  rw [show C.radialOriginalClass μ R step depths P L=K from rfl,
    Measure.restrict_apply' hKm,inter_comm]
  by_cases hn : (K ∩ (C.descend v).carrier).Nonempty
  · obtain ⟨p,hp,heq,he⟩ := C.radialOriginalClass_meets_prefix μ R step depths P N hlen L v
      (by omega) hn
    rw [hv] at he
    have hm := hupper p hp heq
    rw [radialAncestorMass,he] at hm
    apply (measure_mono inter_subset_right).trans
    simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hm
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty]
    exact zero_le _

/-- Direct conditional parent bound from the actual two-sided label
profile and retained class-density lower bound, exactly (4a) at depth j.
Radius is one physical depth-j side, with constant 7^d. -/
theorem radialOriginalClass_conditional_ball (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (R step lam e : ℝ) (hR : 0<R)
    (depths : List ℕ) (P : Finset (List (Fin d → Bool))) (N : ℕ)
    (hlen : ∀ p∈P, p.length=N) (L : List ℕ) (m : ℕ → ℝ)
    (i j : ℕ) (hij : i≤j) (hj : j≤N)
    (parent : List (Fin d → Bool)) (hparent : parent.length=i)
    (hupper : ∀ p∈P, C.radialOriginalLabel μ R step depths p=L →
      C.radialAncestorMass μ p j ≤ R^(-m j+e))
    (hparlower : R^(-m i-e) ≤ μ.real (C.descend parent).carrier)
    (hdensity : ENNReal.ofReal (R^(-lam))*μ (C.descend parent).carrier ≤
      (μ.restrict (C.radialOriginalClass μ R step depths P L)) (C.descend parent).carrier)
    (z : Fin d → ℝ) (r : ℝ) (hr : r ≤ C.side / 2^j) :
    radialActualParentLaw μ (C.radialOriginalClass μ R step depths P L) (C.descend parent).carrier
      (closedBall z r) ≤ (7^d:ℕ) * ENNReal.ofReal (R^(m i-m j+2*e+lam)) := by
  let K := C.radialOriginalClass μ R step depths P L
  let ν := μ.restrict K
  let Q := C.descend parent
  let M := ENNReal.ofReal (R^(m i-m j+2*e+lam))
  have hparentPos : μ Q.carrier ≠ 0 := by
    intro hzero
    rw [measureReal_def,show (C.descend parent).carrier=Q.carrier from rfl,hzero,ENNReal.toReal_zero] at hparlower
    exact (not_le_of_gt (Real.rpow_pos_of_pos hR _)) hparlower
  have hνQ : ν Q.carrier ≠ 0 := ne_of_gt
    ((ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _))) hparentPos).trans_le hdensity)
  have hside : C.side / 2^j = Q.side / 2^(j-i) := by
    rw [show Q.side=C.side/2^i by simp [Q,C.descend_side,hparent],div_div,← pow_add,
      Nat.add_sub_of_le hij]
  have hmul : ENNReal.ofReal (R^(-m j+e)) ≤ M * ν Q.carrier := by
    have hlo : ENNReal.ofReal (R^(-m i-e)) ≤ μ Q.carrier := by
      simpa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),Q] using
        ENNReal.ofReal_le_ofReal hparlower
    calc
      _ = M * (ENNReal.ofReal (R^(-lam))*ENNReal.ofReal (R^(-m i-e))) := by
        dsimp [M]
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_add hR,← Real.rpow_add hR]
        congr 1
        congr 1
        ring
      _ ≤ M * (ENNReal.ofReal (R^(-lam))*μ Q.carrier) :=
        mul_le_mul_left' (mul_le_mul_left' hlo _) _
      _ ≤ M * ν Q.carrier := mul_le_mul_left' hdensity _
  have hbudget : ∀ p : List (Fin d → Bool), p.length=j-i →
      ν (Q.descend p).carrier ≤ M * ν Q.carrier := by
    intro p hp
    rw [show Q.descend p = C.descend (parent++p) by rw [FrostmanCube.descend_append]]
    apply (C.radialOriginalClass_prefix_upper μ R step depths P N hlen L j hj _
      (Real.rpow_nonneg hR.le _) hupper (parent++p) (by simp [hparent,hp,Nat.add_sub_of_le hij])).trans hmul
  exact conditionalLaw_closedBall_level_le ν Q (j-i) M hbudget hνQ (measure_ne_top _ _) (hside ▸ hr)

/-- Fully instantiate (4a) from the original retained labels and one
retained witness in a parent. There is no independent profile or
parent-density assumption: both are already derived from actual
retained-leaf and thin-class deletion. -/
theorem radialRetainedLabel_conditional_ball (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hroot : μ C.carrier=1)
    (lam : ℝ) (hlam : 0≤lam) (N : ℕ) (hN : 0<N)
    (step gap : ℝ) (hstep : 0<step) (depths : List ℕ)
    (hbracket : ∀ j ≤ N, ∃ l v : ℕ, l≤j ∧ j≤v ∧ v≤N ∧
      l∈depths ∧ v∈depths ∧ (v:ℝ)/N-(l:ℝ)/N≤gap)
    (ref : List (Fin d → Bool))
    (href : ref∈C.radialRetainedLeaves μ (ENNReal.ofReal (((2:ℝ)^N)^(-lam))) N)
    (i j : ℕ) (hij : i≤j) (hj : j≤N)
    (parent : List (Fin d → Bool)) (hparent : parent.length=i)
    (x : Fin d → ℝ) (hxQ : x∈(C.descend parent).carrier)
    (hx : let R := (2:ℝ)^N
      let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
      x ∈ C.radialOriginalClass μ R step depths P (C.radialOriginalLabel μ R step depths ref))
    (hgood : let R := (2:ℝ)^N
      let ε := ENNReal.ofReal (R^(-lam))
      let P := C.radialRetainedLeaves μ ε N
      let S := P.image (C.radialOriginalLabel μ R step depths)
      x ∉ C.radialClassDensityBad μ S (C.radialOriginalClass μ R step depths P) ε N)
    (z : Fin d → ℝ) (r : ℝ) (hr : r ≤ C.side / 2^j) :
    let R := (2:ℝ)^N
    let P := C.radialRetainedLeaves μ (ENNReal.ofReal (R^(-lam))) N
    let m := fun k : ℕ => dyadicAncestryEnvelope N (d:ℝ)
      (fun l => ancestryLogMass R (C.radialAncestorMass μ ref l)) ((k:ℝ)/N)
    let e := step+(d:ℝ)*gap+2*lam
    radialActualParentLaw μ (C.radialOriginalClass μ R step depths P
      (C.radialOriginalLabel μ R step depths ref)) (C.descend parent).carrier
      (closedBall z r) ≤ (7^d:ℕ)*ENNReal.ofReal (R^(m i-m j+2*e+lam)) := by
  classical
  dsimp at hx hgood ⊢
  let R := (2:ℝ)^N
  let ε := ENNReal.ofReal (R^(-lam))
  let P := C.radialRetainedLeaves μ ε N
  let S := P.image (C.radialOriginalLabel μ R step depths)
  let L := C.radialOriginalLabel μ R step depths ref
  let K := C.radialOriginalClass μ R step depths P
  let m := fun k : ℕ => dyadicAncestryEnvelope N (d:ℝ)
    (fun l => ancestryLogMass R (C.radialAncestorMass μ ref l)) ((k:ℝ)/N)
  let e := step+(d:ℝ)*gap+2*lam
  have hlen := C.radialRetainedLeaves_length μ ε N
  have hL : L∈S := Finset.mem_image.mpr ⟨ref,href,rfl⟩
  have hparent' : parent.length≤N := by omega
  obtain ⟨p,hp,hpL,hpancestor⟩ := C.radialOriginalClass_meets_prefix μ R step depths P N
    hlen L parent hparent' ⟨x,hx,hxQ⟩
  rw [hparent] at hpancestor
  have hplower := (C.radialRetainedLabel_profile μ hroot lam hlam N hN step gap hstep depths hbracket
    ref p href hp hpL.symm i (hij.trans hj)).1
  change R^(-m i-e) ≤ C.radialAncestorMass μ p i at hplower
  rw [radialAncestorMass,hpancestor] at hplower
  have hdensity := C.radialClassDensityBad_avoid μ S K ε N hgood hL hx (hij.trans hj) parent
    hparent hxQ
  have hKmeas := C.radialOriginalClass_measurable μ R step depths P L
  have hden : ε*μ (C.descend parent).carrier ≤ (μ.restrict (K L)) (C.descend parent).carrier := by
    rw [Measure.restrict_apply' hKmeas,inter_comm]
    exact hdensity
  apply C.radialOriginalClass_conditional_ball μ R step lam e (by positivity) depths P N hlen L
    m i j hij hj parent hparent ?_ hplower hden z r hr
  intro q hq hqL
  exact (C.radialRetainedLabel_profile μ hroot lam hlam N hN step gap hstep depths hbracket
    ref q href hq hqL.symm j hj).2

end
end FrostmanCube
end Falconer
