import Falconer.ActualLiteralNamedFarShellSelect
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N : ℕ}

/-- Original far error integrals pay only actual original parent
masses. The regular model bound cancels M_a^4 in the genuine
normalization, leaving a fixed polynomial power in the global scale. -/
theorem actualLiteralFar_error_normalize_sum
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (P Q : List (Fin d→Bool)) (a v : ℕ) (hN : 0<N)
    (hM : 0<ctx.mass a) (hv : v≤N)
    (err : ℝ) (C : ℝ≥0∞)
    (hP : ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤
      ENNReal.ofReal (((2:ℝ)^N)^err*ctx.mass a))
    (hQ : ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube Q)≤
      ENNReal.ofReal (((2:ℝ)^N)^err*ctx.mass a))
    (Jset : Finset ℕ) :
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let B := fun j=>((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand (E:=E) j
    let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
    ENNReal.ofReal (((2:ℝ)^N)^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))/(ctx.mass a)^4)*(∑ j∈Jset,C*ρ (B j))≤
      C*ENNReal.ofReal (((2:ℝ)^N)^((d:ℝ)+4*err)) := by
  dsimp only
  let R := (2:ℝ)^N
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let B := fun j=>((X×ˢX)×ˢ(Y×ˢY))∩actualFarDyadicBand (E:=E) j
  let ρ := (ctx.measure.prod ctx.measure).prod (ctx.measure.prod ctx.measure)
  have hR : 0<R := by dsimp [R]; positivity
  have hR₁ : 1≤R := one_le_pow₀ (by norm_num)
  have hXm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend P)
  have hYm := suffixPhysicalCube_measurable ctx.basis ctx.origin (ctx.cube.descend Q)
  have hdis : Set.PairwiseDisjoint (↑Jset) B := by
    intro i hi j hj hij
    exact (actualFarDyadicBand_disjoint (E:=E) Jset hi hj hij).mono inter_subset_right inter_subset_right
  have hsum : (∑ j∈Jset,ρ (B j))=ρ (⋃ j∈Jset,B j) :=
    (measure_biUnion_finset hdis (fun j _=>((hXm.prod hXm).prod (hYm.prod hYm)).inter (actualFarDyadicBand_measurable j))).symm
  have hmass : (∑ j∈Jset,ρ (B j))≤ENNReal.ofReal ((R^err*ctx.mass a)^4) := by
    rw [hsum]
    refine (measure_mono (show (⋃ j∈Jset,B j)⊆((X×ˢX)×ˢ(Y×ˢY)) from by
      intro z hz; obtain ⟨j,hj,hz'⟩ := mem_iUnion₂.mp hz; exact hz'.1)).trans ?_
    dsimp [ρ]
    rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod]
    have H := mul_le_mul' (mul_le_mul' hP hP) (mul_le_mul' hQ hQ)
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)] at H
    exact H.trans_eq (by congr 1; ring)
  have hv' : (v:ℝ)/N≤1 := (div_le_one₀ (by exact_mod_cast hN)).2 (by exact_mod_cast hv)
  have he : (d:ℝ)*((v:ℝ)/N-(a:ℝ)/N)≤d := by
    have H : (v:ℝ)/N-(a:ℝ)/N≤1 := by
      have hh : 0≤(a:ℝ)/N := by positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg d)]
  rw [←Finset.mul_sum]
  calc
    _ ≤ ENNReal.ofReal (R^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))/(ctx.mass a)^4)*(C*ENNReal.ofReal ((R^err*ctx.mass a)^4)) :=
      mul_le_mul_left' (mul_le_mul_left' hmass _) _
    _ = C*ENNReal.ofReal ((R^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))/(ctx.mass a)^4)*(R^err*ctx.mass a)^4) := by
      rw [show ENNReal.ofReal (R^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))/(ctx.mass a)^4)*(C*ENNReal.ofReal ((R^err*ctx.mass a)^4))=
        C*(ENNReal.ofReal (R^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))/(ctx.mass a)^4)*ENNReal.ofReal ((R^err*ctx.mass a)^4)) by ac_rfl,
        ←ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_left'
      apply ENNReal.ofReal_le_ofReal
      have h1 : (R^err*ctx.mass a)^4=(R^err)^4*(ctx.mass a)^4 := mul_pow _ _ _
      rw [h1]
      calc
        _ = R^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N))*(R^err)^4 := by field_simp [hM.ne'] <;> ring
        _ = R^((d:ℝ)*((v:ℝ)/N-(a:ℝ)/N)+4*err) := by
          rw [←Real.rpow_natCast,←Real.rpow_mul hR.le,←Real.rpow_add hR]
          congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)

end
end Falconer
