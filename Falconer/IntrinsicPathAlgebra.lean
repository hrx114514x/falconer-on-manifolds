import Falconer.IntrinsicLocalComparison
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.Deriv.Add

set_option maxHeartbeats 1000000
open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace BigOperators Topology Interval
namespace Falconer

variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
variable {Q : M → E → ℝ} {x y : M}

noncomputable def IntrinsicPiecewisePath.constant (x : M) (hQ : Q x 0 = 0) :
    IntrinsicPiecewisePath Q x x where
  n := 1
  positive := by simp
  cut i := if i = 0 then 0 else 1
  ordered := by
    intro i j hij
    dsimp only
    split_ifs <;> try norm_num <;> omega
  startTime := by simp
  endTime := by simp
  path := fun _ => x
  start := rfl
  finish := rfl
  continuous := continuousOn_const
  piece := fun _ _ => x
  agrees := by simp
  smooth := fun _ _ _ _ => contMDiffAt_const
  integrable := by
    intro i hi
    simp [mfderiv_const,hQ]

theorem IntrinsicPiecewisePath.constant_length (x : M) (hQ : Q x 0 = 0) :
    (IntrinsicPiecewisePath.constant x hQ).length = 0 := by
  simp [IntrinsicPiecewisePath.constant,IntrinsicPiecewisePath.length,IntrinsicPiecewisePath.speed,hQ]

theorem intrinsic_reflect_mem {a b t : ℝ} (ht : t ∈ Icc (1-b) (1-a)) :
    1-t ∈ Icc a b := by
  constructor <;> linarith [ht.1,ht.2]

theorem intrinsic_reflect_smooth {g : ℝ → M} {t : ℝ}
    (h : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 g (1-t)) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (fun s => g (1-s)) t := by
  have hs : ContDiff ℝ 1 (fun s : ℝ => 1-s) := contDiff_const.sub contDiff_id
  exact h.comp t hs.contDiffAt.contMDiffAt

theorem intrinsic_reflect_speed {g : ℝ → M} {t : ℝ}
    (h : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 g (1-t))
    (hQ : ∀ z v, Q z (-v) = Q z v) :
    Real.sqrt (Q (g (1-t)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s => g (1-s)) t (1:ℝ))) =
      Real.sqrt (Q (g (1-t)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g (1-t) (1:ℝ))) := by
  have hs : HasDerivAt (fun s : ℝ => 1-s) (-1) t := by
    simpa using HasDerivAt.sub (hasDerivAt_const t (1:ℝ)) (hasDerivAt_id t)
  have hm := h.mdifferentiableAt le_rfl
  have hd : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => 1-s) t (1:ℝ) = (-1:ℝ) := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (fun s : ℝ => 1-s) t) (1:ℝ) = -1
    rw [fderiv_deriv,hs.deriv]
  change Real.sqrt (Q (g (1-t))
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (g ∘ (fun s : ℝ => 1-s)) t (1:ℝ))) = _
  rw [mfderiv_comp_apply t hm hs.differentiableAt.mdifferentiableAt,hd,map_neg,hQ]

noncomputable def IntrinsicPiecewisePath.reverse (P : IntrinsicPiecewisePath Q x y)
    (hQ : ∀ z v, Q z (-v) = Q z v) : IntrinsicPiecewisePath Q y x where
  n := P.n
  positive := P.positive
  cut i := 1-P.cut (P.n-i)
  ordered := by
    intro i j hij
    have hh := P.ordered (show P.n-j ≤ P.n-i by omega)
    change 1-P.cut (P.n-i) ≤ 1-P.cut (P.n-j)
    linarith
  startTime := by simp [P.endTime]
  endTime := by simp [P.startTime]
  path := fun t => P.path (1-t)
  start := by simpa using P.finish
  finish := by simpa using P.start
  continuous := by
    apply P.continuous.comp (continuous_const.sub continuous_id).continuousOn
    intro t ht
    change 1-t ∈ Icc (0:ℝ) 1
    constructor <;> linarith [ht.1,ht.2]
  piece := fun i t => P.piece (P.n-1-i) (1-t)
  agrees := by
    intro i hi t ht
    have hidx : P.n-1-i+1 = P.n-i := by omega
    apply P.agrees _ (by omega)
    rw [hidx]
    apply intrinsic_reflect_mem
    rw [show P.n-1-i = P.n-(i+1) by omega]
    exact ht
  smooth := by
    intro i hi t ht
    apply intrinsic_reflect_smooth
    apply P.smooth _ (by omega)
    have hidx : P.n-1-i+1 = P.n-i := by omega
    rw [hidx]
    apply intrinsic_reflect_mem
    rw [show P.n-1-i = P.n-(i+1) by omega]
    exact ht
  integrable := by
    intro i hi
    let j := P.n-1-i
    have hj : j < P.n := by dsimp [j]; omega
    have h₁ : j+1=P.n-i := by dsimp [j]; omega
    have h₂ : j=P.n-(i+1) := by dsimp [j]; omega
    rw [← h₁,← h₂]
    have hh := ((P.integrable j hj).comp_sub_left 1).symm
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have hab : 1-P.cut (j+1) ≤ 1-P.cut j := by linarith [P.ordered (Nat.le_succ j)]
    rw [uIoc_of_le hab] at ht
    exact (intrinsic_reflect_speed (P.smooth j hj _ (intrinsic_reflect_mem (Ioc_subset_Icc_self ht))) hQ).symm

theorem IntrinsicPiecewisePath.reverse_length (P : IntrinsicPiecewisePath Q x y)
    (hQ : ∀ z v, Q z (-v) = Q z v) : (P.reverse hQ).length = P.length := by
  unfold IntrinsicPiecewisePath.length
  rw [← Finset.sum_range_reflect (fun j => ∫ t in P.cut j..P.cut (j+1), P.speed j t) P.n]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < P.n := Finset.mem_range.mp hi
  let j := P.n-1-i
  have hj : j < P.n := by dsimp [j]; omega
  have h₁ : j+1=P.n-i := by dsimp [j]; omega
  have h₂ : j=P.n-(i+1) := by dsimp [j]; omega
  change (∫ t in 1-P.cut (P.n-i)..1-P.cut (P.n-(i+1)), (P.reverse hQ).speed i t) =
    ∫ t in P.cut j..P.cut (j+1), P.speed j t
  rw [← h₁,← h₂]
  have hab : 1-P.cut (j+1) ≤ 1-P.cut j := by linarith [P.ordered (Nat.le_succ j)]
  calc
    _ = ∫ t in 1-P.cut (j+1)..1-P.cut j, P.speed j (1-t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact intrinsic_reflect_speed (P.smooth j hj _ (intrinsic_reflect_mem ht)) hQ
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; simp

noncomputable def intrinsicPathInfimum (Q : M → E → ℝ) (x y : M) : ℝ :=
    sInf ((fun P : IntrinsicPiecewisePath Q x y => P.length) '' univ)

theorem intrinsicPathInfimum_comm (hQ : ∀ z v, Q z (-v) = Q z v) :
    intrinsicPathInfimum Q x y = intrinsicPathInfimum Q y x := by
  unfold intrinsicPathInfimum
  congr 1
  ext v
  constructor <;> rintro ⟨P,_,rfl⟩
  · exact ⟨P.reverse hQ,mem_univ _,P.reverse_length hQ⟩
  · exact ⟨P.reverse hQ,mem_univ _,P.reverse_length hQ⟩

theorem intrinsicPathInfimum_nonneg (h : Nonempty (IntrinsicPiecewisePath Q x y)) :
    0 ≤ intrinsicPathInfimum Q x y := by
  apply le_csInf
  · obtain ⟨P⟩ := h
    exact ⟨_,P,mem_univ _,rfl⟩
  · rintro _ ⟨P,_,rfl⟩
    exact P.length_nonneg

theorem intrinsicPathInfimum_self (hQ : Q x 0 = 0) :
    intrinsicPathInfimum Q x x = 0 := by
  apply le_antisymm
  · have hB : BddBelow ((fun P : IntrinsicPiecewisePath Q x x => P.length) '' univ) :=
      ⟨0,by rintro _ ⟨P,_,rfl⟩; exact P.length_nonneg⟩
    exact csInf_le hB ⟨IntrinsicPiecewisePath.constant x hQ,mem_univ _,IntrinsicPiecewisePath.constant_length x hQ⟩
  · exact intrinsicPathInfimum_nonneg ⟨IntrinsicPiecewisePath.constant x hQ⟩

/-- Exact additive concatenation implies the triangle inequality. Nonempty
path families are explicit, so the real infimum is not used on an empty set. -/
theorem intrinsicPathInfimum_triangle_of_join {z : M}
    (hxy : Nonempty (IntrinsicPiecewisePath Q x y))
    (hyz : Nonempty (IntrinsicPiecewisePath Q y z))
    (hjoin : ∀ (P : IntrinsicPiecewisePath Q x y) (R : IntrinsicPiecewisePath Q y z),
      ∃ T : IntrinsicPiecewisePath Q x z, T.length ≤ P.length + R.length) :
    intrinsicPathInfimum Q x z ≤ intrinsicPathInfimum Q x y + intrinsicPathInfimum Q y z := by
  let L (a b : M) := ((fun P : IntrinsicPiecewisePath Q a b => P.length) '' univ)
  have hb (a b : M) : BddBelow (L a b) := ⟨0,by rintro _ ⟨P,_,rfl⟩; exact P.length_nonneg⟩
  have hn {a b : M} (h : Nonempty (IntrinsicPiecewisePath Q a b)) : (L a b).Nonempty := by
    obtain ⟨P⟩ := h
    exact ⟨_,P,mem_univ _,rfl⟩
  change sInf (L x z) ≤ sInf (L x y) + sInf (L y z)
  by_contra! h
  let ε := (sInf (L x z) - (sInf (L x y) + sInf (L y z)))/3
  have he : 0 < ε := by dsimp [ε]; linarith
  have ex {a b : M} (h : (L a b).Nonempty) :
      ∃ l ∈ L a b, l < sInf (L a b) + ε := by
    by_contra! hh
    have H := le_csInf h hh
    linarith
  obtain ⟨_,⟨P,_,rfl⟩,hP⟩ := ex (hn hxy)
  obtain ⟨_,⟨R,_,rfl⟩,hR⟩ := ex (hn hyz)
  obtain ⟨T,hT⟩ := hjoin P R
  have H := csInf_le (hb x z) (show T.length ∈ L x z from ⟨T,mem_univ _,rfl⟩)
  dsimp [ε] at hP hR
  linarith

end Falconer
