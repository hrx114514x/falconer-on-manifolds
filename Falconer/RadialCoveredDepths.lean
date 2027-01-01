import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! The fixed-relation all-radius corollary of finite radial estimates.
Unbounded admissible depths alone do not give the required scale loss:
the explicit depth-coverage condition below supplies a comparable next
admissible depth. The infinite deletion is from the original measure. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

def radialDepthGood {X : Type*} (Γ : Set X) (D : ℕ → Set X)
    (A : Set ℕ) (m : ℕ) : Set X := by
  classical
  exact Γ \ ⋃ n : ℕ, if m ≤ n ∧ n ∈ A then D n else ∅

theorem radialDepthGood_measurable {X : Type*} [MeasurableSpace X]
    (Γ : Set X) (D : ℕ → Set X) (A : Set ℕ) (m : ℕ)
    (hΓ : MeasurableSet Γ) (hD : ∀ n, MeasurableSet (D n)) :
    MeasurableSet (radialDepthGood Γ D A m) := by
  classical
  apply hΓ.diff
  apply MeasurableSet.iUnion
  intro n
  split_ifs <;> simp_all

theorem radialDepthGood_subset {X : Type*} (Γ : Set X) (D : ℕ → Set X)
    (A : Set ℕ) (m : ℕ) :
    radialDepthGood Γ D A m ⊆ Γ := diff_subset

theorem radialDepthGood_avoids {X : Type*} (Γ : Set X) (D : ℕ → Set X)
    (A : Set ℕ) {m n : ℕ} (hm : m ≤ n) (hn : n ∈ A) :
    radialDepthGood Γ D A m ⊆ Γ \ D n := by
  classical
  intro x hx
  refine ⟨hx.1,?_⟩
  intro hd
  exact hx.2 (mem_iUnion.mpr ⟨n,by simpa [hm,hn] using hd⟩)

theorem radialDepthGood_loss {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Γ : Set X) (D : ℕ → Set X) (A : Set ℕ)
    (m : ℕ) (C q : ℝ≥0∞)
    (hD : ∀ n ∈ A, μ (D n) ≤ C*q^n) :
    μ (Γ \ radialDepthGood Γ D A m) ≤ C*q^m*(1-q)⁻¹ := by
  classical
  let F := fun k : ℕ => if m+k ∈ A then D (m+k) else ∅
  have hs : Γ \ radialDepthGood Γ D A m ⊆ ⋃ k, F k := by
    intro x hx
    have ht : x ∈ ⋃ n : ℕ, if m ≤ n ∧ n ∈ A then D n else ∅ := by
      by_contra h
      exact hx.2 ⟨hx.1,h⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    split_ifs at hn with h
    · refine mem_iUnion.mpr ⟨n-m,?_⟩
      simpa [F,Nat.add_sub_of_le h.1,h.2] using hn
    · exact False.elim hn
  calc
    _ ≤ μ (⋃ k, F k) := measure_mono hs
    _ ≤ ∑' k, μ (F k) := measure_iUnion_le _
    _ ≤ ∑' k, C*q^(m+k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : m+k ∈ A
      · simpa [F,hk] using hD (m+k) hk
      · simp [F,hk]
    _ = C*q^m*(1-q)⁻¹ := by
      simp_rw [pow_add,← mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

/-- A finite prefactor and a geometric decay allow arbitrarily large
starting depths retaining positive original mass. -/
theorem radialDepthGood_positive {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (Γ : Set X) (D : ℕ → Set X) (A : Set ℕ)
    (m₀ : ℕ) {C q : ℝ≥0∞} (hC : C ≠ ⊤) (hq : q < 1)
    (hΓ : 0 < μ Γ) (hD : ∀ n ∈ A, μ (D n) ≤ C*q^n) :
    ∃ m ≥ m₀, 0 < μ (radialDepthGood Γ D A m) := by
  have hf : C*(1-q)⁻¹ ≠ ⊤ :=
    (ENNReal.mul_lt_top hC.lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq))).ne
  have hlim : Tendsto (fun n : ℕ => (C*(1-q)⁻¹)*q^n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
      (Or.inr hf)
  obtain ⟨m,hm,hsmall⟩ := ((eventually_ge_atTop m₀).and (hlim.eventually (gt_mem_nhds hΓ))).exists
  have hh := radialDepthGood_loss μ Γ D A m C q hD
  have hs : μ (Γ \ radialDepthGood Γ D A m) < μ Γ :=
    hh.trans_lt (by simpa [mul_assoc,mul_comm,mul_left_comm] using hsmall)
  refine ⟨m,hm,?_⟩
  by_contra h
  have hzero : μ (radialDepthGood Γ D A m) = 0 := le_antisymm (not_lt.mp h) bot_le
  have hsub : Γ ⊆ (Γ \ radialDepthGood Γ D A m) ∪ radialDepthGood Γ D A m := by
    intro x hx
    by_cases hh : x ∈ radialDepthGood Γ D A m
    · exact Or.inr hh
    · exact Or.inl ⟨hx,hh⟩
  have hb := (measure_mono (μ:=μ) hsub).trans (measure_union_le _ _)
  rw [hzero,add_zero] at hb
  exact (not_lt_of_ge hb) hs

/-- Logarithmic radius choice and explicit scale-comparability correction.
When e K ≤ ε, the loss 2^(eN) at an admissible depth N≤KM can be paid
by r^-ε, up to a fixed starting-depth constant. -/
theorem radial_covered_radius_slack (A : Set ℕ) (m : ℕ)
    {K e ε τ r : ℝ} (he : 0 ≤ e) (hε : 0 ≤ ε)
    (hKe : e*K ≤ ε)
    (hcover : ∀ M ≥ m, ∃ N ≥ M, N ∈ A ∧ (N:ℝ) ≤ K*(M:ℝ))
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ N ≥ m, N ∈ A ∧ (2:ℝ)^(-(N:ℝ)) ≤ r ∧
      (2:ℝ)^(e*N)*r^τ ≤ (2:ℝ)^(ε*((m:ℝ)+1))*r^(τ-ε) := by
  let z := -Real.log r / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : 0 ≤ z := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hr.le hr1)) hlog.le
  have hrz : (2:ℝ)^(-z) = r := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    have hh : Real.log 2 * (-z) = Real.log r := by
      dsimp [z]; field_simp [hlog.ne']
    rw [hh,Real.exp_log hr]
  let M := m+⌈z⌉₊
  have hM : m ≤ M := Nat.le_add_right _ _
  have hzM : z ≤ (M:ℝ) := by
    dsimp [M]; push_cast; linarith [Nat.le_ceil z,Nat.cast_nonneg (α:=ℝ) m]
  have hMz : (M:ℝ) ≤ (m:ℝ)+z+1 := by
    dsimp [M]; push_cast; linarith [Nat.ceil_lt_add_one hz]
  obtain ⟨N,hMN,hNA,hNK⟩ := hcover M hM
  have hMN' : (M:ℝ) ≤ N := by exact_mod_cast hMN
  have hNr : (2:ℝ)^(-(N:ℝ)) ≤ r := by
    rw [← hrz]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow : e*(N:ℝ) ≤ ε*((m:ℝ)+1)+ε*z := by
    calc
      _ ≤ e*(K*(M:ℝ)) := mul_le_mul_of_nonneg_left hNK he
      _ = (e*K)*(M:ℝ) := by ring
      _ ≤ ε*(M:ℝ) := mul_le_mul_of_nonneg_right hKe (Nat.cast_nonneg _)
      _ ≤ ε*((m:ℝ)+z+1) := mul_le_mul_of_nonneg_left hMz hε
      _ = _ := by ring
  refine ⟨N,hM.trans hMN,hNA,hNr,?_⟩
  have hre : (2:ℝ)^(ε*z) = r^(-ε) := by
    rw [← hrz,← Real.rpow_mul (by norm_num)]
    congr 1 <;> ring
  calc
    _ ≤ (2:ℝ)^(ε*((m:ℝ)+1)+ε*z)*r^τ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow) (by positivity)
    _ = (2:ℝ)^(ε*((m:ℝ)+1))*r^(τ-ε) := by
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2),hre,mul_assoc,← Real.rpow_add hr]
      congr 2 <;> ring

/-- Whole original pin-fibre cap bound for the positive surviving fixed
relation. No renormalization, and no need to choose pins measurably. -/
theorem radial_covered_fixed_relation {X Y W : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) (ν : Measure Y) (Γ : Set (X × Y))
    (D : ℕ → Set (X × Y)) (A : Set ℕ) (m₀ : ℕ)
    {C q : ℝ≥0∞} (hC : C ≠ ⊤) (hq : q < 1)
    {K e ε τ : ℝ} (he : 0 ≤ e) (hε : 0 ≤ ε) (hKe : e*K ≤ ε)
    (hcover : ∀ M ≥ m₀, ∃ N ≥ M, N ∈ A ∧ (N:ℝ) ≤ K*(M:ℝ))
    (hΓ : MeasurableSet Γ) (hΓmass : 0 < μ Γ)
    (hD : ∀ n, MeasurableSet (D n))
    (hDmass : ∀ n ∈ A, μ (D n) ≤ C*q^n)
    (cap : X → W → ℝ → Set Y)
    (hcap : ∀ N ∈ A, ∀ x w r, (2:ℝ)^(-(N:ℝ)) ≤ r → r ≤ 1 →
      ν ({y | (x,y) ∈ Γ \ D N} ∩ cap x w r) ≤
        ENNReal.ofReal ((2:ℝ)^(e*N)*r^τ)) :
    ∃ G : Set (X × Y), MeasurableSet G ∧ G ⊆ Γ ∧ 0 < μ G ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x w r, 0 < r → r ≤ 1 →
        ν ({y | (x,y) ∈ G} ∩ cap x w r) ≤ ENNReal.ofReal (B*r^(τ-ε)) := by
  obtain ⟨m,hm,hpos⟩ := radialDepthGood_positive μ Γ D A m₀ hC hq hΓmass hDmass
  refine ⟨radialDepthGood Γ D A m,radialDepthGood_measurable Γ D A m hΓ hD,
    radialDepthGood_subset Γ D A m,hpos,(2:ℝ)^(ε*((m:ℝ)+1)),by positivity,?_⟩
  intro x w r hr hr1
  obtain ⟨N,hN,hNA,hNr,hpow⟩ :=
    radial_covered_radius_slack A m he hε hKe (fun M hM => hcover M (hm.trans hM)) hr hr1
  have hs : {y | (x,y) ∈ radialDepthGood Γ D A m} ∩ cap x w r ⊆
      {y | (x,y) ∈ Γ \ D N} ∩ cap x w r :=
    fun y hy => ⟨radialDepthGood_avoids Γ D A hN hNA hy.1,hy.2⟩
  exact ((measure_mono hs).trans (hcap N hNA x w r hNr hr1)).trans (ENNReal.ofReal_le_ofReal hpow)

end
end Falconer
