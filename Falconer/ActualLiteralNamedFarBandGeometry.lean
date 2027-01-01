import Falconer.ActualNamedFarBands
import Falconer.ActualSuffixParentData

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- Choose a genuine increasing far D depth even at the outermost
internal band j=a. Its coarse scale changes by at most a factor two. -/
def actualFarBandChildDepth (a j : ℕ) : ℕ := max (a+1) j

theorem actualFarBandChildDepth_bounds {a b v j : ℕ} (hab : a<b) (hbv : b<v)
    (hj : j∈Finset.Icc a b) :
    a<actualFarBandChildDepth a j ∧ actualFarBandChildDepth a j<v ∧
      j≤actualFarBandChildDepth a j ∧ actualFarBandChildDepth a j≤j+1 := by
  have h := Finset.mem_Icc.mp hj
  unfold actualFarBandChildDepth
  omega

theorem actualFarDyadic_succ (j : ℕ) : (2:ℝ)^(-(j:ℝ))=2*(2:ℝ)^(-((j+1:ℕ):ℝ)) := by
  calc
    _ = (2:ℝ)^(-((j+1:ℕ):ℝ)+1) := by congr 1; push_cast; ring
    _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_comm]

theorem actualFarBandChildDepth_close (a j : ℕ) (haj : a≤j) :
    actualFarDyadicBand (E:=E) j ⊆ actualFarCoarseClose 2 ((2:ℝ)^(-(actualFarBandChildDepth a j:ℝ))) := by
  intro z hz
  have hh : actualFarBandChildDepth a j≤j+1 := by unfold actualFarBandChildDepth; omega
  have hpow : (2:ℝ)^(-(j:ℝ))≤2*(2:ℝ)^(-(actualFarBandChildDepth a j:ℝ)) := by
    calc
      _ = 2*(2:ℝ)^(-((j+1:ℕ):ℝ)) := actualFarDyadic_succ j
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg (by exact_mod_cast hh))) (by norm_num)
  exact ⟨(le_max_left _ _).trans (hz.2.trans hpow),(le_max_right _ _).trans (hz.2.trans hpow)⟩

def actualFarComparable (D : E×E→ℝ) : Set ((E×E)×(E×E)) :=
  {z | D z.1≤2*D z.2 ∧ D z.2≤2*D z.1}

theorem actualFarComparable_measurable (D : E×E→ℝ) (hD : Measurable D) :
    MeasurableSet (actualFarComparable D) :=
  (measurableSet_le (hD.comp measurable_fst) (measurable_const.mul (hD.comp measurable_snd))).inter
    (measurableSet_le (hD.comp measurable_snd) (measurable_const.mul (hD.comp measurable_fst)))

/-- Comparable band gives the actual stationary distance lower
bounds required by both angular expansions. The noncomparable
complement has the explicit factor-two unbalanced gap. -/
theorem actualFarComparable_child_lower (D : E×E→ℝ) {c : ℝ} (hc : 0<c)
    (a j : ℕ) (haj : a≤j) (z : (E×E)×(E×E)) (hz : z∈actualFarDyadicBand j)
    (hcmp : z∈actualFarComparable D)
    (hD₁ : c*dist z.1.1 z.1.2≤D z.1) (hD₂ : c*dist z.2.1 z.2.2≤D z.2) :
    c/4/(2:ℝ)^(actualFarBandChildDepth a j)≤D z.1 ∧
      c/4/(2:ℝ)^(actualFarBandChildDepth a j)≤D z.2 := by
  have hpow : (2:ℝ)^(-(actualFarBandChildDepth a j:ℝ))≤(2:ℝ)^(-(j:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast
      (show j≤actualFarBandChildDepth a j by exact le_max_right _ _)))
  have hscale : c/4/(2:ℝ)^(actualFarBandChildDepth a j) ≤ c/2*(2:ℝ)^(-((j+1:ℕ):ℝ)) := by
    calc
      _ = c/4*(2:ℝ)^(-(actualFarBandChildDepth a j:ℝ)) := by
        rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,div_eq_mul_inv]
      _ ≤ c/4*(2:ℝ)^(-(j:ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [actualFarDyadic_succ j]; ring
  have hbig : (2:ℝ)^(-((j+1:ℕ):ℝ)) < max (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) := hz.1
  have hcmp' : D z.1≤2*D z.2 ∧ D z.2≤2*D z.1 := hcmp
  rcases le_total (dist z.1.1 z.1.2) (dist z.2.1 z.2.2) with h|h
  · rw [max_eq_right h] at hbig
    have H := mul_lt_mul_of_pos_left hbig hc
    constructor <;> nlinarith [hscale]
  · rw [max_eq_left h] at hbig
    have H := mul_lt_mul_of_pos_left hbig hc
    constructor <;> nlinarith [hscale]

theorem actualFarComparable_compl_gap (D : E×E→ℝ) (z : (E×E)×(E×E))
    (hz : z∉actualFarComparable D) :
    2*D z.1<D z.2 ∨ 2*D z.2<D z.1 := by
  change ¬(D z.1≤2*D z.2 ∧ D z.2≤2*D z.1) at hz
  rcases not_and_or.mp hz with h|h
  · exact Or.inr (lt_of_not_ge h)
  · exact Or.inl (lt_of_not_ge h)

/-- Finite true far-band range from actual half-open physical root
diameter and actual floor cell spacing. The fixed degree only needs
to dominate the root cube side once, independent of descent depth. -/
theorem actualFar_original_band_range
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (a b : ℕ) (hP : P.length=a) (hQ : Q.length=a)
    (hdiam : Real.sqrt d*C.side≤1)
    (o₁ o₂ : E) (k : ℕ) (hk : 1≤((k:ℝ)-2*d)*C.side)
    (s₁ s₂ : Finset (Fin d→ℤ)) :
    let h := C.side/(2:ℝ)^b
    (2:ℝ)^(-((b+1:ℕ):ℝ))≤((k:ℝ)-2*d)*h ∧
    ∀ z∈actualNamedFarFineUnion basis o₁ o₂ h k
        (SuffixParent basis o C P) (SuffixParent basis o C Q) s₁ s₂,
      actualFarInternalMax z≤(2:ℝ)^(-(a:ℝ)) := by
  dsimp only
  constructor
  · rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,pow_succ]
    have hp : 0<(2:ℝ)^b := by positivity
    have H := (div_le_div_of_nonneg_right hk hp.le)
    have H' : ((2:ℝ)^b*2)⁻¹≤1/(2:ℝ)^b := by
      rw [one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith)
    exact H'.trans (by simpa [mul_div_assoc] using H)
  · intro z hz
    obtain ⟨q,hq,hz⟩ := mem_iUnion₂.mp hz
    have h₁ := suffixPhysicalCube_diam basis o (C.descend P) hz.1.1.1 hz.1.2.1
    have h₂ := suffixPhysicalCube_diam basis o (C.descend Q) hz.2.1.1 hz.2.2.1
    have hPside : (C.descend P).side=C.side/(2:ℝ)^a := by rw [C.descend_side,hP]
    have hQside : (C.descend Q).side=C.side/(2:ℝ)^a := by rw [C.descend_side,hQ]
    rw [hPside,←mul_div_assoc] at h₁
    rw [hQside,←mul_div_assoc] at h₂
    have H := div_le_div_of_nonneg_right hdiam (show 0≤(2:ℝ)^a by positivity)
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,←one_div]
    exact max_le (h₁.trans H) (h₂.trans H)

end
end Falconer
