import Falconer.ParallelDirectionMean
import Falconer.RegularActualCells

/-! Genuine half-open cells on the translated physical lattice used
by the retained graph. Coarse occupancy bounds are obtained by paying
the original normalized cell masses, not by postulating ball counts. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {d : ℕ}

/-- Half-open physical cell whose named lattice point is its lower
corner. The same formula works for negative integer grid positions. -/
def retainedPhysicalCell (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (h : ℝ) (z : Fin d → ℤ) : Set E :=
  {x | ∀ i, h*(z i:ℝ) ≤ b.repr (x-o) i ∧ b.repr (x-o) i < h*((z i:ℝ)+1)}

theorem retainedPhysicalCell_measurable [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (h : ℝ) (z : Fin d → ℤ) : MeasurableSet (retainedPhysicalCell b o h z) := by
  have hc (i : Fin d) : Continuous (fun x : E => b.repr (x-o) i) := by
    have hc' : Continuous (fun x : E => ⟪b i, x-o⟫_ℝ) := continuous_const.inner (continuous_id.sub continuous_const)
    simpa only [b.repr_apply_apply] using hc'
  have he : retainedPhysicalCell b o h z =
      ⋂ i : Fin d, {x | h*(z i:ℝ) ≤ b.repr (x-o) i} ∩
        {x | b.repr (x-o) i < h*((z i:ℝ)+1)} := by ext x; simp [retainedPhysicalCell]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (isClosed_le continuous_const (hc i)).measurableSet.inter
      (isOpen_lt (hc i) continuous_const).measurableSet

theorem retainedPhysicalCell_disjoint
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    {z w : Fin d → ℤ} (hne : z ≠ w) :
    Disjoint (retainedPhysicalCell b o h z) (retainedPhysicalCell b o h w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply hne
  funext i
  have hx' := hx i
  have hy' := hy i
  have h1 : (z i : ℝ) < (w i : ℝ)+1 := (lt_of_mul_lt_mul_left
    (hx'.1.trans_lt hy'.2) hh.le)
  have h2 : (w i : ℝ) < (z i : ℝ)+1 := (lt_of_mul_lt_mul_left
    (hy'.1.trans_lt hx'.2) hh.le)
  have h1' : z i < w i + 1 := by exact_mod_cast h1
  have h2' : w i < z i + 1 := by exact_mod_cast h2
  omega

def retainedPhysicalParent (l : ℕ) (z : Fin d → ℤ) : Fin d → ℤ :=
  fun i => z i / (2:ℤ)^l

/-- The actual finer cube is contained in its integer-divided parent. -/
theorem retainedPhysicalCell_parent_subset
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (l : ℕ) (z : Fin d → ℤ) :
    retainedPhysicalCell b o h z ⊆
      retainedPhysicalCell b o (h*(2:ℝ)^l) (retainedPhysicalParent l z) := by
  intro x hx i
  let n := (2:ℤ)^l
  have hn : 0 < n := by dsimp [n]; positivity
  have hz := Int.emod_add_ediv (z i) n
  have hz0 := Int.emod_nonneg (z i) hn.ne'
  have hz1 := Int.emod_lt_of_pos (z i) hn
  have hzlo : n*(z i/n) ≤ z i := by omega
  have hzhi : z i+1 ≤ n*(z i/n+1) := by
    rw [mul_add,mul_one]
    omega
  have hcast : (n:ℝ) = (2:ℝ)^l := by simp [n]
  have hlow : (n:ℝ)*((z i/n:ℤ):ℝ) ≤ (z i:ℝ) := by exact_mod_cast hzlo
  have hhigh : (z i:ℝ)+1 ≤ (n:ℝ)*(((z i/n:ℤ):ℝ)+1) := by exact_mod_cast hzhi
  have hxi := hx i
  change h*(2:ℝ)^l*((z i/n:ℤ):ℝ) ≤ b.repr (x-o) i ∧
    b.repr (x-o) i < h*(2:ℝ)^l*(((z i/n:ℤ):ℝ)+1)
  rw [← hcast, mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hlow hh.le).trans hxi.1,
    hxi.2.trans_le (mul_le_mul_of_nonneg_left hhigh hh.le)⟩

/-- Number of distinct coarse parent indices among centers in a ball of
radius R coarse side lengths. Uses actual Euclidean physical lattice
coordinate estimate and integer division, with no geometric cover input. -/
theorem retainedPhysicalParent_ball_card
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (l : ℕ) (s : Finset (Fin d → ℤ)) (a : Fin d → ℤ) (R : ℝ) (hR : 0 ≤ R) :
    (((s.filter fun z => dist (retainedGridCenter b o h z) (retainedGridCenter b o h a)
      ≤ R*(h*(2:ℝ)^l)).image (retainedPhysicalParent l)).card : ℝ) ≤
      (2*(R+2)+1)^d := by
  classical
  let n := (2:ℤ)^l
  have hn : 0 < n := by dsimp [n]; positivity
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hcast : (n:ℝ) = (2:ℝ)^l := by simp [n]
  let T := (s.filter fun z => dist (retainedGridCenter b o h z) (retainedGridCenter b o h a)
    ≤ R*(h*(2:ℝ)^l)).image (retainedPhysicalParent l)
  let k := ⌈R+1⌉₊
  have hcoord (w : Fin d → ℤ) (hw : w ∈ T) (i : Fin d) :
      |w i - retainedPhysicalParent l a i| ≤ (k:ℤ) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    have hzball := (Finset.mem_filter.mp hz).2
    have h1 := (retainedGridCenter_coordinate_le b o hh z a i).trans
      (mul_le_mul_of_nonneg_left hzball (inv_nonneg.mpr hh.le))
    have h1' : ((|z i-a i|:ℤ):ℝ) ≤ R*(n:ℝ) := by
      rw [hcast]
      have he : h⁻¹ * (R*(h*(2:ℝ)^l)) = R*(2:ℝ)^l := by
        field_simp [hh.ne']; ring
      rwa [he] at h1
    have h1'' : |(z i:ℝ)-(a i:ℝ)| ≤ R*(n:ℝ) := by exact_mod_cast h1'
    have hz' := Int.emod_add_ediv (z i) n
    have ha' := Int.emod_add_ediv (a i) n
    have hz0 := Int.emod_nonneg (z i) hn.ne'
    have hzN := Int.emod_lt_of_pos (z i) hn
    have ha0 := Int.emod_nonneg (a i) hn.ne'
    have haN := Int.emod_lt_of_pos (a i) hn
    have hzR : (↑(z i % n):ℝ) + (n:ℝ)*(↑(z i/n):ℝ) = (z i:ℝ) := by exact_mod_cast hz'
    have haR : (↑(a i % n):ℝ) + (n:ℝ)*(↑(a i/n):ℝ) = (a i:ℝ) := by exact_mod_cast ha'
    have hr0 : (0:ℝ) ≤ (z i % n:ℤ) := by exact_mod_cast hz0
    have hrN : ((z i % n:ℤ):ℝ) < n := by exact_mod_cast hzN
    have hs0 : (0:ℝ) ≤ (a i % n:ℤ) := by exact_mod_cast ha0
    have hsN : ((a i % n:ℤ):ℝ) < n := by exact_mod_cast haN
    have hdiff : |((z i/n:ℤ):ℝ)-((a i/n:ℤ):ℝ)| ≤ R+1 := by
      rw [abs_le]
      obtain ⟨hl,hu⟩ := abs_le.mp h1''
      constructor
      · by_contra hh'
        have H := mul_lt_mul_of_pos_left (lt_of_not_ge hh') hnr
        nlinarith
      · by_contra hh'
        have H := mul_lt_mul_of_pos_left (lt_of_not_ge hh') hnr
        nlinarith
    have hK := Nat.le_ceil (R+1)
    have H : |((z i/n:ℤ):ℝ)-((a i/n:ℤ):ℝ)| ≤ (k:ℝ) := hdiff.trans hK
    exact_mod_cast H
  have hcard : T.card ≤ (2*k+1)^d := by
    apply card_grid_box_le T (fun i => retainedPhysicalParent l a i - (k:ℤ))
    intro w hw i
    have hh' := abs_le.mp (hcoord w hw i)
    push_cast
    omega
  have hk : (k:ℝ) < R+2 := by
    have hh' := Nat.ceil_lt_add_one (show 0 ≤ R+1 by linarith)
    linarith
  have hc : (T.card:ℝ) ≤ (2*(k:ℝ)+1)^d := by exact_mod_cast hcard
  exact hc.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- True fine occupancy bound by the ratio of original cell masses
in a physical ball, with a fixed dimensional number of coarse cells. -/
theorem retainedPhysicalCell_ball_count [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (b : OrthonormalBasis (Fin d) ℝ E) (o : E)
    {h : ℝ} (hh : 0 < h) (l : ℕ) (s : Finset (Fin d → ℤ))
    (a : Fin d → ℤ) (R : ℝ) (hR : 0 ≤ R)
    {L U : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (hfine : ∀ z ∈ s, ENNReal.ofReal L ≤ μ (retainedPhysicalCell b o h z))
    (hcoarse : ∀ z ∈ s, μ (retainedPhysicalCell b o (h*(2:ℝ)^l)
        (retainedPhysicalParent l z)) ≤ ENNReal.ofReal U) :
    (((s.filter fun z => dist (retainedGridCenter b o h z) (retainedGridCenter b o h a)
      ≤ R*(h*(2:ℝ)^l)).card : ℝ)) ≤ (2*(R+2)+1)^d * U / L := by
  classical
  let F := s.filter (fun z => dist (retainedGridCenter b o h z) (retainedGridCenter b o h a)
      ≤ R*(h*(2:ℝ)^l))
  let P := F.image (retainedPhysicalParent l)
  let V := ⋃ p ∈ P, retainedPhysicalCell b o (h*(2:ℝ)^l) p
  have hmass : (F.card:ℝ≥0∞) * ENNReal.ofReal L ≤ μ V :=
    occupied_count_mul_mass F (retainedPhysicalCell b o h) V μ (ENNReal.ofReal L)
      (fun z _ => retainedPhysicalCell_measurable b o h z)
      (fun z _ w _ hne => retainedPhysicalCell_disjoint b o hh hne)
      (fun z hz => hfine z (Finset.mem_filter.mp hz).1) (fun z hz => by
        intro x hx
        exact mem_iUnion₂.mpr ⟨retainedPhysicalParent l z,Finset.mem_image_of_mem _ hz,
          retainedPhysicalCell_parent_subset b o hh l z hx⟩)
  have hUP : μ V ≤ (P.card:ℝ≥0∞)*ENNReal.ofReal U := by
    calc
      _ ≤ ∑ p ∈ P, μ (retainedPhysicalCell b o (h*(2:ℝ)^l) p) := measure_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ P, ENNReal.ofReal U := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
        exact hcoarse z (Finset.mem_filter.mp hz).1
      _ = _ := by simp [nsmul_eq_mul]
  have h := hmass.trans hUP
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (P.card:ℝ)*U)).mp h
  have hc := retainedPhysicalParent_ball_card b o hh l s a R hR
  apply (le_div_iff₀ hL).mpr
  exact hreal.trans (mul_le_mul_of_nonneg_right hc hU)

end
end Falconer
