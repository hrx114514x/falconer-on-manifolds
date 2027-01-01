import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GeomSum
import Falconer.RenScalarHomogeneousGrowth

namespace Falconer
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
set_option maxHeartbeats 2000000

def renRealPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)

theorem renRealPhase_add (x y : ℝ) :
    renRealPhase (x+y)=renRealPhase x*renRealPhase y := by
  unfold renRealPhase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

theorem renRealPhase_conj (x : ℝ) :
    (starRingEnd ℂ) (renRealPhase x)=renRealPhase (-x) := by
  unfold renRealPhase
  rw [← Complex.exp_conj]
  simp

theorem renRealPhase_norm (x : ℝ) : ‖renRealPhase x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem renRealPhase_re (x : ℝ) : (renRealPhase x).re=Real.cos x := by
  unfold renRealPhase
  rw [Complex.exp_re]
  simp

theorem renRealPhase_pow (x : ℝ) (n : ℕ) :
    renRealPhase x ^ n = renRealPhase ((n:ℝ)*x) := by
  unfold renRealPhase
  rw [←Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

/-- Chord estimate in the no-wrap range. -/
theorem renRealPhase_chord_sq (t : ℝ) (ht : |t| ≤ Real.pi) :
    4/Real.pi^2*t^2  ≤  ‖renRealPhase t-1‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one]
  have H : Complex.normSq (renRealPhase t)=1 := by
    rw [Complex.normSq_eq_norm_sq,renRealPhase_norm]
    norm_num
  rw [H]
  simp only [map_one,mul_one,renRealPhase_re]
  calc
    _ = 2*(2/Real.pi^2*t^2) := by ring
    _ ≤ 2*(1-Real.cos t) := by linarith [Real.cos_le_one_sub_mul_cos_sq ht]
    _ = _ := by ring

/-- Ordinary finite Fejér kernel, no limiting Fourier theorem. -/
def renFiniteFejer (N : ℕ) (t : ℝ) : ℝ :=
  ‖∑ j∈Finset.range N, renRealPhase t ^ j‖^2/(N:ℝ)

theorem renFiniteFejer_nonneg (N : ℕ) (t : ℝ) : 0 ≤ renFiniteFejer N t := by
  unfold renFiniteFejer
  positivity

/-- Exact cosine double-sum form, with positive diagonal and
difference-frequency coefficients. -/
theorem renFiniteFejer_expand (N : ℕ) (t : ℝ) :
    renFiniteFejer N t =
      (∑ j∈Finset.range N, ∑ l∈Finset.range N,
        Real.cos (((j:ℝ)-(l:ℝ))*t))/(N:ℝ) := by
  let S := ∑ j∈Finset.range N, renRealPhase t ^ j
  have H : ((‖S‖^2:ℝ):ℂ) = S*(starRingEnd ℂ) S := by
    rw [Complex.sq_norm,Complex.mul_conj]
  have H' := congrArg Complex.re H
  change ‖S‖^2 = (S*(starRingEnd ℂ) S).re at H'
  unfold renFiniteFejer
  change ‖S‖^2/(N:ℝ) = _
  rw [H']
  rw [show S=∑ j∈Finset.range N, renRealPhase t ^ j by rfl,map_sum,Finset.sum_mul_sum]
  change (Complex.reCLM (∑ j∈Finset.range N,∑ l∈Finset.range N,
    renRealPhase t ^ j * (starRingEnd ℂ) (renRealPhase t ^ l)))/(N:ℝ) = _
  simp only [map_sum,Complex.reCLM_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l hl
  rw [renRealPhase_pow,renRealPhase_pow,renRealPhase_conj,←renRealPhase_add,renRealPhase_re]
  congr 1
  ring

/-- Away from zero in a no-wrap interval, the kernel is O(1/(Nt²)).
This follows directly from the geometric sum and the actual chord
lower bound, not a spectral theorem. -/
theorem renFiniteFejer_far (N : ℕ) (hN : 0 < N) {ρ t : ℝ}
    (hρ : 0 < ρ) (hnear : ρ ≤ |t|) (hwrap : |t| ≤ Real.pi) :
    renFiniteFejer N t  ≤  Real.pi^2/((N:ℝ)*ρ^2) := by
  let z := renRealPhase t
  let S := ∑ j∈Finset.range N, z^j
  have hz : ‖z‖=1 := renRealPhase_norm t
  have hmul : S*(z-1)=z^N-1 := geom_sum_mul z N
  have hbound : ‖S‖*‖z-1‖ ≤ 2 := by
    rw [←norm_mul,hmul]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_pow,hz,one_pow,norm_one]; norm_num)
  have hchord : 4/Real.pi^2*ρ^2 ≤ ‖z-1‖^2 := by
    have H := pow_le_pow_left₀ hρ.le hnear 2
    rw [sq_abs] at H
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans (renRealPhase_chord_sq t hwrap)
  have hS : ‖S‖^2*(4/Real.pi^2*ρ^2) ≤ 4 := by
    calc
      _  ≤  ‖S‖^2*‖z-1‖^2 := mul_le_mul_of_nonneg_left hchord (by positivity)
      _ = (‖S‖*‖z-1‖)^2 := by ring
      _  ≤  _ := by
        have H := pow_le_pow_left₀ (by positivity : 0≤‖S‖*‖z-1‖) hbound 2
        norm_num at H
        exact H
  have hS' : ‖S‖^2 ≤ Real.pi^2/ρ^2 := by
    apply (le_div_iff₀ (by positivity : 0 < ρ^2)).mpr
    have H := mul_le_mul_of_nonneg_right hS (sq_nonneg Real.pi)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi] at H
    nlinarith
  change ‖S‖^2/(N:ℝ) ≤ _
  exact (div_le_div_of_nonneg_right hS' (by positivity)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

/-- A finite weighted characteristic function evaluated in angular
frequency units. -/
def renFiniteChar (w x : ι→ℝ) (ξ : ℝ) : ℂ :=
  ∑ i, (w i:ℂ)*renRealPhase (ξ*x i)

theorem renFiniteChar_zero (w x : ι→ℝ) (hw : ∑ i,w i=1) :
    renFiniteChar w x 0=1 := by
  unfold renFiniteChar renRealPhase
  simp
  exact_mod_cast hw

theorem renFiniteChar_norm_le (w x : ι→ℝ)
    (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1) (ξ : ℝ) :
    ‖renFiniteChar w x ξ‖ ≤ 1 := by
  unfold renFiniteChar
  calc
    _  ≤  ∑ i, ‖(w i:ℂ)*renRealPhase (ξ*x i)‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul,renRealPhase_norm,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (hw _)]; exact hs

/-- Real finite Fourier identity for a weighted pair-difference law. -/
theorem renFiniteChar_pair_cosine (w x : ι→ℝ) (ξ t : ℝ) :
    (∑ i,∑ j,w i*w j*Real.cos (ξ*(t-(x i-x j)))) =
      Real.cos (ξ*t)*‖renFiniteChar w x ξ‖^2 := by
  let C := renFiniteChar w x ξ
  have H : ((‖C‖^2:ℝ):ℂ)=(starRingEnd ℂ) C*C := by rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  have He : renRealPhase (ξ*t)*(starRingEnd ℂ) C*C =
      ∑ i,∑ j,(w i:ℂ)*(w j:ℂ)*renRealPhase (ξ*(t-(x i-x j))) := by
    calc
      _ = renRealPhase (ξ*t)*((starRingEnd ℂ) C*C) := by ring
      _ = _ := by
        dsimp [C,renFiniteChar]
        rw [map_sum,Finset.sum_mul_sum,Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_mul,Complex.conj_ofReal,renRealPhase_conj]
        rw [show ξ*(t-(x i-x j))=ξ*t+(- (ξ*x i))+ξ*x j by ring,
          renRealPhase_add,renRealPhase_add]
        ring
  have hRe := congrArg Complex.re He
  have hCRe : (renRealPhase (ξ*t)*(starRingEnd ℂ) C*C).re =
      Real.cos (ξ*t)*‖C‖^2 := by
    rw [mul_assoc,←H,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,renRealPhase_re]
    ring
  rw [hCRe] at hRe
  change _ = Real.cos (ξ*t)*‖C‖^2
  rw [hRe]
  change _ = Complex.reCLM (∑ i,∑ j,(w i:ℂ)*(w j:ℂ)*renRealPhase (ξ*(t-(x i-x j))))
  simp only [map_sum,Complex.reCLM_apply,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,renRealPhase_re,mul_zero,zero_mul,sub_zero,add_zero]

end
end Falconer
