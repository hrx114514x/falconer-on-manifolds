import Falconer.RenBushTupleCount

/-! True directions of physical tube witnesses through a base center
and a selected tuple. Selecting the orientation does not require
a lower bound on the signed axis parameter. -/
open Set Submodule
open scoped InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- A vector d close to a scalar multiple of a unit axis is close,
after normalization, to one of the two orientations of that axis.
The bound uses only the length of d in the denominator. -/
theorem renUnit_axis_error (d u : E) (t e r : ℝ)
    (hu : ‖u‖ = 1) (hr : 0 < r) (hD : r ≤ ‖d‖)
    (he : 0 ≤ e) (herr : ‖d-t • u‖ ≤ e) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖renUnit d-s • u‖ ≤ 2*e/r := by
  let s : ℝ := if 0 ≤ t then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    dsimp [s]
    split <;> simp
  have hsabs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hsu : ‖s • u‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,hsabs,hu,one_mul]
  have ht : t • u = |t| • (s • u) := by
    rw [smul_smul]
    congr 1
    dsimp [s]
    split
    · rw [abs_of_nonneg (by assumption),mul_one]
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]
      ring
  have hdiff : abs (‖d‖ - |t|) ≤ e := by
    have h := abs_norm_sub_norm_le d (t • u)
    rw [norm_smul,Real.norm_eq_abs,hu,mul_one] at h
    exact h.trans herr
  have hvector : ‖d-‖d‖ • (s • u)‖ ≤ 2*e := by
    rw [show d-‖d‖ • (s • u) =
      (d-t • u)+(|t| - ‖d‖) • (s • u) by rw [ht,sub_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,hsu,mul_one,abs_sub_comm |t| ‖d‖]
    linarith
  refine ⟨s,hs,?_⟩
  have hd : 0 < ‖d‖ := hr.trans_le hD
  rw [show renUnit d-s • u = ‖d‖⁻¹ • (d-‖d‖ • (s • u)) by
    rw [renUnit,smul_sub,smul_smul,inv_mul_cancel₀ hd.ne',one_smul],norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd),inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hvector hd.le).trans
    (div_le_div_of_nonneg_left (by positivity) hr hD)

/-- A true tube line has two near-axis points witnessing each center.
Subtracting these original witnesses gives the normalized signed axis
error 4δ/r, without rounding the directions a second time. -/
theorem renTube_unit_axis_witness (p₀ p a u : E) (t₀ t₁ δ r : ℝ)
    (hu : ‖u‖ = 1) (hδ : 0 ≤ δ) (hr : 0 < r) (hsep : r ≤ ‖p-p₀‖)
    (h₀ : ‖p₀-(a+t₀ • u)‖ ≤ δ) (h₁ : ‖p-(a+t₁ • u)‖ ≤ δ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖renUnit (p-p₀)-s • u‖ ≤ 4*δ/r := by
  have he : ‖(p-p₀)-(t₁-t₀) • u‖ ≤ 2*δ := by
    rw [show (p-p₀)-(t₁-t₀) • u = (p-(a+t₁ • u))-(p₀-(a+t₀ • u)) by
      rw [sub_smul]; abel]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨s,hs,herr⟩ := renUnit_axis_error (p-p₀) u (t₁-t₀) (2*δ) r hu hr hsep (by positivity) he
  exact ⟨s,hs,by convert herr using 1 <;> ring⟩

/-- All tuples surviving the exact finite count have actual tube-axis
Gram volume bounded below. The geometric axis directions can be taken
with their original arbitrary signs. -/
theorem renBushTuple_actual_axes [FiniteDimensional ℝ E]
    {S : Finset E} {p₀ : E} {r B δ : ℝ}
    (p : Fin n → E) (hp : p ∈ renBushTuples S p₀ r n)
    (hr : 0 < r) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hsize : ∀ p ∈ S, ‖p-p₀‖ ≤ B)
    (axis origin : Fin n → E) (t₀ t₁ : Fin n → ℝ)
    (hunit : ∀ i, ‖axis i‖ = 1)
    (h₀ : ∀ i, ‖p₀-(origin i+t₀ i • axis i)‖ ≤ δ)
    (h₁ : ∀ i, ‖p i-(origin i+t₁ i • axis i)‖ ≤ δ)
    (hsmall : (n.factorial:ℝ)*(n:ℝ)*(2*(4*δ/r)) ≤ (r/B)^(2*n)/2) :
    (r/B)^(2*n)/2 ≤ (renGram axis).det := by
  have hav := (renBushTuples_mem p).mp hp
  have hsep (i : Fin n) : r ≤ ‖p i-p₀‖ := by
    simpa using hav.2 i 0 (Submodule.zero_mem _)
  choose s hs herr using (fun i => renTube_unit_axis_witness p₀ (p i) (origin i) (axis i)
    (t₀ i) (t₁ i) δ r (hunit i) hδ hr (hsep i) (h₀ i) (h₁ i))
  have hw (i : Fin n) : ‖s i • axis i‖ ≤ 1 := by
    rcases hs i with he | he <;> simp [he,hunit i]
  have H := (renBushTuple_gram_lower p hp hr hB hsize).2.2.2
    (fun i => s i • axis i) (4*δ/r) (by positivity) hw herr hsmall
  rw [renGram_det_signed axis s hs] at H
  exact H

end
end Falconer
