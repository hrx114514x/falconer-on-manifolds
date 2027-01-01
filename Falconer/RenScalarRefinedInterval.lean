import Falconer.RenScalarHomogeneousGrowth

namespace Falconer
noncomputable section
open Set
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

theorem renScalarGenerated_power_stage (S : Set ℝ) {x : ℝ} (j n : ℕ)
    (hx : x∈renScalarGenerated S j) :
    x^(n+1)∈renScalarGenerated S (j+n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ]
    exact Or.inr ⟨x^(n+1),ih,x,renScalarGenerated_mono_stage S (Nat.le_add_right j n) hx,
      Or.inr (Or.inr rfl)⟩

/-- Elementary repeated residual refinement of an actual bounded ring
cover. The single new small multiplier is selected from the same
initial cover. Divisions are only of target values, never generators.
The interval shrinks by a power, and the relative approximation error
improves to a matching power. -/
theorem renScalarGenerated_refine_interval (S : Set ℝ) (j : ℕ)
    {L σ : ℝ} (hL : 0<L) (hσ : 0<σ) (hσsmall : σ≤1/4)
    (hLgen : L∈renScalarGenerated S j)
    (hbase : ∀ x : ℝ, |x|≤L → ∃ a∈renScalarGenerated S j, |x-a|≤L*σ) :
    ∀ n : ℕ, ∀ x : ℝ, |x|≤L^(n+1) →
      ∃ a∈renScalarGenerated S (j+2*n), |x-a|≤L^(n+1)*(5*σ)^(n+1) := by
  obtain ⟨c,hc,hcerr⟩ := hbase (4*L*σ) (by rw [abs_of_nonneg (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hσsmall hL.le])
  have hc₁ : 3*L*σ≤c := by have H := (abs_le.mp hcerr).2; linarith
  have hc₂ : c≤5*L*σ := by have H := (abs_le.mp hcerr).1; linarith
  have hc0 : 0<c := (by positivity : 0<3*L*σ).trans_le hc₁
  have hcL : L*σ≤c := by nlinarith [mul_pos hL hσ]
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.zero_add,pow_one,mul_zero,add_zero] at hx ⊢
    obtain ⟨a,ha,herr⟩ := hbase x hx
    refine ⟨a,ha,herr.trans ?_⟩
    nlinarith [mul_pos hL hσ]
  | succ n ih =>
    intro x hx
    let P := L^(n+1)
    have hP : 0<P := by dsimp [P]; positivity
    have hPgen : P∈renScalarGenerated S (j+2*n) :=
      renScalarGenerated_mono_stage S (by omega) (renScalarGenerated_power_stage S j n hLgen)
    have hx' : |x/P|≤L := by
      rw [abs_div,abs_of_pos hP,div_le_iff₀ hP]
      convert hx using 1
      dsimp [P]
      rw [pow_succ]
      ring
    obtain ⟨a₀,ha₀,he₀⟩ := hbase (x/P) hx'
    have ha₀' : a₀∈renScalarGenerated S (j+2*n) :=
      renScalarGenerated_mono_stage S (Nat.le_add_right _ _) ha₀
    have hcoarse : P*a₀∈renScalarGenerated S (j+2*n+1) :=
      Or.inr ⟨P,hPgen,a₀,ha₀',Or.inr (Or.inr rfl)⟩
    let r := x-P*a₀
    have hr : |r|≤P*(L*σ) := by
      have he : r=P*(x/P-a₀) := by dsimp [r]; field_simp [hP.ne'] <;> ring
      rw [he,abs_mul,abs_of_pos hP]
      exact mul_le_mul_of_nonneg_left he₀ hP.le
    have htarget : |r/c|≤P := by
      rw [abs_div,abs_of_pos hc0,div_le_iff₀ hc0]
      exact hr.trans (mul_le_mul_of_nonneg_left hcL hP.le)
    obtain ⟨a,ha,herr⟩ := ih (r/c) htarget
    have hc' : c∈renScalarGenerated S (j+2*n) :=
      renScalarGenerated_mono_stage S (Nat.le_add_right _ _) hc
    have hfine : c*a∈renScalarGenerated S (j+2*n+1) :=
      Or.inr ⟨c,hc',a,ha,Or.inr (Or.inr rfl)⟩
    have hsum : P*a₀+c*a∈renScalarGenerated S (j+2*n+2) :=
      Or.inr ⟨P*a₀,hcoarse,c*a,hfine,Or.inl rfl⟩
    refine ⟨P*a₀+c*a,by convert hsum using 1 <;> omega,?_⟩
    have he : x-(P*a₀+c*a)=c*(r/c-a) := by dsimp [r]; field_simp [hc0.ne'] <;> ring
    rw [he,abs_mul,abs_of_pos hc0]
    calc
      _ ≤ c*(P*(5*σ)^(n+1)) := mul_le_mul_of_nonneg_left herr hc0.le
      _ ≤ 5*L*σ*(P*(5*σ)^(n+1)) :=
        mul_le_mul_of_nonneg_right hc₂ (by positivity)
      _ = _ := by dsimp [P]; rw [pow_succ (5*σ),pow_succ L]; ring

end
end Falconer
