import Falconer.RenScalarHomogeneousGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators Pointwise Topology
open Classical

/-- He's multiscale residual argument in one dimension. Each interval
comes from the very same finite-depth ring closure. Summing an actual
new approximant and the previous residual raises depth by at most one.
The final accuracy is the genuine base scale, not an assumed error
budget for a formal expression. -/
theorem renHe_interval_stitch (S : Set ℝ) (j n : ℕ) (R : ℕ→ℝ)
    (hcover : ∀ k,n≥k → ∀ x : ℝ, |x|≤R (k+1) →
      ∃ a∈renScalarGenerated S j, |x-a|≤R k) :
    ∀ x : ℝ, |x|≤R (n+1) →
      ∃ a∈renScalarGenerated S (j+n), |x-a|≤R 0 := by
  induction n with
  | zero =>
    simpa using hcover 0 le_rfl
  | succ n ih =>
    intro x hx
    obtain ⟨a,ha,he⟩ := hcover (n+1) le_rfl x hx
    obtain ⟨b,hb,hb'⟩ := ih (fun k hk=>hcover k (hk.trans (Nat.le_succ n))) (x-a) he
    have ha' := renScalarGenerated_mono_stage S (Nat.le_add_right j n) ha
    refine ⟨a+b,Or.inr ⟨a,ha',b,hb,Or.inl rfl⟩,?_⟩
    convert hb' using 1 <;> ring

/-- Exact geometric sequence of powers used by the multiscale small-ball
argument. The small-segment hypothesis is required only at finitely
many actual input scales, and not at any intermediate arithmetic
expression. -/
theorem renHe_interval_stitch_powers (S : Set ℝ) (j : ℕ)
    {α β δ θ : ℝ} (hα : 0<α) (hβ : 0<β) (hδ : 0<δ)
    (hδ1 : δ≤1) (hθ : 0<θ)
    (hsmall : ∀ k : ℕ, ∀ x : ℝ,
       |x|≤ (δ^((α/(α+β))^k/(α+β)))^α →
       ∃ a∈renScalarGenerated S j,
           |x-a|≤ (δ^((α/(α+β))^k/(α+β)))^(α+β)) :
    ∃ n : ℕ,∀ x : ℝ, |x|≤δ^θ →
       ∃ a∈renScalarGenerated S (j+n), |x-a|≤δ := by
  let q := α/(α+β)
  have hab : 0<α+β := by positivity
  have hq : 0<q := div_pos hα hab
  have hq1 : q<1 := (div_lt_one hab).mpr (by linarith)
  have H := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have Hev := H.eventually (Iio_mem_nhds hθ)
  obtain ⟨n,hn⟩ := eventually_atTop.mp Hev
  have hn' : q^(n+1) ≤ θ := (hn (n+1) (Nat.le_succ n)).le
  refine ⟨n,?_⟩
  let R (k : ℕ) : ℝ := δ^(q^k)
  have hR0 : R 0=δ := by simp [R]
  have hR (k : ℕ) : ∀ x : ℝ, |x|≤R (k+1) →
      ∃ a∈renScalarGenerated S j, |x-a|≤R k := by
    have hradius : (δ^(q^k/(α+β)))^α=R (k+1) := by
      rw [←Real.rpow_mul hδ.le]
      unfold R
      rw [pow_succ]
      congr 1
      unfold q
      ring
    have herror : (δ^(q^k/(α+β)))^(α+β)=R k := by
      rw [←Real.rpow_mul hδ.le]
      unfold R
      congr 1
      field_simp [hab.ne']
    simpa [q,hradius,herror] using hsmall k
  intro x hx
  have hradiusbig : δ^θ ≤ R (n+1) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hn'
  obtain ⟨a,ha,he⟩ := renHe_interval_stitch S j n R (fun k _=>hR k) x (hx.trans hradiusbig)
  exact ⟨a,ha,he.trans_eq hR0⟩

theorem renHe_interval_stitch_powers_uniform {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ) :
    ∃ n : ℕ, ∀ (S : Set ℝ) (j : ℕ) (δ : ℝ),0<δ → δ≤1 →
    (∀ k : ℕ,k≤n → ∀ x : ℝ,
       |x|≤ (δ^((α/(α+β))^k/(α+β)))^α →
       ∃ a∈renScalarGenerated S j,
           |x-a|≤ (δ^((α/(α+β))^k/(α+β)))^(α+β)) →
    ∀ x : ℝ, |x|≤δ^θ →
       ∃ a∈renScalarGenerated S (j+n), |x-a|≤δ := by
  let q := α/(α+β)
  have hab : 0<α+β := by positivity
  have hq : 0<q := div_pos hα hab
  have hq1 : q<1 := (div_lt_one hab).mpr (by linarith)
  have H := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have Hev := H.eventually (Iio_mem_nhds hθ)
  obtain ⟨n,hn⟩ := eventually_atTop.mp Hev
  have hn' : q^(n+1) ≤ θ := (hn (n+1) (Nat.le_succ n)).le
  refine ⟨n,?_⟩
  intro S j δ hδ hδ1 hsmall
  let R (k : ℕ) : ℝ := δ^(q^k)
  have hR0 : R 0=δ := by simp [R]
  have hR (k : ℕ) (hk : k≤n) : ∀ x : ℝ, |x|≤R (k+1) →
      ∃ a∈renScalarGenerated S j, |x-a|≤R k := by
    have hradius : (δ^(q^k/(α+β)))^α=R (k+1) := by
      rw [←Real.rpow_mul hδ.le]
      unfold R
      rw [pow_succ]
      congr 1
      unfold q
      ring
    have herror : (δ^(q^k/(α+β)))^(α+β)=R k := by
      rw [←Real.rpow_mul hδ.le]
      unfold R
      congr 1
      field_simp [hab.ne']
    simpa [q,hradius,herror] using hsmall k hk
  intro x hx
  have hradiusbig : δ^θ ≤ R (n+1) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hn'
  obtain ⟨a,ha,he⟩ := renHe_interval_stitch S j n R hR x (hx.trans hradiusbig)
  exact ⟨a,ha,he.trans_eq hR0⟩


end
end Falconer
