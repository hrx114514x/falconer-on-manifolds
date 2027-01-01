import Falconer.ActualLiteralNamedPolyAbsorb
import Falconer.ActualNamedDescentExponent
namespace Falconer
noncomputable section

/-- Real parameter choices for the actual integer depths q,s, reserving
the true rounded σ=s/N in all analytic tests. Fixed geometric constants
are absorbed by one large-N threshold. The total paid energy loss is
strictly below the outer profile gain. -/
theorem actualLiteral_rounded_numeric (d:ℕ) {β B:ℝ} (hβ:0<β) (hB:0≤B) :
    ∃ κ:ℝ,0<κ∧∃ σ₀:ℝ,0<σ₀∧∃ η:ℝ,0<η∧∃ common:ℝ,0<common∧
    σ₀≤κ/10 ∧ κ≤1/1000 ∧
    ∃ N₀:ℕ,∀ N≥N₀,
      let R := (2:ℝ)^N
      let q := ⌈κ*(N:ℝ)⌉₊
      let s := ⌈σ₀*(N:ℝ)⌉₊
      let σ := (s:ℝ)/N
      let M := 4*(N/q)+5
      let K := M+N/s
      0<N ∧ 0<q ∧ 0<s ∧ s≤q ∧
      κ*(N:ℝ)≤q ∧ (q:ℝ)≤κ*N+1 ∧ σ₀≤σ ∧ σ≤2*σ₀ ∧
      (K:ℝ)≤R^η ∧ 2≤R^η ∧
      (K:ℝ)*common+(M:ℝ)*(B*σ)+((d:ℝ)/N)*(10*q)+
        (η+(d:ℝ)*(100*q)/N+4*σ)+η≤β/4 := by
  obtain ⟨κ,hκ,σ₀,hσ₀,η,hη,hσκ,hκmax,N₁,H₁⟩ := actual_descent_choose_parameters d hβ
    (B:=2*B+1) (by linarith)
  let common := η/(4/κ+5+1/σ₀)
  have hDen : 0<4/κ+5+1/σ₀ := by positivity
  have hcommon : 0<common := div_pos hη hDen
  obtain ⟨N₂,H₂⟩ := actualLiteral_dyadic_poly_absorb (C:=4/κ+5+1/σ₀) (by positivity) hη 0
  obtain ⟨N₃,H₃⟩ := actualLiteral_dyadic_poly_absorb (C:=2) (by norm_num) hη 0
  obtain ⟨N₄,hN₄⟩ := exists_nat_gt (1/σ₀)
  refine ⟨κ,hκ,σ₀,hσ₀,η,hη,common,hcommon,hσκ,hκmax,max N₁ (max N₂ (max N₃ N₄)),?_⟩
  intro N hN
  let R := (2:ℝ)^N
  let q := ⌈κ*(N:ℝ)⌉₊
  let s := ⌈σ₀*(N:ℝ)⌉₊
  let σ := (s:ℝ)/N
  let M := 4*(N/q)+5
  let K := M+N/s
  obtain ⟨hNp,hBudget⟩ := H₁ N (by omega)
  have hNrp : 0<(N:ℝ) := by positivity
  have hqlo : κ*(N:ℝ)≤q := Nat.le_ceil _
  have hqhi : (q:ℝ)≤κ*N+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hslo : σ₀*(N:ℝ)≤s := Nat.le_ceil _
  have hshi : (s:ℝ)≤σ₀*N+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hqp : 0<q := by
    exact_mod_cast (mul_pos hκ hNrp).trans_le hqlo
  have hsp : 0<s := by
    exact_mod_cast (mul_pos hσ₀ hNrp).trans_le hslo
  have hσlo : σ₀≤σ := (le_div_iff₀ hNrp).mpr hslo
  have hσhi : σ≤2*σ₀ := by
    have hN₄' : (N₄:ℝ)≤N := by exact_mod_cast (show N₄≤N by omega)
    have hNbig : 1≤σ₀*(N:ℝ) := by
      have hh := (div_le_iff₀ hσ₀).mp (hN₄.le.trans hN₄')
      simpa [mul_comm] using hh
    apply (div_le_iff₀ hNrp).mpr
    linarith
  have hsq : s≤q := by
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_right (by linarith) hNrp.le
  obtain ⟨hM,hK⟩ := actual_descent_path_real_bounds hNp hqp hsp hκ hσ₀ hqlo hslo
  have hKη : (K:ℝ)≤R^η := hK.trans (by simpa using H₂ N (by omega))
  have htwo : 2≤R^η := by simpa using H₃ N (by omega)
  have hco : (K:ℝ)*common≤η := by
    calc
      _ ≤ (4/κ+5+1/σ₀)*common := mul_le_mul_of_nonneg_right hK hcommon.le
      _ = η := by dsimp [common]; field_simp [hDen.ne'] <;> ring
  have hcost : (M:ℝ)*(B*σ)≤(4/κ+5)*(2*B+1)*σ₀-4*σ₀ := by
    have hbase : (4/κ+5)*B*σ≤(4/κ+5)*B*(2*σ₀) := mul_le_mul_of_nonneg_left hσhi (by positivity)
    have hupper := (mul_le_mul_of_nonneg_right hM (show 0≤B*σ from by positivity))
    dsimp [M] at hupper ⊢
    have hEq : (4/κ+5)*(B*σ)=(4/κ+5)*B*σ := by ring
    rw [hEq] at hupper
    have hmargin : 4*σ₀≤(4/κ+5)*σ₀ := mul_le_mul_of_nonneg_right (show (4:ℝ)≤4/κ+5 by linarith [show 0≤4/κ by positivity]) hσ₀.le
    nlinarith only [hupper,hbase,hmargin]
  have hqR : (q:ℝ)/N≤κ+1/N := by
    apply (div_le_iff₀ hNrp).mpr
    rw [add_mul,div_mul_cancel₀ _ hNrp.ne']
    exact hqhi
  have hqCost := mul_le_mul_of_nonneg_left hqR (show 0≤110*(d:ℝ) by positivity)
  have hσcost : 4*σ≤8*σ₀ := by linarith
  refine ⟨hNp,hqp,hsp,hsq,hqlo,hqhi,hσlo,hσhi,hKη,htwo,?_⟩
  calc
    _ = (K:ℝ)*common+(M:ℝ)*(B*σ)+110*(d:ℝ)*((q:ℝ)/N)+4*σ+2*η := by ring
    _ ≤ η+((4/κ+5)*(2*B+1)*σ₀-4*σ₀)+(110*(d:ℝ)*(κ+1/N))+8*σ₀+2*η :=
      by gcongr
    _ = 110*(d:ℝ)*κ+110*(d:ℝ)/N+(4/κ+5)*(2*B+1)*σ₀+4*σ₀+3*η := by ring
    _ ≤ β/4 := hBudget
end
end Falconer
