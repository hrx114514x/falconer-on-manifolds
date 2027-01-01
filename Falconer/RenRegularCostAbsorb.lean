import Falconer.RenRegularCostFiveSubpower
import Falconer.RenGraphProductPlateProfile

namespace Falconer
noncomputable section
open Classical Finset Filter
open scoped Topology

/-- Simultaneous uniform power absorption of all five normalized
costs, with one original loss exponent and one depth threshold. -/
theorem renRegularCost_five_absorb
    (d k : ℕ) (B C q t κ β η : ℝ)
    (hB : 0≤B) (hC : 0≤C) (hη : 0<η) :
    ∃ ε : ℝ, ε>0 ∧ ∃ N : ℕ,∀ n≥N,∀ x:Fin 9→ℝ,
      (∀ i,1≤x i ∧ x i≤renDepthRadius n^(-ε)) →
      let c := renRegularCostsFromLosses d n k B C q t κ β x
      let δ := renDepthRadius n
      c.Ky≤δ^(-η) ∧ c.Kx≤δ^(-η) ∧ δ^η≤c.ax ∧ δ^η≤c.aD ∧ c.bT≤δ^(-η) := by
  let c := fun n x=>renRegularCostsFromLosses d n k B C q t κ β x
  let f := fun (i:Fin 5) n x=>(![ (c n x).Ky,(c n x).Kx,(c n x).ax,(c n x).aD,(c n x).bT] : Fin 5→ℝ) i
  obtain ⟨hy,hx,ha,hD,hT⟩ := renRegularCost_five_subpower d k B C q t κ β hB hC
  have hF : ∀ i∈(Finset.univ:Finset (Fin 5)),renUniformSubpower (f i) := by
    intro i hi
    fin_cases i <;> simp [f,c] <;> assumption
  obtain ⟨ε,hε,N,hN⟩ := ren_subpower_finite_family Finset.univ f hF η hη
  refine ⟨ε,hε,N,?_⟩
  intro n hn x hx'
  dsimp only
  have h := hN n hn x hx'
  exact ⟨(h 0 (Finset.mem_univ _)).2,(h 1 (Finset.mem_univ _)).2,
    (h 2 (Finset.mem_univ _)).1,(h 3 (Finset.mem_univ _)).1,(h 4 (Finset.mem_univ _)).2⟩

def renRegularFixedBound (d : ℕ) (B C : ℝ) : ℝ :=
  max (B+d) ((d:ℝ)*(B+d+C+3))

def renRegularFixedKappa (k : ℕ) (β : ℝ) : ℝ := (β/2)/((k+2:ℕ):ℝ)

theorem renRegularCosts_fixed_geometry
    (d n k : ℕ) (B C q t κ β : ℝ)
    (hB : 0≤B) (hC : 0≤C) (x : Fin 9→ℝ) :
    let c := renRegularCostsFromLosses d n k B C q t κ β x
    0≤c.B ∧ c.B≤renRegularFixedBound d B C ∧ c.C=C+2 ∧ c.κ=renRegularFixedKappa k β := by
  dsimp only [renRegularCostsFromLosses,renRegularProductCosts,renRegularFixedBound,renRegularFixedKappa]
  have hδ : 0≤renDepthRadius n := (renDepthRadius_pos n).le
  have hδ1 : renDepthRadius n≤1 := by unfold renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hBc : B+(d:ℝ)*renDepthRadius n≤B+d := by
    linarith [mul_le_mul_of_nonneg_left hδ1 (Nat.cast_nonneg (α:=ℝ) d)]
  exact ⟨by positivity,max_le_max hBc (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)),rfl,rfl⟩

theorem renRegularCosts_transverse_ge_one
    (d n k : ℕ) (B C q t κ β : ℝ) (hβ : 0≤β) (x : Fin 9→ℝ) (hx : 1≤x 8) :
    1≤(renRegularCostsFromLosses d n k B C q t κ β x).Kx := by
  let κ' := renRegularFixedKappa k β
  have hκ' : 0≤κ' := by dsimp [κ',renRegularFixedKappa]; positivity
  have hpow : 1≤((d:ℝ)+1)^κ' := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) d]) hκ'
  dsimp only [renRegularCostsFromLosses,renRegularProductCosts]
  calc
    1 ≤ 2*x 8*1*((d:ℝ)+1)^κ' := by
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hx) (by norm_num)) hpow
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      · positivity

theorem renDepthRadius_eventually_neg_ge (η a : ℝ) (hη : 0<η) :
    ∃ N : ℕ,∀ n≥N,a≤renDepthRadius n^(-η) := by
  obtain ⟨ε,hε,N,hN⟩ := ren_subpower_const (ι:=Unit) (max 1 a)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) η hη
  refine ⟨N,?_⟩
  intro n hn
  exact (le_max_right 1 a).trans (hN n hn (fun _=>1)
    (fun _=>⟨le_rfl,by
      rw [Real.rpow_neg (renDepthRadius_pos n).le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos (renDepthRadius_pos n) ε)).mpr
        (renDepthRadius_rpow_le_one n ε hε.le)⟩)).2

/-- The geometric constants in the actual product→strong slicing wrapper
are uniformly bounded by fixed original dimension and width constants,
so their losses also fit inside the same desired η budget. -/
theorem renRegular_fixed_geometry_absorb
    (d k : ℕ) (B C β η : ℝ) (hB : 0≤B) (hC : 0≤C) (hβ : 0≤β) (hη : 0<η) :
    ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      δ^η<1/2 ∧
      ((2*⌈2*(C+2)⌉₊+1:ℕ):ℝ)^(d-1)≤δ^(-η) ∧
      ((2*⌈(C+2)+1⌉₊+1:ℕ):ℝ)^(d-1)≤δ^(-η) ∧
      (renProductPlateConstant d (2*renRegularFixedBound d B C) (C+2))^(renRegularFixedKappa k β)≤δ^(-η) ∧
      max 1 (2*(d:ℝ)*(C+1))*renDepthRadius (2*n)≤1 ∧
      max 1 (2*(d:ℝ)*(C+B+6))*δ≤1 ∧
      max 1 (2*(d:ℝ)*(C+3))*δ≤1 := by
  let L : ℝ := ((2*⌈2*(C+2)⌉₊+1:ℕ):ℝ)^(d-1)
  let Ls : ℝ := ((2*⌈(C+2)+1⌉₊+1:ℕ):ℝ)^(d-1)
  let A := (renProductPlateConstant d (2*renRegularFixedBound d B C) (C+2))^(renRegularFixedKappa k β)
  let W := max (max 1 (2*(d:ℝ)*(C+1))) (max (max 1 (2*(d:ℝ)*(C+B+6))) (max 1 (2*(d:ℝ)*(C+3))))
  have hW : 0<W := by dsimp [W]; positivity
  obtain ⟨N₁,hN₁⟩ := renDepthRadius_eventually_neg_ge η (max L (max Ls A)) hη
  obtain ⟨N₂,hN₂⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero η hη).eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)))
  obtain ⟨N₃,hN₃⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero 1 one_pos).eventually
    (gt_mem_nhds (show 0<1/W by positivity)))
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro n hn
  dsimp only
  have hh := hN₁ n ((le_max_left _ _).trans hn)
  have hh₂ := hN₂ n ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hn))
  have hh₃ := hN₃ n ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hn))
  rw [Real.rpow_one] at hh₃
  have hWδ : W*renDepthRadius n≤1 := by
    exact (by simpa [mul_comm] using (le_div_iff₀ hW).mp hh₃.le)
  have hδ : 0≤renDepthRadius n := (renDepthRadius_pos n).le
  have hδfine : renDepthRadius (2*n)≤renDepthRadius n := renDepthRadius_anti (by omega)
  exact ⟨hh₂,(le_max_left _ _).trans hh,(le_max_left _ _).trans ((le_max_right _ _).trans hh),
    (le_max_right _ _).trans ((le_max_right _ _).trans hh),
    (mul_le_mul (le_max_left _ _) hδfine (renDepthRadius_pos _).le hW.le).trans hWδ,
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ).trans hWδ,
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hδ).trans hWδ⟩

end
end Falconer
