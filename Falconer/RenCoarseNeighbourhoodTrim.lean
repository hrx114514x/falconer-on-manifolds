import Falconer.RenProjectionPairTrim
import Falconer.RenGraphCommonPairBounds

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}

/-- Row-energy trimming on actual coarse point labels. All retained
cells have critical longitudinal point ball counts; the clipping
includes diagonal cells and the original label metric. -/
theorem ren_coarse_neighbourhood_trim
    (δ s Λ : ℝ) (hδ : 0<δ) (hs : 0≤s) (hΛ : 0<Λ)
    (o : Fin d→ℝ) (Q : Finset (Fin d→ℤ)) (hQ : Q.Nonempty)
    (henergy : ∑ p∈Q,∑ z∈Q,(max δ (renGraphPairDistance o δ p z))^(-s)≤Λ) :
    ∃ Q' : Finset (Fin d→ℤ),Q'⊆Q ∧ (Q.card:ℝ)≤2*Q'.card ∧
      ∀ p∈Q',∀ r≥δ,
        ((Q'.filter fun z=>renGraphPairDistance o δ p z≤r).card:ℝ)≤
          (4*Λ/(Q.card:ℝ)^2)*Q'.card*r^s := by
  let f := fun p=>∑ z∈Q,(max δ (renGraphPairDistance o δ p z))^(-s)
  let K := Λ/(Q.card:ℝ)
  have hQ0 : 0<(Q.card:ℝ) := by exact_mod_cast hQ.card_pos
  have hK : 0<K := by dsimp [K]; positivity
  have hmean : ∑ p∈Q,f p≤K*Q.card := henergy.trans_eq (by dsimp [K]; field_simp)
  let Q' := Q.filter fun p=>f p≤2*K
  have hsize := ren_finite_markov_half Q f K hK (fun p _=>Finset.sum_nonneg fun z _=>Real.rpow_nonneg
    (hδ.le.trans (le_max_left _ _)) _) hmean
  refine ⟨Q',Finset.filter_subset _ _,hsize,?_⟩
  intro p hp r hr
  let A := Q'.filter fun z=>renGraphPairDistance o δ p z≤r
  have hr0 := hδ.trans_le hr
  have hrow := (Finset.mem_filter.mp hp).2
  have hA : A⊆Q := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hct : (A.card:ℝ)*r^(-s)≤f p := by
    calc
      _ = ∑ _z∈A,r^(-s) := by simp [mul_comm]
      _ ≤ ∑ z∈A,(max δ (renGraphPairDistance o δ p z))^(-s) :=
        Finset.sum_le_sum fun z hz=>Real.rpow_le_rpow_of_nonpos (hδ.trans_le (le_max_left _ _))
          (max_le hr (Finset.mem_filter.mp hz).2) (neg_nonpos.mpr hs)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hA (fun z _ _=>Real.rpow_nonneg
          (hδ.le.trans (le_max_left _ _)) _)
  have hh := mul_le_mul_of_nonneg_right (hct.trans hrow) (Real.rpow_nonneg hr0.le s)
  rw [mul_assoc,←Real.rpow_add hr0,neg_add_cancel,Real.rpow_zero,mul_one] at hh
  have hpay : 2*K≤(4*Λ/(Q.card:ℝ)^2)*Q'.card := by
    dsimp only [K]
    apply le_of_mul_le_mul_right _ (pow_pos hQ0 2)
    rw [show (2*(Λ/(Q.card:ℝ)))*(Q.card:ℝ)^2=2*Λ*Q.card by field_simp [hQ0.ne'] <;> ring,
      show (4*Λ/(Q.card:ℝ)^2*Q'.card)*(Q.card:ℝ)^2=4*Λ*Q'.card by field_simp [hQ0.ne']]
    have hh' := mul_le_mul_of_nonneg_left hsize (show 0≤2*Λ by positivity)
    exact hh'.trans_eq (by ring)
  exact hh.trans (mul_le_mul_of_nonneg_right hpay (Real.rpow_nonneg hr0.le _))

/-- Within one actual coarse graph tube, the longitudinal chart
coordinate controls max-coordinate point distance with the same
fixed normalized width. -/
theorem renGraph_longitudinal_distance
    (δ C : ℝ) (hδ : 0<δ) (hC : 0≤C)
    (o : Fin d→ℝ) (u : RenGraphNetTube d) (hs : ∀ i,|u.sl δ i|≤2)
    (p z : Fin d→ℤ)
    (hp : u.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hz : u.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ z))
    (r : ℝ) (hr : δ≤r)
    (hcoord : |RenGraphNetTube.gridPoint o δ z u.chart-RenGraphNetTube.gridPoint o δ p u.chart|≤r) :
    renGraphPairDistance o δ p z≤(2*C+2)*r := by
  let x := RenGraphNetTube.gridPoint o δ p
  let y := RenGraphNetTube.gridPoint o δ z
  have hr0 := hδ.trans_le hr
  apply (min_le_right _ _).trans
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |y i-x i|≤_
  have he : y i-x i=(y i-(u.sl δ i*y u.chart+u.it δ i))-
    (x i-(u.sl δ i*x u.chart+u.it δ i))+u.sl δ i*(y u.chart-x u.chart) := by ring
  rw [he]
  have h1 := abs_sub (y i-(u.sl δ i*y u.chart+u.it δ i)) (x i-(u.sl δ i*x u.chart+u.it δ i))
  have h2 := abs_add_le ((y i-(u.sl δ i*y u.chart+u.it δ i))-
    (x i-(u.sl δ i*x u.chart+u.it δ i))) (u.sl δ i*(y u.chart-x u.chart))
  have h3 : |u.sl δ i*(y u.chart-x u.chart)|≤2*r := by
    rw [abs_mul]
    exact mul_le_mul (hs i) hcoord (abs_nonneg _) (by norm_num)
  linarith [hp i,hz i,mul_le_mul_of_nonneg_left hr hC]

end
end Falconer
