import Falconer.ActualGraphRouting
import Falconer.RawEdgeMass
import Falconer.ActualBScaleBudget

open MeasureTheory
open scoped BigOperators
namespace Falconer
noncomputable section

/-- Exact raw-four-mass payment, allowing any retained mask on the
occupied product grid, and any nonnegative per-cap coefficient.
No four-cell cardinality factor is paid. -/
theorem actualGraph_rejected_raw_mass_sum {A B κ : Type*}
    (s₁ : Finset A) (s₂ : Finset B) (s : Finset (A×B)) (caps : Finset κ)
    (hs : s ⊆ s₁ ×ˢ s₂) (route : κ → A×B → A×B → GraphRoute)
    (m : A→ℝ) (n : B→ℝ) (C : κ→ℝ)
    (hm : ∀ a, 0  ≤  m a) (hn : ∀ b, 0  ≤  n b) (hC : ∀ c∈caps, 0  ≤  C c)
    {M N : ℝ} (hM : ∑ a∈s₁, m a ≤ M) (hN : ∑ b∈s₂, n b ≤ N) :
    (∑ c∈caps, ∑ i∈s, ∑ j∈s.filter (fun j => route c i j ≠ .retained),
      C c*((m i.1*n i.2)*(m j.1*n j.2)))  ≤  (∑ c∈caps, C c)*(M^2*N^2) := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c hc
  have hpair (i : A×B) (j : A×B) : 0  ≤  (m i.1*n i.2)*(m j.1*n j.2) :=
    mul_nonneg (mul_nonneg (hm _) (hn _)) (mul_nonneg (hm _) (hn _))
  have hMass : (∑ i∈s, ∑ j∈s.filter (fun j => route c i j ≠ .retained), (m i.1*n i.2)*(m j.1*n j.2)) ≤ M^2*N^2 := by
    calc
      _ ≤ ∑ i∈s, ∑ j∈s₁×ˢs₂, (m i.1*n i.2)*(m j.1*n j.2) := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset (fun j => route c i j ≠ .retained) s).trans hs)
          (fun j _ _ => hpair i j)
      _ ≤ ∑ i∈s₁×ˢs₂, ∑ j∈s₁×ˢs₂, (m i.1*n i.2)*(m j.1*n j.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Finset.sum_nonneg (fun j _ => hpair i j))
      _ ≤ M^2*N^2 := by
        have h := sum_filtered_raw_edge_mass_le s₁ s₂ (fun _ => True) m n hm hn hM hN
        simpa only [Finset.filter_true_of_mem (fun _ _ => trivial),Finset.sum_product] using h
  calc
    _ = C c*(∑ i∈s, ∑ j∈s.filter (fun j => route c i j ≠ .retained), (m i.1*n i.2)*(m j.1*n j.2)) := by simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMass (hC c hc)

/-- Actual original measurable partition cells yield the parent raw
four-mass bound, before applying oscillatory decay and normalization. -/
theorem actualGraph_rejected_cells_mass_sum {X Y A B κ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s₁ : Finset A) (s₂ : Finset B) (s : Finset (A×B)) (caps : Finset κ)
    (hs : s ⊆ s₁ ×ˢ s₂) (route : κ → A×B → A×B → GraphRoute)
    (a : A→Set X) (b : B→Set Y) (P : Set X) (Q : Set Y)
    (ha : Set.PairwiseDisjoint (↑s₁) a) (hb : Set.PairwiseDisjoint (↑s₂) b)
    (hma : ∀ i∈s₁, MeasurableSet (a i)) (hmb : ∀ i∈s₂, MeasurableSet (b i))
    (hsa : ∀ i∈s₁, a i⊆P) (hsb : ∀ i∈s₂, b i⊆Q)
    (C : κ→ℝ) (hC : ∀ c∈caps, 0  ≤  C c) :
    (∑ c∈caps, ∑ i∈s, ∑ j∈s.filter (fun j => route c i j ≠ .retained),
      C c*((μ.real (a i.1)*ν.real (b i.2))*(μ.real (a j.1)*ν.real (b j.2))))  ≤
      (∑ c∈caps, C c)*((μ.real P)^2*(ν.real Q)^2) :=
  actualGraph_rejected_raw_mass_sum s₁ s₂ s caps hs route
    (fun i => μ.real (a i)) (fun i => ν.real (b i)) C
    (fun _=>measureReal_nonneg) (fun _=>measureReal_nonneg) hC
    (sum_child_measureReal_le μ s₁ a P ha hma hsa) (sum_child_measureReal_le ν s₂ b Q hb hmb hsb)

/-- Exact normalized rejection gain after paying raw parent masses.
This specifically cancels child probability normalizers, not a
cardinality count of rejected four-point labels. -/
theorem actualGraph_normalized_rejected_mass_power {X Y A B κ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s₁ : Finset A) (s₂ : Finset B) (s : Finset (A×B)) (caps : Finset κ)
    (hs : s ⊆ s₁ ×ˢ s₂) (route : κ → A×B → A×B → GraphRoute)
    (a : A→Set X) (b : B→Set Y) (P : Set X) (Q : Set Y)
    (ha : Set.PairwiseDisjoint (↑s₁) a) (hb : Set.PairwiseDisjoint (↑s₂) b)
    (hma : ∀ i∈s₁, MeasurableSet (a i)) (hmb : ∀ i∈s₂, MeasurableSet (b i))
    (hsa : ∀ i∈s₁, a i⊆P) (hsb : ∀ i∈s₂, b i⊆Q)
    (hP : 0 < μ.real P) (hQ : 0 < ν.real Q)
    (C : κ→ℝ) (hC : ∀ c∈caps, 0  ≤  C c)
    {R σ w K T D : ℝ} (hR : 1 ≤ R) (hw : 0  ≤  w) (hD : 0 < D)
    (hgain : w ≤ D*R^(-26*σ)) (J : ℕ) (hpow : K+T ≤ (26*σ)*(J:ℝ))
    (hCap : ∑ c∈caps,C c ≤ R^K) :
    ((∑ c∈caps, ∑ i∈s, ∑ j∈s.filter (fun j => route c i j ≠ .retained),
      C c*((μ.real (a i.1)*ν.real (b i.2))*(μ.real (a j.1)*ν.real (b j.2))))*w^J) /
      (μ.real P*ν.real Q)^2  ≤  D^J*R^(-T) := by
  have h := actualGraph_rejected_cells_mass_sum μ ν s₁ s₂ s caps hs route a b P Q ha hb hma hmb hsa hsb C hC
  have hPQ : 0 < (μ.real P*ν.real Q)^2 := by positivity
  calc
    _  ≤  (((∑ c∈caps,C c)*((μ.real P)^2*(ν.real Q)^2))*w^J)/(μ.real P*ν.real Q)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg hw _)) hPQ.le
    _ = (∑ c∈caps,C c)*w^J := by field_simp; ring
    _  ≤  R^K*w^J := mul_le_mul_of_nonneg_right hCap (pow_nonneg hw _)
    _ = w^J*R^K := mul_comm ..
    _  ≤  _ := rejectionCombined_power_gain hR hw hD hgain J hpow

end
end Falconer
