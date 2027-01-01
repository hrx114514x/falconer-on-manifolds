import Mathlib.Algebra.Order.Chebyshev
import Falconer.RenDyadicNets

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Exact original graph double counting followed by Cauchy–Schwarz. -/
theorem ren_dual_incidence_energy_variable (P : Finset X) (T : Finset Y) (F : X → Finset Y)
    (hF : ∀ p∈P, F p⊆T) :
    (∑ p∈P,((F p).card:ℝ))^2 ≤ T.card * ∑ p∈P,∑ p'∈P,((F p∩F p').card:ℝ) := by
  classical
  let w := fun t : Y => ((P.filter fun p=>t∈F p).card:ℝ)
  have hsum : ∑ t∈T,w t=∑ p∈P,((F p).card:ℝ) := by
    have he (p : X) (hp : p∈P) : (∑ t∈T, if t∈F p then (1:ℝ) else 0)=(F p).card := by
      rw [←Finset.sum_filter]
      have hh : T.filter (fun t=>t∈F p)=F p := by
        ext t
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun ht=>⟨hF p hp ht,ht⟩⟩
      rw [hh]
      simp
    calc
      _ = ∑ t∈T,∑ p∈P,if t∈F p then (1:ℝ) else 0 := by simp [w,Finset.sum_filter]
      _ = ∑ p∈P,∑ t∈T,if t∈F p then (1:ℝ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl he
  have hsq : ∑ t∈T,(w t)^2=∑ p∈P,∑ p'∈P,((F p∩F p').card:ℝ) := by
    have hw (t : Y) : w t=∑ p∈P,if t∈F p then (1:ℝ) else 0 := by simp [w,Finset.sum_filter]
    have hct (p p' : X) (hp : p∈P) (hp' : p'∈P) :
        (∑ t∈T,(if t∈F p then (1:ℝ) else 0)*(if t∈F p' then (1:ℝ) else 0))=((F p∩F p').card:ℝ) := by
      have he (t : Y) : (if t∈F p then (1:ℝ) else 0)*(if t∈F p' then (1:ℝ) else 0) =
          if t∈F p∩F p' then 1 else 0 := by by_cases h : t∈F p <;> by_cases h' : t∈F p' <;> simp [h,h']
      simp_rw [he,←Finset.sum_filter]
      have he' : T.filter (fun t=>t∈F p∩F p')=F p∩F p' := by
        ext t
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun ht=>⟨hF p hp (Finset.mem_inter.mp ht).1,ht⟩⟩
      rw [he']
      simp
    calc
      _ = ∑ t∈T, ((∑ p∈P,if t∈F p then (1:ℝ) else 0)*(∑ p'∈P,if t∈F p' then (1:ℝ) else 0)) := by simp_rw [hw,pow_two]
      _ = ∑ t∈T,∑ p∈P,∑ p'∈P,
          (if t∈F p then (1:ℝ) else 0)*(if t∈F p' then (1:ℝ) else 0) := by
        simp_rw [Finset.sum_mul,Finset.mul_sum]
      _ = ∑ p∈P,∑ p'∈P,∑ t∈T,
          (if t∈F p then (1:ℝ) else 0)*(if t∈F p' then (1:ℝ) else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        exact Finset.sum_congr rfl (fun p' hp' => hct p p' hp hp')

  rw [←hsum,←hsq]
  exact sq_sum_le_card_mul_sum_sq

end
end Falconer
