import Mathlib.Algebra.Order.Chebyshev
import Falconer.RenDyadicNets

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- Exact original graph double counting followed by Cauchy–Schwarz. -/
theorem ren_dual_incidence_energy (P : Finset X) (T : Finset Y) (F : X → Finset Y)
    (D : ℕ) (hF : ∀ p∈P, F p⊆T ∧ (F p).card=D) :
    ((P.card:ℝ)*D)^2 ≤ T.card * ∑ p∈P,∑ p'∈P,((F p∩F p').card:ℝ) := by
  classical
  let w := fun t : Y => ((P.filter fun p=>t∈F p).card:ℝ)
  have hsum : ∑ t∈T,w t=(P.card:ℝ)*D := by
    have he (p : X) (hp : p∈P) : (∑ t∈T, if t∈F p then (1:ℝ) else 0)=D := by
      rw [←Finset.sum_filter]
      have hh : T.filter (fun t=>t∈F p)=F p := by
        ext t
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun ht=>⟨(hF p hp).1 ht,ht⟩⟩
      rw [hh]
      simp [(hF p hp).2]
    calc
      _ = ∑ t∈T,∑ p∈P,if t∈F p then (1:ℝ) else 0 := by simp [w,Finset.sum_filter]
      _ = ∑ p∈P,∑ t∈T,if t∈F p then (1:ℝ) else 0 := Finset.sum_comm
      _ = ∑ _p∈P,(D:ℝ) := Finset.sum_congr rfl he
      _ = _ := by simp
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
        exact ⟨And.right,fun ht=>⟨(hF p hp).1 (Finset.mem_inter.mp ht).1,ht⟩⟩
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

/-- Uniform dyadic energy estimate for a finite point family under
the actual normalized ball profile. This is the clipped critical
energy bound used in Ren's elementary dual estimate. -/
theorem ren_dual_dyadic_energy
    (P : Finset X) (p : X) (ρ : X → X → ℝ) (N : ℕ) (s K : ℝ)
    (hs : 0≤s) (hK : 1≤K)
    (hball : ∀ r, renDepthRadius N≤r → r≤1 →
      ((P.filter fun z=>ρ p z≤r).card:ℝ)≤K*P.card*r^s)
    (hρ : ∀ z∈P,0≤ρ p z) :
    ∑ z∈P,(max (renDepthRadius N) (ρ p z))^(-s)≤
      (1+(N+1:ℕ)*2^s)*K*P.card := by
  let δ := renDepthRadius N
  have hδ : 0<δ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  let H := fun j : ℕ => renDepthRadius j
  have hmono : Antitone H := by intro i j hij; unfold H renDepthRadius; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have hstep (z : X) (hz : z∈P) :
      (max δ (ρ p z))^(-s)≤1+∑ j∈Finset.range (N+1), if ρ p z≤H j then (H j)^(-s)*2^s else 0 := by
    let r := max δ (ρ p z)
    have hr : 0<r := hδ.trans_le (le_max_left _ _)
    by_cases hsmall : r≤1
    · let I := (Finset.range (N+1)).filter (fun j=>r≤H j)
      have hI : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,hsmall⟩⟩
      let j := I.max' hI
      have hj := Finset.mem_filter.mp (Finset.max'_mem I hI)
      have hjN : j≤N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj.1)
      have hlow : H j/2≤r := by
        by_cases he : j=N
        · have hh : H j=δ := by rw [he]
          rw [hh]
          exact (by linarith : δ/2≤δ).trans (le_max_left _ _)
        · have hjlt : j<N := lt_of_le_of_ne hjN he
          have hnext : j+1∉I := by
            intro hh
            have h := Finset.le_max' I _ hh
            omega
          have hstrict : H (j+1)<r := lt_of_not_ge (fun h =>
            hnext (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩))
          have heq : H (j+1)=H j/2 := by unfold H renDepthRadius; rw [pow_succ] <;> ring
          rw [heq] at hstrict
          exact hstrict.le
      have hpos : 0<H j := renDepthRadius_pos _
      have hupper : r^(-s)≤(H j)^(-s)*2^s := by
        have hh := Real.rpow_le_rpow_of_exponent_nonpos (by positivity : 0<H j/2) hlow (neg_nonpos.mpr hs)
        rw [Real.div_rpow hpos.le (by norm_num : 0≤(2:ℝ)),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
          div_inv_eq_mul] at hh
        exact hh
      have hjrad : ρ p z≤H j := (le_max_right _ _).trans hj.2
      have hsum : (H j)^(-s)*2^s≤∑ j∈Finset.range (N+1), if ρ p z≤H j then (H j)^(-s)*2^s else 0 := by
        have hnon (i : ℕ) (_ : i∈Finset.range (N+1)) :
            0≤(if ρ p z≤H i then (H i)^(-s)*2^s else 0) := by
          split
          · exact mul_nonneg (Real.rpow_nonneg (renDepthRadius_pos i).le _) (Real.rpow_nonneg (by norm_num) _)
          · exact le_rfl
        have hh := Finset.single_le_sum hnon hj.1
        change (if ρ p z≤H j then (H j)^(-s)*2^s else 0)≤_ at hh
        rwa [if_pos hjrad] at hh
      exact hupper.trans (hsum.trans (by linarith))
    · have hge : 1≤r := le_of_not_ge hsmall
      have hupper : r^(-s)≤1 := by rw [Real.rpow_neg hr.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge hs)
      exact hupper.trans (by
        have hh : 0≤∑ j∈Finset.range (N+1), if ρ p z≤H j then (H j)^(-s)*2^s else 0 :=
          Finset.sum_nonneg fun i hi=>by
            split
            · exact mul_nonneg (Real.rpow_nonneg (renDepthRadius_pos i).le _) (Real.rpow_nonneg (by norm_num) _)
            · exact le_rfl
        linarith)
  have hsumJ (j : ℕ) (hj : j∈Finset.range (N+1)) :
      ∑ z∈P, (if ρ p z≤H j then (H j)^(-s)*2^s else 0)≤2^s*K*P.card := by
    have hjN : j≤N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpos : 0<H j := renDepthRadius_pos _
    have hrδ : δ≤H j := hmono hjN
    have hr1 : H j≤1 := by unfold H renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    calc
      _ ≤ (K*P.card*(H j)^s)*((H j)^(-s)*2^s) := mul_le_mul_of_nonneg_right
        (hball (H j) hrδ hr1) (by positivity)
      _ = _ := by rw [show (K*(P.card:ℝ)*(H j)^s)*((H j)^(-s)*2^s)=
          2^s*K*P.card*((H j)^s*(H j)^(-s)) by ring,←Real.rpow_add hpos,add_neg_cancel,Real.rpow_zero,mul_one]
  calc
    _ ≤ ∑ z∈P,(1+∑ j∈Finset.range (N+1), if ρ p z≤H j then (H j)^(-s)*2^s else 0) :=
      Finset.sum_le_sum hstep
    _ = P.card+∑ j∈Finset.range (N+1),∑ z∈P, if ρ p z≤H j then (H j)^(-s)*2^s else 0 := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]; simp
    _ ≤ P.card+∑ _j∈Finset.range (N+1),2^s*K*P.card := add_le_add_left (Finset.sum_le_sum hsumJ) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg P.card)]

end
end Falconer
