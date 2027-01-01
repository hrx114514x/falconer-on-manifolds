import Falconer.RenDualIncidenceEnergy
import Mathlib.Analysis.SpecificLimits.Basic

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators Topology
open Classical

/-- Choose a genuine dyadic scale just above the original h. -/
theorem renOSW_dyadic_above {h : ℝ} (hh : 0<h) (hh1 : h≤1) :
    ∃ N : ℕ, h≤renDepthRadius N ∧ renDepthRadius N<2*h := by
  have Hlim : Tendsto renDepthRadius atTop (𝓝 0) := by
    unfold renDepthRadius
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have Hex : ∃ n,renDepthRadius n<h := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (Hlim (Iio_mem_nhds hh))
    exact ⟨n,hn n le_rfl⟩
  let j := Nat.find Hex
  have hj : renDepthRadius j<h := Nat.find_spec Hex
  have hj0 : j≠0 := by intro he; rw [he] at hj; simp [renDepthRadius] at hj; linarith
  obtain ⟨N,he⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  refine ⟨N,?_,?_⟩
  · by_contra! hN
    have H := Nat.find_min' Hex hN
    omega
  · rw [he,renDepthRadius,pow_succ] at hj
    unfold renDepthRadius
    linarith

/-- Uniform clipped inverse energy from a quadratic weighted ball
profile. Unlike the critical energy lemma, the geometric sum converges
uniformly at every dyadic depth. All weights are the original finite law. -/
theorem renOSW_dyadic_inverse_energy {ι : Type*} [Fintype ι]
    (w d : ι→ℝ) (N : ℕ) {K : ℝ}
    (hw : ∀ i,0≤w i) (ht : ∑ i,w i=1) (hK : 0≤K)
    (hball : ∀ r, renDepthRadius N≤r → r≤1 →
      (∑ i,if d i≤r then w i else 0) ≤ K*r^2) :
    ∑ i,w i/(max (renDepthRadius N) (d i))≤1+4*K := by
  let δ := renDepthRadius N
  have hδ : 0<δ := renDepthRadius_pos N
  let H := renDepthRadius
  have hmono : Antitone H := by
    intro i j hij
    unfold H renDepthRadius
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  have hstep (i:ι) : (max δ (d i))⁻¹≤
      1+∑ j∈Finset.range (N+1),if d i≤H j then 2/(H j) else 0 := by
    let r := max δ (d i)
    have hr : 0<r := hδ.trans_le (le_max_left _ _)
    by_cases hsmall : r≤1
    · let I := (Finset.range (N+1)).filter (fun j=>r≤H j)
      have hI : I.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,by simpa [H,renDepthRadius] using hsmall⟩⟩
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
            have hh' := Finset.le_max' I _ hh
            omega
          have hstrict : H (j+1)<r := lt_of_not_ge (fun h =>
            hnext (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩))
          have heq : H (j+1)=H j/2 := by unfold H renDepthRadius; rw [pow_succ] <;> ring
          rw [heq] at hstrict
          exact hstrict.le
      have hpos : 0<H j := renDepthRadius_pos _
      have hupper : r⁻¹≤2/H j := by
        have hh := (inv_le_inv₀ hr (by positivity : 0<H j/2)).mpr hlow
        convert hh using 1
        field_simp <;> ring
      have hjrad : d i≤H j := (le_max_right _ _).trans hj.2
      have hsum : 2/H j≤∑ j∈Finset.range (N+1),if d i≤H j then 2/H j else 0 := by
        have hnon (k:ℕ) (_:k∈Finset.range (N+1)) :
            0≤(if d i≤H k then 2/H k else 0) := by
          split
          · exact div_nonneg (by norm_num) (renDepthRadius_pos k).le
          · exact le_rfl
        have hh := Finset.single_le_sum hnon hj.1
        change (if d i≤H j then 2/H j else 0)≤_ at hh
        rwa [if_pos hjrad] at hh
      exact hupper.trans (hsum.trans (le_add_of_nonneg_left (by norm_num)))
    · have hupper : r⁻¹≤1 := inv_le_one_of_one_le₀ (le_of_not_ge hsmall)
      exact hupper.trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _=>by split; exact div_nonneg (by norm_num) (renDepthRadius_pos j).le; exact le_rfl))
  have hsumJ (j:ℕ) (hj:j∈Finset.range (N+1)) :
      ∑ i,w i*(if d i≤H j then 2/H j else 0)≤2*K*H j := by
    have hjN : j≤N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpos : 0<H j := renDepthRadius_pos _
    have hrδ : δ≤H j := hmono hjN
    have hr1 : H j≤1 := by unfold H renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
    have he (i:ι) : w i*(if d i≤H j then 2/H j else 0) =
        (if d i≤H j then w i else 0)*(2/H j) := by split <;> simp_all
    simp_rw [he,←Finset.sum_mul]
    calc
      _ ≤ (K*(H j)^2)*(2/H j) := mul_le_mul_of_nonneg_right
        (hball (H j) hrδ hr1) (by positivity)
      _ = _ := by field_simp [hpos.ne']; ring
  calc
    _ = ∑ i,w i*(max δ (d i))⁻¹ := by simp only [div_eq_mul_inv,δ]
    _ ≤ ∑ i,w i*(1+∑ j∈Finset.range (N+1),if d i≤H j then 2/H j else 0) :=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hstep i) (hw i)
    _ = 1+∑ j∈Finset.range (N+1),∑ i,w i*(if d i≤H j then 2/H j else 0) := by
      simp_rw [mul_add,mul_one,Finset.mul_sum]
      rw [Finset.sum_add_distrib,ht]
      congr 1
      exact Finset.sum_comm
    _ ≤ 1+∑ j∈Finset.range (N+1),2*K*H j := add_le_add_left (Finset.sum_le_sum hsumJ) _
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      have hh : ∑ j∈Finset.range (N+1),H j≤2 := by
        unfold H renDepthRadius
        simpa [div_eq_mul_inv] using sum_geometric_two_le (N+1)
      linarith [mul_le_mul_of_nonneg_left hh (show 0≤2*K by positivity)]

end
end Falconer
