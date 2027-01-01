import Falconer.ScaledChartJets
import Falconer.ActualShellSphereMask
import Falconer.ReciprocalIBPJets
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A smooth extension agreeing with the actual axial inverse on
the compact support of the angular cutoff. -/
theorem shellAxialInverse_compact_extension
    (η : E→ℝ) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (hη : tsupport η⊆{w | 0<(L.symm w).1}) :
    ∃ γ : E→V, ContDiff ℝ ∞ γ ∧ EqOn γ (shellAxialInverse L) (tsupport η) := by
  by_cases hn : (tsupport η).Nonempty
  · have hc : IsCompact (tsupport η) := hηc
    obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn hn L.symm.continuous.fst.continuousOn
    obtain ⟨g,hg,hge⟩ := exists_smooth_reciprocal_halfline ((L.symm w).1) (hη hw)
    let γ : E→V := fun v => g (L.symm v).1 • (L.symm v).2
    refine ⟨γ,(hg.comp L.symm.contDiff.fst).smul L.symm.contDiff.snd,?_⟩
    intro v hv
    change g (L.symm v).1 • (L.symm v).2 = (L.symm v).1⁻¹ • (L.symm v).2
    rw [(hge _ (hmin hv)).eq_of_nhds]
  · refine ⟨fun _ => 0,contDiff_const,?_⟩
    intro w hw
    exact (hn ⟨w,hw⟩).elim

/-- Fixed smooth cutoff and smooth chart preserve scaled derivatives
of arbitrary smooth outer profiles, uniformly even off the cutoff's
support. -/
theorem shell_compact_scaled_cutoff_comp_jets (η : E→ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (γ : E→V) (hγ : ContDiff ℝ ∞ γ) (N : ℕ) :
    ∃ C≥(0:ℝ), ∀ (f : V→ℂ), ContDiff ℝ ∞ f →
      ∀ {W B : ℝ}, 1≤W → 0≤B →
      (∀ y, ∀ i≤N, ‖iteratedFDeriv ℝ i f y‖≤B*W^i) →
      ∀ x, ∀ k≤N, ‖iteratedFDeriv ℝ k (fun z => η z • f (γ z)) x‖≤C*B*W^k := by
  classical
  have hK : IsCompact (tsupport η) := hηc
  choose A hA using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hγ.continuous_iteratedFDeriv (m:=i) (WithTop.coe_le_coe.mpr le_top)).continuousOn)
  choose Bη hBη using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hη.continuous_iteratedFDeriv (m:=i) (WithTop.coe_le_coe.mpr le_top)).continuousOn)
  let M := 1+∑ i∈Finset.range (N+1), max (A i) 0 + ∑ i∈Finset.range (N+1), max (Bη i) 0
  have hM : 1≤M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s:=Finset.range (N+1)) (f:=fun i => max (A i) 0) (fun _ _ => le_max_right _ _),
      Finset.sum_nonneg (s:=Finset.range (N+1)) (f:=fun i => max (Bη i) 0) (fun _ _ => le_max_right _ _)]
  have hAm i (hi : i≤N) : A i≤M := by
    have H := Finset.single_le_sum (s:=Finset.range (N+1)) (f:=fun i => max (A i) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    dsimp [M]
    linarith [le_max_left (A i) 0, Finset.sum_nonneg (s:=Finset.range (N+1)) (f:=fun i => max (Bη i) 0) (fun _ _ => le_max_right _ _)]
  have hBm i (hi : i≤N) : Bη i≤M := by
    have H := Finset.single_le_sum (s:=Finset.range (N+1)) (f:=fun i => max (Bη i) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    dsimp [M]
    linarith [le_max_left (Bη i) 0, Finset.sum_nonneg (s:=Finset.range (N+1)) (f:=fun i => max (A i) 0) (fun _ _ => le_max_right _ _)]
  let C₀ := ∑ i∈Finset.range (N+1), (i.factorial:ℝ)*M^i
  have hC₀ : 0≤C₀ := Finset.sum_nonneg (fun _ _ => by positivity)
  let C := ((2:ℝ)^N)*M*C₀
  refine ⟨C,by positivity,?_⟩
  intro f hf W B hW hB hj x k hk
  by_cases hx : x∈tsupport η
  · have hΓ (i : ℕ) (hi : i≤N) : ‖iteratedFDeriv ℝ i (f∘γ) x‖≤C₀*B*W^i := by
      have hW' : 0<W := by linarith
      have H := norm_iteratedFDeriv_scaled_comp_le hf hγ (δ:=W⁻¹) (inv_pos.mpr hW') ((inv_le_one₀ hW').mpr hW) x
        (n:=i) (by simpa only [inv_inv] using fun j hj' => hj _ j (hj'.trans hi))
        (M:=M) (fun t ht hti => (hA t x hx).trans ((hAm t (hti.trans hi)).trans (le_self_pow₀ hM (by omega))))
      rw [inv_inv,mul_pow] at H
      have hC : (i.factorial:ℝ)*M^i≤C₀ := Finset.single_le_sum
        (f:=fun i => (i.factorial:ℝ)*M^i) (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
      calc
        _ ≤ (i.factorial:ℝ)*B*(M^i*W^i) := H
        _ = ((i.factorial:ℝ)*M^i)*B*W^i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hB) (by positivity)
    refine (norm_iteratedFDeriv_smul_le hη (hf.comp hγ) x (n:=k) (WithTop.coe_le_coe.mpr le_top)).trans ?_
    calc
      _ ≤ ∑ i∈Finset.range (k+1), (k.choose i:ℝ)*M*(C₀*B*W^k) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i≤k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        refine mul_le_mul (mul_le_mul_of_nonneg_left ((hBη i x hx).trans (hBm i (hi'.trans hk))) (by positivity)) ?_
          (norm_nonneg _) (by positivity)
        exact (hΓ (k-i) (by omega)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hW (by omega)) (by positivity))
      _ = (2:ℝ)^k*M*C₀*B*W^k := by
        have hchoose : ∑ i∈Finset.range (k+1), (k.choose i:ℝ) = (2:ℝ)^k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [show (∑ i∈Finset.range (k+1), (k.choose i:ℝ)*M*(C₀*B*W^k)) =
          (∑ i∈Finset.range (k+1), (k.choose i:ℝ)) * (M*(C₀*B*W^k)) by
            conv_rhs => rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i hi; ring,hchoose]
        ring
      _ ≤ C*B*W^k := by
        dsimp [C]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk) (by positivity)) hC₀) hB) (by positivity)
  · have H : iteratedFDeriv ℝ k (fun z => η z • f (γ z)) x = 0 := by
      apply Classical.byContradiction
      intro hh
      have Hs : x∈tsupport (fun z => η z • f (γ z)) := support_iteratedFDeriv_subset (𝕜:=ℝ) k hh
      apply hx
      refine (closure_mono (show Function.support (fun z => η z • f (γ z)) ⊆ Function.support η from ?_)) Hs
      intro z hz hz0
      exact hz (by simp [hz0])
    rw [H,norm_zero]
    positivity
end
end Falconer
