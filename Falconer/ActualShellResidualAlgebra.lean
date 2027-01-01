import Falconer.AngularAmplitudeProduct

open Set
open scoped ContDiff BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient jets of the actual pair symbol are paid once, with the
same derivative scale and just a fixed binomial constant. -/
theorem shellStationarySymbol_product_jets
    (a b : E→ℂ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (N : ℕ) {A B W : ℝ} (hA : 0≤A) (hB : 0≤B) (hW : 1≤W)
    (x : E)
    (hj₁ : ∀ k≤N, ‖iteratedFDeriv ℝ k a x‖≤A*W^k)
    (hj₂ : ∀ k≤N, ‖iteratedFDeriv ℝ k b x‖≤B*W^k) :
    ∀ k≤N, ‖iteratedFDeriv ℝ k (fun w => a w*star (b w)) x‖≤((2:ℝ)^N*A*B)*W^k := by
  intro k hk
  have hb' : ContDiff ℝ ∞ (fun w => star (b w)) := (Complex.conjCLE : ℂ→L[ℝ] ℂ).contDiff.comp hb
  have hp := norm_iteratedFDeriv_mul_le ha hb' x (n:=k) (WithTop.coe_le_coe.mpr le_top)
  refine hp.trans ?_
  calc
    _ ≤ ∑ i∈Finset.range (k+1), (k.choose i:ℝ)*(A*W^i)*(B*W^(k-i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i≤k := by have := Finset.mem_range.mp hi; omega
      have hconj : ‖iteratedFDeriv ℝ (k-i) (fun w => star (b w)) x‖ = ‖iteratedFDeriv ℝ (k-i) b x‖ :=
        Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left hb.contDiffAt (WithTop.coe_le_coe.mpr le_top)
      rw [hconj]
      gcongr
      · exact hj₁ i (hi'.trans hk)
      · exact hj₂ (k-i) ((Nat.sub_le _ _).trans hk)
    _ = (∑ i∈Finset.range (k+1), (k.choose i:ℝ))*(A*B*W^k) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i≤k := by have := Finset.mem_range.mp hi; omega
      have H : W^i*W^(k-i)=W^k := by rw [←pow_add,Nat.add_sub_of_le hi']
      calc
        _ = (k.choose i:ℝ)*A*B*(W^i*W^(k-i)) := by ring
        _ = _ := by rw [H]; ring
    _ = ((2:ℝ)^k)*(A*B*W^k) := by
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk
      calc
        _ ≤ (2:ℝ)^N*(A*B*W^k) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

/-- A single contraction budget controls both the actual positive
distance inverse remainder and every normalized parent-cell word. -/
theorem shellActual_inverse_contraction {P V W d₀ q r D : ℝ}
    (hP : 0<P) (hV : 0<V) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
    (hq : 0≤q) (hq₁ : q≤1)
    (hr : V/2≤r) (hD : d₀*P≤D)
    (hc : W^2/((V/2)*P*d₀)≤q) :
    W^2/(r*D)≤q ∧ W^2/((V/2)*P)≤1 := by
  have hr₀ : 0<r := (by positivity : 0<V/2).trans_le hr
  have hD₀ : 0<D := (mul_pos hd₀ hP).trans_le hD
  have hbase : 0<(V/2)*P := by positivity
  have hsmall := (div_le_iff₀ (mul_pos hbase hd₀)).mp hc
  constructor
  · apply (div_le_iff₀ (mul_pos hr₀ hD₀)).mpr
    refine hsmall.trans ?_
    apply mul_le_mul_of_nonneg_left _ hq
    calc
      _ = V/2*(d₀*P) := by ring
      _ ≤ r*D := mul_le_mul hr hD (by positivity) hr₀.le
  · apply (div_le_iff₀ hbase).mpr
    refine hsmall.trans ?_
    calc
      _ ≤ 1*((V/2)*P*d₀) := mul_le_mul_of_nonneg_right hq₁ (by positivity)
      _ ≤ 1*((V/2)*P) := by rw [one_mul,one_mul]; exact mul_le_of_le_one_right hbase.le hd₁

end
end Falconer
