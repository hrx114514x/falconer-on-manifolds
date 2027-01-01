import Falconer.ActualAffineIntrinsicInversePartition
import Falconer.ActualShellWordEnvelope
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [HasContDiffBump V] [MeasurableSpace V] [BorelSpace V]
  [HasContDiffBump (FixedFrameMorseParameter E)]
  [HasContDiffBump (FixedFrameMorseParameter E × V)]

/-- A genuine inverse expansion recovering the nonzero constant
symbol at a positive distance parameter necessarily has at least
one actual finite word tag. This avoids any extra analytic
nonemptiness assumption in the high transition. -/
theorem actualShellWordTag_nonempty_of_inverse_approx
    (N j:ℕ) (Ψ:ℝ×(E×E)→ℝ) (e:Fin N→E) (T:Fin N→V→ₗᵢ[ℝ] E)
    (A:Fin N→FixedFrameMorseParameter E×V→ℝ)
    (S:Fin N→ℕ→Finset (ZoomInverseWord V))
    (g:Fin N→ℕ→ZoomInverseWord V→FixedFrameMorseParameter E→ℂ)
    (p:FixedFrameMorseParameter E) (D B:ℝ) (hD:0<D) (hB:0≤B)
    (hApprox:∀ freq:ℝ,0<freq→1/(freq*D)≤1→
      ‖(∑ i:Fin N,∑ t∈Finset.range (j+1),
        ((((freq*D)⁻¹:ℝ):ℂ)^t)*
          (zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) p (fun _=>1)
            (freq*(p.1*p.2.2.1)) t/zoomInverseG (Module.finrank ℝ V) (freq*D))) - 1‖
        ≤B*(1/(freq*D))^(j+1)) :
    Nonempty (ShellWordTag S (j+1)) := by
  classical
  by_contra h
  have hS (i:Fin N) (t:ℕ) (ht:t<j+1): S i t=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨w,hw⟩
    exact h ⟨⟨i,⟨t,ht⟩,⟨w,hw⟩,⟨0,by rw [endpointWordSplits_length]; positivity⟩⟩⟩
  let q := 1/(2*(B+1))
  let freq := (2*(B+1))/D
  have hq:0<q:=by dsimp [q];positivity
  have hq₁:q≤1:=by dsimp [q];apply (div_le_iff₀ (by positivity : 0<2*(B+1))).mpr;linarith
  have hf:0<freq:=by dsimp [freq]; positivity
  have hqEq:1/(freq*D)=q:=by dsimp [freq,q];rw [div_mul_cancel₀ _ hD.ne']
  have H:=hApprox freq hf (hqEq.symm ▸ hq₁)
  have hzero (i:Fin N) (t:ℕ) (ht:t∈Finset.range (j+1)) :
      zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) p (fun _=>1)
        (freq*(p.1*p.2.2.1)) t=0 := by
    simp [zoomInverseFixedIntegral,ambientWordApply,hS i t (Finset.mem_range.mp ht)]
  have sumz : (∑ i:Fin N,∑ t∈Finset.range (j+1),
        ((((freq*D)⁻¹:ℝ):ℂ)^t)*
          (zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) p (fun _=>1)
            (freq*(p.1*p.2.2.1)) t/zoomInverseG (Module.finrank ℝ V) (freq*D)))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro t ht
    simp [hzero i t ht]
  rw [sumz,hqEq] at H
  simp only [zero_sub,norm_neg,norm_one] at H
  have Hpow:q^(j+1)≤q:=by simpa using pow_le_pow_of_le_one hq.le hq₁ (show 1≤j+1 by omega)
  have H' := H.trans (mul_le_mul_of_nonneg_left Hpow hB)
  have Hlt:B*q<1:=by
    dsimp [q]
    rw [←mul_div_assoc,mul_one]
    apply (div_lt_iff₀ (by positivity : 0<2*(B+1))).mpr
    linarith
  exact (not_lt_of_ge H') Hlt
end
end Falconer
