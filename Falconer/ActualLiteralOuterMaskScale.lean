import Falconer.ActualOuterPhysicalEndpointMask
import Falconer.ActualDescriptorSymbolBudget
import Falconer.ActualBModelScalePacket
import Falconer.ActualNamedDescentFrames
open Set MeasureTheory
namespace Falconer
noncomputable section
/-- The concrete outer descriptor list pays the same common B/A mask
budget, with one extra original [0,c] mask included in the count. -/
theorem actualLiteralOuter_mask_scale
    {E : Type} [NormedAddCommGroup E] {d : ℕ}
    (Tests : FullAnchorTests (SuffixAnchorIndex d) E)
    (A:ℕ→ℝ) (q N c s L:ℕ) (hq:0<q) (hN:0<N)
    (hc:c≤N) (hc4:4*c≤N) (hL:N-c≤2*L)
    {r₀ Cmask : ℝ} (hr:0<r₀) (hr₁:r₀≤1/2) (hC:0≤Cmask)
    (hrad:∀ j,Tests.radius j=suffixProjectionRadius ((2:ℝ)^N) ((s:ℝ)/N) r₀ j)
    (hpay:(((N+1)*((N+1)*2)+1:ℕ):ℝ)*Cmask≤r₀*(2:ℝ)^s) :
    let S := outerMaskDescriptors A q N c
    let R := (2:ℝ)^N
    let σ := (s:ℝ)/N
    let Dscale := r₀⁻¹*directionTestScale R σ L
    1≤Dscale ∧ (∀ D∈S,∀ k:List (Fin d→Bool),
      Tests.radius (D,k)≤1/2 ∧ (Tests.radius (D,k))⁻¹≤Dscale) ∧
    max 1 (S.card:ℝ)*Cmask*Dscale≤rejectionSymbolBudget ((2:ℝ)^s) ((2:ℝ)^L) := by
  dsimp only
  let S := outerMaskDescriptors A q N c
  have hR : 1≤(2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hσ : 0≤(s:ℝ)/N := by positivity
  have hL' : ∀ D∈S,D.2.1≤L := by
    intro D hD
    have HH := (outerMaskDescriptors_length A hq hc hc4 D hD).2
    omega
  have hcard : (S.card:ℝ)≤(((N+1)*((N+1)*2)+1:ℕ):ℝ) := by
    exact_mod_cast outerMaskDescriptors_card A q N c
  have hcard' : max 1 (S.card:ℝ)≤(((N+1)*((N+1)*2)+1:ℕ):ℝ) :=
    max_le (by push_cast; nlinarith only [show (0:ℝ)≤N by positivity, sq_nonneg (N:ℝ)]) hcard
  have hp : max 1 (S.card:ℝ)*Cmask≤r₀*((2:ℝ)^N)^((s:ℝ)/N) := by
    rw [actualDyadicSlack_eq N s hN]
    exact (mul_le_mul_of_nonneg_right hcard' hC).trans hpay
  have HH := actualDescriptor_symbol_budget Tests S L hR hσ hr hr₁ hC hrad hL' hp
  dsimp only at HH
  rw [actualDyadicSlack_eq N s hN] at HH
  exact HH
/-- Rounded outer geometry lengths fit both actual A and B numeric
packets. This requires the physical cutoff in the first quarter,
not any independent profile regularity. -/
theorem actualLiteralOuter_lengths (N c s : ℕ) (hc:4*c≤N) (hs:20*s≤N) :
    let L := (N-c+1)/2
    c≤N ∧ N-c≤2*L ∧ 2*L≤N-c+1 ∧
    10*s≤N-c ∧ c≤N-c+2*s ∧ L≤N-c+2*s ∧
    (0<s→2*L≤N+2*s) := by
  dsimp only
  omega
/-- The inherited starting list is shorter than the outer list in the
same actual derivative scale. Hence the starting pair admissibility
uses the original common W, not an independent normalizer. -/
theorem actualLiteralOuter_active_scale_le (A : ℕ→ℝ) (q N c L : ℕ)
    (hq:0<q) (hc:c≤N) (hc4:4*c≤N) (hL:N-c≤2*L)
    (R σ r₀:ℝ) (hR:0≤R) (hr:0<r₀) :
    r₀⁻¹*directionTestScale R σ (actualDescentActiveLength A q N c N c)≤
    r₀⁻¹*directionTestScale R σ L := by
  have hLen : actualDescentActiveLength A q N c N c≤L := by
    unfold actualDescentActiveLength
    apply Finset.sup_le
    intro D hD
    have hm : D∈outerMaskDescriptors A q N c :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mp hD).1
    have hh := (outerMaskDescriptors_length A hq hc hc4 D hm).2
    omega
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
  unfold directionTestScale
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hLen)) (by positivity))
end
end Falconer
