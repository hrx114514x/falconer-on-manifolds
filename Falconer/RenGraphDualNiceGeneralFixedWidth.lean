import Falconer.RenGraphRelativeGeneralFixedWidth
import Falconer.RenBranchActiveLog
import Falconer.RenBranchFinalGainWidthUniform
import Falconer.RenGraphHalfScaleSaturation

set_option maxHeartbeats 1500000

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

/-- Full actual absolute dual Ren incidence inequality, with only the
geometry-uniform fixed-rectangle regular exponent family explicit.
Once that independent exponent-uniformity theorem is supplied, this
is the general original all-depth nice lower bound, not a half-scale
or regular-only assertion. -/
theorem renGraph_dual_nice_general_fixed_width_from_uniform
    (basis : OrthonormalBasis (Fin d) ℝ Euc) (k : ℕ) (hk : k+2 ≤ d)
    (q t κ : ℝ) (hq : 0 < q) (hqk : q < (k:ℝ)+1)
    (ht : max q (k:ℝ) < t) (htd : t ≤ d) (hκ : 0 < κ)
    (HUniform :
      let q₀ := max q (k:ℝ)
      let L := min (q₀+(t-q₀)/4) ((d:ℝ)-1)
      ∃ eHigh : ℝ,eHigh>0 ∧ ∀ B' C' : ℝ,0 ≤ B' → 0 ≤ C' →
        ∃ N₀ : ℕ,∀ s∈Icc L ((d:ℝ)-1),
          renGraphRegularRelative basis k B' C' q s κ eHigh N₀) :
    ∃ ε : ℝ,0 < ε ∧ ∀ B C : ℝ,0 ≤ B → 0 ≤ C → ∃ N₀ : ℕ,∀ N≥N₀,renGraphDualNiceLowerAt basis N (k+1) q t κ ε B C := by
  obtain ⟨εr,hεr,g,hg,T,Lc,hT,hRelativeAll⟩ :=
    renGraph_relative_general_fixed_width_from_uniform basis k hk q t κ hq hqk ht htd hκ HUniform
  obtain ⟨εa,hεa,hAbsoluteAll⟩ := renBranch_final_absolute_gain_width_uniform T Lc hT q g hq.le hg
  let ε := min εr εa
  have hε : 0 < ε := lt_min hεr hεa
  refine ⟨ε,hε,?_⟩
  intro B C hB hC
  obtain ⟨Cj,hCj,hLog⟩ := renGraph_initial_active_log_envelope d B C hB hC
  obtain ⟨Nr,hRelative⟩ := hRelativeAll B C Cj hB hC hCj
  let A := max 1 (2*(d:ℝ)*(C+1))
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨Na,hAbsolute⟩ := hAbsoluteAll A Cj hA hCj
  obtain ⟨Ng,hNg⟩ := Filter.eventually_atTop.mp ((renDepthRadius_rpow_tendsto_zero 1 (by norm_num)).eventually
    (gt_mem_nhds (show 0 < 1/A by positivity)))
  let N₀ := max (max Nr Na) Ng
  refine ⟨N₀,?_⟩
  intro N hN
  dsimp only [renGraphDualNiceLowerAt]
  intro o P S F D hP hD hbound hcanon hhit hPoint hPq hPκ
  let δ := renDepthRadius N
  let K := ((2:ℝ)^N)^ε
  let S' := P.biUnion F
  have hGeom : renGraphNiceGeometry basis δ B C o P S F D := ⟨hP,hD,hbound,hcanon,hhit⟩
  obtain ⟨hSsub,hGeom',hJbase⟩ := hLog N basis o P S F D hGeom
  have hpoint : renGraphPointProfile basis δ o P K t := hPoint
  have hplate : renGraphPlateProfile basis δ C P F D 1 K q := hPq
  have hplateM : renGraphPlateProfile basis δ C P F D (k+1) K κ := hPκ
  let J := Cj*(N+1:ℕ)
  have hJbound : J ≤ Cj*(N+1:ℕ) := le_rfl
  have hJ : (⟨0,N,0,P,S',F,D,B,C,1,K⟩ : RenBranchGraphState d).logBound J := hJbase
  have hJ1 : 1 ≤ J := hJ.1
  have hδ : 0 < δ := renDepthRadius_pos N
  have hδ1 : δ ≤ 1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hK : K=δ^(-ε) := by
    unfold K δ
    rw [renBranch_depth_negative_power,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  have hK1 : 1 ≤ K := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hε.le
  have hKr : K ≤ δ^(-εr) := hK.le.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left _ _)))
  have hKa : K ≤ δ^(-εa) := hK.le.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_right _ _)))
  have hNr : Nr ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNa : Na ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNG : Ng ≤ N := (le_max_right _ _).trans hN
  have hsmall : A*δ ≤ 1 := by
    have hh := hNg N hNG
    rw [Real.rpow_one] at hh
    simpa [mul_comm] using ((lt_div_iff₀ hApos).mp hh).le
  have hfloor := renGraph_degree_floor_normalized basis hδ B C K q hC hK1 hq.le o P S' F D hGeom' hplate hsmall
  have hratio := hRelative N hNr o P S' F D K K J hK1 hK1 hKr hKr hJbound hGeom' hpoint hplate hplateM hJ
  have hratio' : (2:ℝ)^((q+g)*(T*(N/T):ℕ)) ≤ (512*J^4)^Lc*16*J^2*((S'.card:ℝ)/D) := hratio.trans_eq (by ring)
  have habs := hAbsolute N hNa K J (D:ℝ) (S'.card:ℝ) hK1 hJ1
    (by exact_mod_cast hD) (Nat.cast_nonneg _) hKa hJbound hfloor hratio'
  have hpow : ((2:ℝ)^N)^(2*q+ε) ≤ ((2:ℝ)^N)^(2*q+εa) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (add_le_add_left (min_le_right _ _) _)
  exact hpow.trans (habs.trans (by exact_mod_cast Finset.card_le_card hSsub))

end
end Falconer
