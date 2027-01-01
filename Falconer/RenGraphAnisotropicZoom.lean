import Falconer.RenGraphZoomGeometry

namespace Falconer
noncomputable section
open Classical
namespace RenGraphNetTube
variable {d : ℕ}

/-- Actual anisotropic straightening along the chosen coarse graph
tube. The longitudinal coordinate is unchanged; transverse residuals
from its axis are divided by the coarse mesh. -/
def anisotropicPoint (Δ : ℝ) (U : RenGraphNetTube d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i=U.chart then x i else (x i-U.sl Δ i*x U.chart-U.it Δ i)/Δ

/-- Integer tag of a fine original graph after anisotropic shear.
Dyadic scaling makes this exact, with no additional tube merging. -/
def anisotropicTag (N n : ℕ) (U T : RenGraphNetTube d) : RenGraphNetTube d :=
  ⟨T.chart,fun i=>T.slope i-(2^(N-n):ℤ)*U.slope i,
    fun i=>T.intercept i-(2^(N-n):ℤ)*U.intercept i⟩

theorem anisotropicTag_injective (N n : ℕ) (U : RenGraphNetTube d) :
    Function.Injective (anisotropicTag N n U) := by
  intro T S he
  have hc : T.chart=S.chart := by
    simpa [anisotropicTag] using congrArg RenGraphNetTube.chart he
  have hs : T.slope=S.slope := by
    funext i
    have hh := congrArg (fun z : RenGraphNetTube d=>z.slope i) he
    simpa [anisotropicTag] using hh
  have hi : T.intercept=S.intercept := by
    funext i
    have hh := congrArg (fun z : RenGraphNetTube d=>z.intercept i) he
    simpa [anisotropicTag] using hh
  cases T
  cases S
  simp_all

theorem anisotropicTag_canonical (N n : ℕ) (U T : RenGraphNetTube d)
    (hU : U.canonical) (hT : T.canonical) (hc : T.chart=U.chart) :
    (anisotropicTag N n U T).canonical := by
  obtain ⟨hUs,hUi⟩ := hU
  obtain ⟨hTs,hTi⟩ := hT
  have hs : U.slope T.chart=0 := hc.symm ▸ hUs
  have hi : U.intercept T.chart=0 := hc.symm ▸ hUi
  simp [anisotropicTag,canonical,hTs,hTi,hs,hi]

theorem renDepthRadius_int_multiplier (N n : ℕ) (hn : n≤N) :
    renDepthRadius (N-n)*((2^(N-n):ℤ):ℝ)=1 := by
  unfold renDepthRadius
  push_cast
  rw [←mul_pow]
  norm_num

theorem anisotropicTag_sl_exact (N n : ℕ) (hn : n≤N) (U T : RenGraphNetTube d)
    (hc : T.chart=U.chart) (i : Fin d) (hi : i≠T.chart) :
    (anisotropicTag N n U T).sl (renDepthRadius (N-n)) i=
      (T.sl (renDepthRadius N) i-U.sl (renDepthRadius n) i)/renDepthRadius n := by
  have hΔ := renDepthRadius_pos n
  have hη := renDepthRadius_int_multiplier N n hn
  have hu : i≠U.chart := by simpa [←hc] using hi
  simp only [anisotropicTag,sl,hi,hu,if_false,Int.cast_sub,Int.cast_mul]
  rw [mul_sub,←mul_assoc,hη,one_mul]
  rw [←renDepthRadius_ratio N n hn]
  field_simp [hΔ.ne']

theorem anisotropicTag_it_exact (N n : ℕ) (hn : n≤N) (U T : RenGraphNetTube d)
    (hc : T.chart=U.chart) (i : Fin d) (hi : i≠T.chart) :
    (anisotropicTag N n U T).it (renDepthRadius (N-n)) i=
      (T.it (renDepthRadius N) i-U.it (renDepthRadius n) i)/renDepthRadius n := by
  have hΔ := renDepthRadius_pos n
  have hη := renDepthRadius_int_multiplier N n hn
  have hu : i≠U.chart := by simpa [←hc] using hi
  simp only [anisotropicTag,it,hi,hu,if_false,Int.cast_sub,Int.cast_mul]
  rw [mul_sub,←mul_assoc,hη,one_mul]
  rw [←renDepthRadius_ratio N n hn]
  field_simp [hΔ.ne']

/-- Every original fine tube within chosen coarse parent has bounded
normalized slopes and intercepts after exact anisotropic rescaling. -/
theorem anisotropicTag_parent_bounds (N n : ℕ) (hn : n≤N)
    (U T : RenGraphNetTube d)
    (hparent : T.coarseTag (renDepthRadius N) (renDepthRadius n)=U) :
    (∀ i, |(anisotropicTag N n U T).sl (renDepthRadius (N-n)) i|≤1) ∧
    (∀ i, |(anisotropicTag N n U T).it (renDepthRadius (N-n)) i|≤1) := by
  have hc : T.chart=U.chart := by simpa [coarseTag] using congrArg RenGraphNetTube.chart hparent
  have hΔ := renDepthRadius_pos n
  constructor
  · intro i
    by_cases hi : i=T.chart
    · simp [anisotropicTag,sl,hi]
    rw [anisotropicTag_sl_exact N n hn U T hc i hi,abs_div,abs_of_pos hΔ]
    apply (div_le_iff₀ hΔ).mpr
    rw [one_mul]
    rw [←hparent]
    simpa [abs_sub_comm] using coarseTag_sl_error (δ:=renDepthRadius N) hΔ T i
  · intro i
    by_cases hi : i=T.chart
    · simp [anisotropicTag,it,hi]
    rw [anisotropicTag_it_exact N n hn U T hc i hi,abs_div,abs_of_pos hΔ]
    apply (div_le_iff₀ hΔ).mpr
    rw [one_mul]
    rw [←hparent]
    simpa [abs_sub_comm] using coarseTag_it_error (δ:=renDepthRadius N) hΔ T i

/-- Every original fine incidence in the chosen coarse parent maps
to a genuine incidence at the new transverse mesh. No tube-label
deduplication is used in this anisotropic transformation. -/
theorem anisotropicTag_hit (N n : ℕ) (hn : n≤N)
    (U T : RenGraphNetTube d) (hc : T.chart=U.chart) (C : ℝ) (hC : 0≤C)
    (x : Fin d → ℝ)
    (hHit : T.hit (renDepthRadius N) (C*renDepthRadius N) x) :
    (anisotropicTag N n U T).hit (renDepthRadius (N-n)) (C*renDepthRadius (N-n))
      (anisotropicPoint (renDepthRadius n) U x) := by
  let Δ := renDepthRadius n
  let δ := renDepthRadius N
  let η := renDepthRadius (N-n)
  let y := anisotropicPoint Δ U x
  have hΔ := renDepthRadius_pos n
  have hη := renDepthRadius_pos (N-n)
  intro i
  by_cases hi : i=T.chart
  · simp [anisotropicTag,sl,it,hi,hC,hη.le]
    positivity
  have hu : i≠U.chart := by simpa [←hc] using hi
  have he : y i-((anisotropicTag N n U T).sl η i*y (anisotropicTag N n U T).chart+
      (anisotropicTag N n U T).it η i)=(x i-(T.sl δ i*x T.chart+T.it δ i))/Δ := by
    rw [anisotropicTag_sl_exact N n hn U T hc i hi,anisotropicTag_it_exact N n hn U T hc i hi]
    simp [y,anisotropicPoint,hu,anisotropicTag,hc]
    ring
  change |y i-((anisotropicTag N n U T).sl η i*y (anisotropicTag N n U T).chart+
    (anisotropicTag N n U T).it η i)|≤C*η
  rw [he,abs_div,abs_of_pos hΔ]
  rw [show η=δ/Δ from (renDepthRadius_ratio N n hn).symm]
  exact (div_le_div_of_nonneg_right (hHit i) hΔ.le).trans_eq (by ring)

end RenGraphNetTube
end
end Falconer
