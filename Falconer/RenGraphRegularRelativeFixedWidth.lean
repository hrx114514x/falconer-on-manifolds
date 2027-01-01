import Falconer.RenStrongAffineFixedWidth
import Falconer.RenOSWScalarUnconditional
import Falconer.RenGraphRegularRelativeFixedWidthFromStrong

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The relative form of the actual regular improvement is exactly
the factor needed for the general multiscale multiplication. -/
theorem renGraph_regular_dual_relative_fixed_width
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+2≤d)
    (q t κ β : ℝ)
    (hq : 0<q) (hqt : q<t) (hqk : q<(k:ℝ)+1) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hβ1 : renRegularFixedKappa k β≤1) :
    ∃ ε : ℝ, ε>0 ∧ ∀ B C : ℝ,0≤B → 0≤C → ∃ N : ℕ,∀ n≥N,
      ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
      (Kp Kr Kt KtM : ℝ),
      let δ := renDepthRadius n
      1≤Kp → 1≤Kr → 1≤Kt → 1≤KtM →
      Kp≤δ^(-ε) → Kr≤δ^(-ε) → Kt≤δ^(-ε) → KtM≤δ^(-ε) →
      renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D →
      renGraphPointProfile b (renDepthRadius (2*n)) o P Kp t →
      ((P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) δ)).card:ℝ)≤Kr*δ^(-t) →
      renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q →
      renGraphPlateProfile b (renDepthRadius (2*n)) C P F D (k+1) KtM κ →
      (D:ℝ)*δ^(-2*q-ε)<(T.card:ℝ) := by
  let κ' := renRegularFixedKappa k β
  have hd : 0<d := by omega
  have hκ' : 0<κ' := by unfold κ' renRegularFixedKappa; positivity
  obtain ⟨η,hη,hηq,HStrong⟩ := renGraph_strong_fixed_width_from_He b k hd hk q (t-q) κ'
    hq hqk (sub_pos.mpr hqt) hκ' hβ1 (renRealHeFatInterval_unconditional (by linarith))
  apply renGraph_regular_dual_relative_fixed_width_from_strong b k (by omega) q t κ β η
    hq.le hqt ht hβ hβt hβκ hη hηq
  intro B C hB hC
  let Bmax := renRegularFixedBound d B C
  have hBmax : 1≤Bmax := by
    unfold Bmax renRegularFixedBound
    exact (by linarith [show (1:ℝ)≤d by exact_mod_cast hd] : 1≤B+d).trans (le_max_left _ _)
  exact HStrong Bmax (4*Bmax+C+2) hBmax (by linarith)

end
end Falconer
