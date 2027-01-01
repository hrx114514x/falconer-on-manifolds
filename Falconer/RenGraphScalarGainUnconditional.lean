import Falconer.RenGraphRegularRelativeUniform
import Falconer.RenOSWScalarUnconditional
import Falconer.RenGraphRegularDualFromHe
import Falconer.RenGraphRegularDualRelativeFromHe
import Falconer.RenStrongAffineFromHe

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual original finite strong slicing improvement, without a
remaining scalar ring-generation assumption. -/
theorem renGraph_strong_unconditional
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hd : 0<d) (hk : k+2≤d)
    (q τ κ B Bt : ℝ) (hq : 0<q) (hqk : q<(k:ℝ)+1)
    (hτ : 0<τ) (hκ : 0<κ) (hκ1 : κ≤1) (hB : 1≤B) (hBt : 0≤Bt) :
    ∃ η : ℝ,0<η ∧ 2*η≤q ∧ ∃ N : ℕ,∀ n≥N,
      let δ := renDepthRadius n
      renGraphStrongAffineSliceAt b δ k τ κ B Bt δ (δ^(-η)) (δ^(-3*η))
        (δ^(-2*q+12*η)) (δ^(12*η)) (δ^(-q-12*η)) (δ^(12*η)) :=
  renGraph_strong_from_He b k hd hk q τ κ B Bt hq hqk hτ hκ hκ1 hB hBt
    (renRealHeFatInterval_unconditional (by positivity))

theorem renGraph_regular_dual_relative_unconditional
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+2≤d)
    (B C q t κ β : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hq : 0<q) (hqt : q<t) (hqk : q<(k:ℝ)+1) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hβ1 : renRegularFixedKappa k β≤1) :
    ∃ ε : ℝ, ε>0 ∧ ∃ N : ℕ,∀ n≥N,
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
      (D:ℝ)*δ^(-2*q-ε)<(T.card:ℝ) :=
  renGraph_regular_dual_relative_from_He b k hk B C q t κ β hB hC hq hqt hqk ht hβ hβt hβκ hβ1
    (renRealHeFatInterval_unconditional (by linarith))

theorem renGraph_regular_dual_gain_unconditional
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+2≤d)
    (B C q t κ β : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hq : 0<q) (hqt : q<t) (hqk : q<(k:ℝ)+1) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hβ1 : renRegularFixedKappa k β≤1) :
    ∃ σ : ℝ,σ>0 ∧ ∃ N : ℕ,∀ n≥N,
      ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ),
      let δ := renDepthRadius (2*n)
      let Δ := renDepthRadius n
      let K := δ^(-σ)
      renGraphNiceGeometry b δ B C o P T F D →
      renGraphPointProfile b δ o P K t →
      ((P.image (RenGraphNetTube.coarsePoint o δ Δ)).card:ℝ)≤K*Δ^(-t) →
      renGraphPlateProfile b δ C P F D 1 K q →
      renGraphPlateProfile b δ C P F D (k+1) K κ →
      δ^(-2*q-σ)≤(T.card:ℝ) :=
  renGraph_regular_dual_gain_from_He b k hk B C q t κ β hB hC hq hqt hqk ht hβ hβt hβκ hβ1
    (renRealHeFatInterval_unconditional (by linarith))

/-- Uniform actual regular relative gain across all slopes of a fixed
compact range, now with the scalar interval theorem discharged. -/
theorem renGraph_regular_relative_uniform_unconditional
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+2 ≤ d)
    (B C q κ β L U : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hq : 0<q)
    (hqk : q<(k:ℝ)+1) (hL : q<L) (hLU : L ≤ U) (hU : U ≤ (d-1:ℕ))
    (hβ : 0<β) (hβL : β ≤ L-(k:ℝ)) (hβκ : β ≤ κ)
    (hβ1 : renRegularFixedKappa k β ≤ 1) :
    ∃ e>0,∃ N,∀ t∈Icc L U,renGraphRegularRelative b k B C q t κ e N := by
  apply renGraphRegularRelative_uniform b k B C q κ L U hLU
  intro t ht
  have hqt : q<t := hL.trans_le ht.1
  have hβt : β ≤ t-(k:ℝ) := hβL.trans (sub_le_sub_right ht.1 _)
  exact renGraph_regular_dual_relative_from_He b k hk B C q t κ β hB hC hq hqt hqk
    (ht.2.trans hU) hβ hβt hβκ hβ1
    (renRealHeFatInterval_unconditional (by linarith))

end
end Falconer
