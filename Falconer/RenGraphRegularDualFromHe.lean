import Falconer.RenGraphIntermediateFromHe
import Falconer.RenRegularDualFromIntermediate

namespace Falconer
noncomputable section
open Classical Finset Set
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual regular Ren dual incidence gain assuming only the
independent real He fat-interval theorem. The entire
intermediate/strong slicing chain, original quasi-product reduction,
and regular normalized power payments are derived in Lean. The
general nonregular multiscale induction is separate. -/
theorem renGraph_regular_dual_gain_from_He
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+2≤d)
    (B C q t κ β : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hq : 0<q) (hqt : q<t) (hqk : q<(k:ℝ)+1) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hβ1 : renRegularFixedKappa k β≤1)
    (hHe : renRealHeFatInterval ((t-q)/2)) :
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
      δ^(-2*q-σ)≤(T.card:ℝ) := by
  let Bmax := renRegularFixedBound d B C
  let κ' := renRegularFixedKappa k β
  have hd : 0<d := by omega
  have hBmax : 1≤Bmax := by
    unfold Bmax renRegularFixedBound
    exact (by linarith [show (1:ℝ)≤d by exact_mod_cast hd] : 1≤B+d).trans (le_max_left _ _)
  have hκ' : 0<κ' := by unfold κ' renRegularFixedKappa; positivity
  obtain ⟨ε,hε,hεq,N,hWeak⟩ := renGraph_intermediate_from_He b k hd hk q (t-q) κ' Bmax (4*Bmax+C+2)
    hq hqk (sub_pos.mpr hqt) hκ' hβ1 hBmax (by linarith) hHe
  let η := ε/48
  have hη : 0<η := by positivity
  have hηq : 2*η≤q := by dsimp [η]; linarith
  apply renGraph_regular_dual_gain_from_intermediate b k (by omega) B C q t κ β η hB hC hq.le hqt ht hβ hβt hβκ hη hηq
  refine ⟨N,?_⟩
  intro n hn
  have hEq : 48*η=ε := by unfold η; ring
  have hEq' : -48*η= -ε := by linarith
  simpa only [hEq,hEq',show -2*q+48*η= -2*q+ε by linarith,
    show -q-48*η= -q-ε by linarith] using hWeak n hn

/-- Actual regular Ren dual incidence gain assuming only the
independent real Bourgain–Gamburd small-segment theorem. The entire
intermediate/strong slicing chain, original quasi-product reduction,
and regular normalized power payments are derived in Lean. The
general nonregular multiscale induction is separate. -/
theorem renGraph_regular_dual_gain_from_BG
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+2≤d)
    (B C q t κ β : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hq : 0<q) (hqt : q<t) (hqk : q<(k:ℝ)+1) (ht : t≤(d-1:ℕ))
    (hβ : 0<β) (hβt : β≤t-(k:ℝ)) (hβκ : β≤κ)
    (hβ1 : renRegularFixedKappa k β≤1)
    (hBG : renRealBGSmallSegment (((t-q)/2)/2)) :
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
      δ^(-2*q-σ)≤(T.card:ℝ) := by
  exact renGraph_regular_dual_gain_from_He b k hk B C q t κ β hB hC hq hqt hqk ht hβ hβt hβκ hβ1
    (renRealHeFatInterval_of_BG (by linarith) hBG)

end
end Falconer
