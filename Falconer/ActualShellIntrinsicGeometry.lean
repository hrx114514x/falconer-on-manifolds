import Falconer.ActualShellCellBorel

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace BigOperators Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)]

/-- The intrinsic partition's actual chord and eikonal identities
imply exactly the local ratio and endpoint phase used by the uniform
physical shell theorem. -/
theorem shellCell_intrinsic_geometry {N : ℕ}
    (p : ℝ×ℝ×E×E) (ha : 0<p.1) (hb : 0<p.2.1)
    (D : E×E→ℝ) (Φ : E×E→ℝ) (Ψ : ℝ×(E×E)→ℝ)
    (χ hᵢ : Fin N→FixedFrameMorseParameter E→ℝ)
    (h : FixedFrameMorseParameter E→ℝ) (e : Fin N→E) (T : Fin N→V→ₗᵢ[ℝ] E)
    (he : ∀ i, ‖e i‖=1 ∧ ∀ x, ⟪e i,T i x⟫_ℝ=0)
    (B : Set E) (C : Set (FixedFrameMorseParameter E)) (O : Set E)
    (hSphere : ∀ w:E, ‖w‖=1 → w∈O)
    (hC : ∀ u∈B, ∀ v∈B, shellCellFrame p (u,v)∈C)
    (hSep : ∀ u∈B, ∀ v∈B, shellLocalDiff (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))≠0)
    (hcommon : ∀ i, ∀ q∈C, q∈tsupport (χ i) → hᵢ i q=h q)
    (hD : ∀ u∈B, ∀ v∈B, let q := shellCellFrame p (u,v); D (u,v)=q.1*|q.2.2.1| * h q)
    (hΦ : ∀ q∈C, q.1=p.1 → ∀ w∈O,
      Φ (w,q.1 • (q.2.1+q.2.2.1 • q.2.2.2))-Φ (w,q.1 • q.2.1) =
        (q.1*q.2.2.1)*zoomInversePhase Ψ q w) :
    (∀ i, ∀ u∈B, ∀ v∈B, shellCellFrame p (u,v)∈tsupport (χ i) →
      D (u,v)=(p.1*p.2.1)*shellDistanceRatio (hᵢ i) (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))) ∧
    (∀ i, ∀ u∈B, ∀ v∈B, ∀ θ : V,
      let q := shellCellFrame p (u,v)
      Φ (gnomonicChart (e i) (T i) θ,p.1 • (p.2.2.1+p.2.1 • (p.2.2.2+v))) -
        Φ (gnomonicChart (e i) (T i) θ,p.1 • (p.2.2.1+p.2.1 • u)) =
        (q.1*q.2.2.1)*zoomInversePhase Ψ q (gnomonicChart (e i) (T i) θ)) := by
  constructor
  · intro i u hu v hv hactive
    have heq := hD u hu v hv
    dsimp only at heq
    rw [← hcommon i _ (hC u hu v hv) hactive] at heq
    let r := shellPairInput p (shellEmbedLeft u+shellEmbedRight v)
    have h1 : r.1=p.1 := by rw [show r = _ from shellPairInput_embedding p u v]
    have h2 : r.2.1=p.2.1 := by rw [show r = _ from shellPairInput_embedding p u v]
    have hnorm : 0<‖shellLocalDiff r‖ := norm_pos_iff.mpr (hSep u hu v hv)
    change D (u,v)=r.1*|r.2.1*‖shellLocalDiff r‖| * hᵢ i (shellRescaledFrame r) at heq
    rw [heq,h1,h2,abs_of_pos (mul_pos hb hnorm),shellDistanceRatio]
    ring
  · intro i u hu v hv θ
    dsimp only
    have h1 : (shellCellFrame p (u,v)).1=p.1 := by unfold shellCellFrame; rw [shellPairInput_embedding]; rfl
    have h := hΦ _ (hC u hu v hv) h1 _ (hSphere _ (norm_gnomonicChart (e i) (T i) (he i).1 (he i).2 θ))
    have Hend := shellAngularPair_physical_endpoints (p,θ) u v (hSep u hu v hv)
    dsimp only at Hend
    exact (by rw [← Hend.1,← Hend.2]; exact h)

end
end Falconer
