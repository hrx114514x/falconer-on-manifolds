import Falconer.PlateExpActualPatch
open Set Filter
open scoped ContDiff Topology
namespace Falconer
noncomputable section
/-- The actual rank-k compact exponential patch is a literal
Euclidean k-dimensional compact smooth chart image. The parameter is
the genuine plane's orthonormal coordinate equivalence; the compact
preimage of the patch is not replaced by an artificial law. -/
theorem plateExpRankFamily_euclidean_patch
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (Exp Log : E×E→E) (S T : Set (E×E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hl : ∀ z∈S,(z.1,Exp z)∈T ∧ Log (z.1,Exp z)=z.2)
    {k : ℕ} {A : Set E} (hA : A∈plateExpRankFamily Exp S k) :
    ∃ φ : EuclideanSpace ℝ (Fin k)→E, ∃ Q L : Set (EuclideanSpace ℝ (Fin k)),
      IsOpen Q ∧ ContDiffOn ℝ ∞ φ Q ∧ InjOn φ Q ∧
      (∀ v∈Q,Function.Injective (fderiv ℝ φ v)) ∧ IsCompact L ∧ L⊆Q ∧ A=φ '' L := by
  obtain ⟨x,H,K,hH,hK,hsub,rfl⟩ := hA
  let e : EuclideanSpace ℝ (Fin k)≃ₗᵢ[ℝ] H :=
    ((stdOrthonormalBasis ℝ H).reindex (finCongr hH)).repr.symm
  let U : Set H := {v | (x,(v:E))∈S}
  let ψ := fun v : H=>Exp (x,(v:E))
  obtain ⟨hU,hψ,hiψ,hleft,hcont,hRank⟩ :=
    plateExpRank_actual_parameterization Exp Log S T hS hT hExp hLog hl x H
  let φ := ψ∘e
  let Q := e ⁻¹' U
  let L := e.symm '' (H.orthogonalProjection '' K)
  have hQ : IsOpen Q := hU.preimage e.continuous
  have hφ : ContDiffOn ℝ ∞ φ Q := hψ.comp e.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ h=>h)
  have hL : IsCompact L := (hK.image H.orthogonalProjection.continuous).image e.symm.continuous
  refine ⟨φ,Q,L,hQ,hφ,?_,?_,hL,?_,?_⟩
  · intro v hv w hw heq
    exact e.injective (hiψ hv hw heq)
  · intro v hv
    have hd := ((hψ.contDiffAt (hU.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.comp v
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [hd.fderiv]
    exact (hRank (e v) hv).1.comp e.injective
  · rintro v ⟨z,⟨y,hy,rfl⟩,rfl⟩
    change (x,((e (e.symm (H.orthogonalProjection y)):H):E))∈S
    rw [e.apply_symm_apply,(H.orthogonalProjection_eq_self_iff).mpr (hsub hy).2]
    exact (hsub hy).1
  · ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨e.symm (H.orthogonalProjection z),⟨H.orthogonalProjection z,⟨z,hz,rfl⟩,rfl⟩,?_⟩
      change Exp (x,((e (e.symm (H.orthogonalProjection z)):H):E))=Exp (x,z)
      rw [e.apply_symm_apply,(H.orthogonalProjection_eq_self_iff).mpr (hsub hz).2]
    · rintro ⟨v,⟨z,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      refine ⟨y,hy,?_⟩
      change Exp (x,y)=Exp (x,((e (e.symm (H.orthogonalProjection y)):H):E))
      rw [e.apply_symm_apply,(H.orthogonalProjection_eq_self_iff).mpr (hsub hy).2]
end
end Falconer
