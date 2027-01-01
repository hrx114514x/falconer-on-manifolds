import Falconer.ActualBCanonicalLiftCert

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d : ℕ}

/-- The exact original full grid parallel certificate required by
the canonical B theorem follows from the true anchored A lift.
The test family is the original fixed class and descriptor family,
with exactly the original full occupied p-prefix list. -/
theorem bCanonicalLiftProfile_full_original_cert {S : Set E}
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n aDepth g p : ℕ) (hgp : g≤p) (hp : p≤N)
    (s : Finset MaskDescriptor) (hs : (p,p-g,false)∈s) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0) (hL : ∀ t z, L (t,z)=t • e+T z)
    (hη : tsupport η⊆{q | 0<(L.symm q).1})
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ)
    (ex : E→H) (ξ : H) (amp : ℝ)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (parent : List (Fin d→Bool))
    (Ψ : ℝ×(E×E)→ℝ) (rad width : ℝ) (threshold : ℕ) (P : Set S)
    (hFactual : ∀ j : bCanonicalOccupiedPrefixes leaves p,
      F.good (n+1) ((p,p-g,false),j.val) =
        retainedPhysicalParallelGood Finset.univ Ψ a
          (fun j : bCanonicalOccupiedPrefixes leaves p => a⁻¹ • suffixPhysicalCentre b o (C.descend j.val))
          j rad width (threshold:ℝ≥0∞)) :
    ∀ i : bCanonicalParentPrefixes leaves aDepth p parent, ∀ q : DirectionSphere E,
      ∀ x∈bCanonicalCell b o C a P i.val,
      bCanonicalLiftProfile F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp q x≠0 →
      q∈retainedPhysicalParallelGood Finset.univ Ψ a
        (fun j : bCanonicalOccupiedPrefixes leaves p => a⁻¹ • suffixPhysicalCentre b o (C.descend j.val))
        (bCanonicalParentEmbedding leaves aDepth p parent i) rad width (threshold:ℝ≥0∞) := by
  intro i q x hx hnz
  obtain ⟨H,_⟩ := bCanonicalLiftProfile_original_test F N n g p hgp hp s hs w₀ b o C a Fcoord m
    η L e T he ho hL hη word W ex ξ amp i.val
    (bCanonicalParent_length leaves aDepth p hp parent i) P q x hx hnz
  exact (hFactual (bCanonicalParentEmbedding leaves aDepth p parent i)) ▸ H

/-- The same transported A profiles that occur in the named H,
including the fixed positive normalization used in B. -/
theorem bCanonicalLiftProfile_eq_graph_symbol {S : Set E}
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ)
    (ex : E→H) (ξ : H) (amp : ℝ) (q : DirectionSphere E) (x:S) :
    bCanonicalLiftProfile F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp q x =
      shellGraphCellSymbol S Fcoord
        (fun z=>amp⁻¹ • shellGraphCarrier ex ξ
          (shellActualSphereLift η L e T word
            (anchoredAngularSymbol (F.toBAnchor N) n s w₀
              (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) m) W) z) q x := rfl

end
end Falconer
