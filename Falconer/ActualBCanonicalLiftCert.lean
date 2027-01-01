import Falconer.ActualBCanonicalAnchor
import Falconer.ActualBCanonicalOccupied
import Falconer.ActualBCanonicalGridAssembly
import Falconer.ActualShellGraphCarrierJets

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {d : ℕ}

/-- The exact lifted, carrier-modulated endpoint symbol used in A
and transported to B's original normalized coordinate. Its anchors
are determined by the actual physical finest dyadic leaf. -/
def bCanonicalLiftProfile {S : Set E}
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ)
    (ex : E→H) (ξ : H) (amp : ℝ) : E→S→ℂ :=
  fun q x => amp⁻¹ • shellGraphCarrier ex ξ
    (shellActualSphereLift η L e T word
      (anchoredAngularSymbol (F.toBAnchor N) n s w₀
        (fun D u => bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) m) W)
    (Fcoord.symm x,q)

/-- At each true occupied depth-p child the profile is certified by
the full original parallel test, at the child's own anchor and
the same parameter. This is the required nonzero-symbol witness for
B's auxiliary plateau construction; it is not a new averaged test. -/
theorem bCanonicalLiftProfile_original_test {S : Set E}
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n g p : ℕ) (hgp : g≤p) (hp : p≤N)
    (s : Finset MaskDescriptor) (hs : (p,p-g,false)∈s) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0) (hL : ∀ t z, L (t,z)=t • e+T z)
    (hη : tsupport η⊆{q | 0<(L.symm q).1})
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ)
    (ex : E→H) (ξ : H) (amp : ℝ)
    (path : List (Fin d→Bool)) (hlen : path.length=p)
    (P : Set S) (q : DirectionSphere E) (x : S)
    (hx : x∈bCanonicalCell b o C a P path)
    (hnz : bCanonicalLiftProfile F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp q x≠0) :
    q∈F.good (n+1) ((p,p-g,false),path) ∧ -q∈F.good (n+1) ((p,p-g,false),path) := by
  let u := Fcoord.symm (x:E)
  let anc := fun D z => bCanonicalAmbientAnchor b o C N D (a • Fcoord z)
  let sym := anchoredAngularSymbol (F.toBAnchor N) n s w₀ anc m
  let lift := shellActualSphereLift η L e T word sym W
  have hLift : lift (u,q)≠0 := by
    intro hz
    apply hnz
    change amp⁻¹ • shellGraphCarrier ex ξ lift (u,q)=0
    simp [shellGraphCarrier,hz]
  have H := anchoredAngularSymbol_lift_test (F.toBAnchor N) n s w₀ q anc m u
    η L e T he ho hL hη word W hLift (p,p-g,false) hs
  have heq : (anc (p,p-g,false) u).val=path := by
    change (bCanonicalAmbientAnchor b o C N (p,p-g,false) (a • Fcoord u)).val=_
    rw [show Fcoord u=(x:E) from Fcoord.apply_symm_apply x,
      bCanonicalAmbientAnchor_at_child b o C N p hp path hlen (p,p-g,false) le_rfl hx.2,
      List.take_of_length_le (by rw [hlen])]
  change q∈F.good (n+1) ((p,p-g,false),(anc (p,p-g,false) u).val) ∧
    -q∈F.good (n+1) ((p,p-g,false),(anc (p,p-g,false) u).val) at H
  simpa [heq] using H

end
end Falconer
