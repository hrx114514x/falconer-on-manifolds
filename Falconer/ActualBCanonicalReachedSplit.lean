import Falconer.ActualBCanonicalLiftCert
import Falconer.ActualShellReachedSplit
open Set MeasureTheory Metric Filter
open scoped ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d : ℕ}
/-- Exact original reached-mask angular coefficient in a true physical
canonical child. The fixed anchor can be obtained from any point of
the child; the same original full tests occur. -/
def bCanonicalReachedCoeff (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (r : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (z₀ : E) : E→ℂ :=
  fun q=>((∏ D∈r,(F.toBAnchor N).mask n (D,bCanonicalAmbientAnchor b o C N D z₀) w₀ q : ℝ):ℂ)

theorem bCanonicalReachedCoeff_smooth (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (r : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (z₀ : E) :
    ContDiff ℝ ∞ (bCanonicalReachedCoeff F N n r w₀ b o C z₀) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_prod
    (fun D _=>(F.toBAnchor N).mask_smooth n (D,bCanonicalAmbientAnchor b o C N D z₀) w₀))

/-- Canonical original child decomposition of the entire normalized
lifted A symbol with its actual conjugated spatial carrier. Every
reached angular factor has a fixed original anchor, hence it can be
removed from the child endpoint transform after normalized Leibniz
splitting. The remaining masks, carrier and amplitude are identical. -/
theorem bCanonicalCarrier_reached_split
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n p : ℕ) (hp : p≤N) (s r : Finset MaskDescriptor) (hrs : r⊆s)
    (hr : ∀ D∈r,D.1≤p) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) {W : ℝ} (hW : 0<W)
    (ex : E→H) (ξ : H) (amp : ℝ)
    (path : List (Fin d→Bool)) (hlen : path.length=p)
    (z₀ : E) (hz₀ : z₀∈suffixPhysicalCube b o (C.descend path))
    (x : E) (hx : a • Fcoord x∈suffixPhysicalCube b o (C.descend path)) (q : E) :
    let anchor := fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)
    let c := bCanonicalReachedCoeff F N n r w₀ b o C z₀
    amp⁻¹ • shellGraphCarrier ex ξ
      (shellActualSphereLift η L e T word (anchoredAngularSymbol (F.toBAnchor N) n s w₀ anchor m) W) (x,q) =
      ∑ i : Fin (endpointWordSplits word).length,
        star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits word)[i]).1
          (fun v=>c (gnomonicChart e T v)) W (shellAxialInverse L q)) *
        (amp⁻¹ • shellGraphCarrier ex ξ
          (shellActualSphereLift η L e T ((endpointWordSplits word)[i]).2
            (anchoredAngularSymbol (F.toBAnchor N) n (s\r) w₀ anchor m) W) (x,q)) := by
  classical
  dsimp only
  let anchor := fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)
  let c := bCanonicalReachedCoeff F N n r w₀ b o C z₀
  let b₀ := anchoredAngularSymbol (F.toBAnchor N) n (s\r) w₀ anchor m
  let b₁ := anchoredAngularSymbol (F.toBAnchor N) n s w₀ anchor m
  have hfactor : ∀ v,b₁ (x,v)=c v*b₀ (x,v) := by
    exact anchoredAngularSymbol_reached_factor (F.toBAnchor N) n s r hrs w₀ anchor m
      {u | a • Fcoord u∈suffixPhysicalCube b o (C.descend path)}
      (fun D=>bCanonicalAmbientAnchor b o C N D z₀)
      (fun D hD u hu=>bCanonicalAmbientAnchor_child_const b o C N p hp path hlen D (hr D hD) hu hz₀)
      x hx
  have hsplit := shellActualSphereLift_reached_split η L e T word b₁ b₀ c x q hfactor
    (bCanonicalReachedCoeff_smooth F N n r w₀ b o C z₀)
    (anchoredAngularSymbol_smooth (F.toBAnchor N) n (s\r) w₀ anchor m x) hW
  change amp⁻¹ • shellGraphCarrier ex ξ (shellActualSphereLift η L e T word b₁ W) (x,q)=_
  unfold shellGraphCarrier
  rw [hsplit,Finset.mul_sum,star_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [star_mul,Complex.real_smul]
  ring
end
end Falconer
