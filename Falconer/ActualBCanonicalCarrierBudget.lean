import Falconer.ActualBCanonicalLiftBudget
open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] {d : ℕ}
/-- The original normalized named A-carrier symbol before graph
transport. It is the same exact profile represented on all original
coordinates, not just the transported subtype. -/
def bCanonicalCarrier
    (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
    (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W : ℝ)
    (ex : E→H) (ξ : H) (amp : ℝ) : E×E→ℂ :=
  fun z=>amp⁻¹ • shellGraphCarrier ex ξ
    (shellActualSphereLift η L e T word
      (anchoredAngularSymbol (F.toBAnchor N) n s w₀
        (fun D u=>bCanonicalAmbientAnchor b o C N D (a • Fcoord u)) m) W) z
/-- Actual full unit-amplitude symbol and jet bounds in original
coordinates, with constants chosen independently of the class,
parent, descriptor count, radial scale and carrier modulation. -/
theorem bCanonicalCarrier_budget [Nontrivial E]
    (d' J mOrder : ℕ) [Fact (Module.finrank ℝ E=d'+1)]
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1}) :
    ∃ Cmask≥(1:ℝ), ∃ Camp≥(1:ℝ),
      ∀ (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
      (N n : ℕ) (s : Finset MaskDescriptor) (w₀ : DirectionSphere E)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
      (a : ℝ) (Fcoord : E≃ᵐ E) (m : E→ℂ)
      (hm : Measurable m) (hmB : ∀ x, ‖m x‖≤1)
      (hdesc : ∀ D∈s,D.1≤N)
      (word : List (Fin (Module.finrank ℝ V))) (hword : word.length ≤ mOrder)
      (W Dscale : ℝ) (hDscale : 1≤Dscale)
      (hW : (max 1 (s.card:ℝ))*Cmask*Dscale≤W) (hW₁ : 1≤W)
      (hr : ∀ D∈s, ∀ k : BCanonicalAnchor d N,
        F.radius (D,k.val)≤1/2 ∧ (F.radius (D,k.val))⁻¹≤Dscale)
      (ex : E→H) (hex : Measurable ex) (ξ : H) (amp : ℝ) (hamp : Camp≤amp),
        let f := bCanonicalCarrier F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp
        Measurable f ∧ (∀ x, ContDiff ℝ ∞ (fun q => f (x,q))) ∧
        (∀ x (q : DirectionSphere E), ‖f (x,q)‖≤1) ∧
        (∀ x (w:E), ‖w‖=1 → ∀ j≤J, ‖iteratedFDeriv ℝ j (fun q => f (x,q)) w‖≤W^j) := by
  obtain ⟨Cmask,hCmask,Camp,hCamp,H⟩ := bCanonicalLiftProfile_budget (E:=E) (H:=H) (d:=d)
    d' J mOrder η hη hηc L e T he ho hsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,?_⟩
  intro F N n s w₀ b o C a Fcoord m hm hmB hdesc word hword W Dscale hDscale hW hW₁ hr ex hex ξ amp hamp
  let lift := bCanonicalLiftProfile (S:=(univ:Set E)) F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp
  let f := bCanonicalCarrier F N n s w₀ b o C a Fcoord m η L e T word W ex ξ amp
  obtain ⟨hM,hS,hB,hJ⟩ := H (S:=(univ:Set E)) F N n s w₀ b o C a Fcoord m hm hmB hdesc word
    hword W Dscale hDscale hW hW₁ hr ex hex ξ amp hamp
  let z (x:E) : (univ:Set E) := ⟨Fcoord x,mem_univ _⟩
  have hEq (x q : E) : f (x,q)=lift q (z x) := by
    simp [f,lift,z,bCanonicalCarrier,bCanonicalLiftProfile]
  change Measurable f ∧ (∀ x, ContDiff ℝ ∞ (fun q=>f (x,q))) ∧
    (∀ x (q:DirectionSphere E), ‖f (x,q)‖≤1) ∧
    (∀ x (w:E), ‖w‖=1 → ∀ j≤J, ‖iteratedFDeriv ℝ j (fun q=>f (x,q)) w‖≤W^j)
  refine ⟨?_,?_,?_,?_⟩
  · have hh : f=(fun p:E×(univ:Set E)=>lift p.1 p.2) ∘ fun u:E×E=>(u.2,z u.1) := by
      funext u
      exact hEq u.1 u.2
    rw [hh]
    have hz : Measurable z := Fcoord.measurable.subtype_mk
    exact hM.comp (measurable_snd.prodMk (hz.comp measurable_fst))
  · intro x
    have eq : (fun q=>f (x,q))=fun q=>lift q (z x) := funext (hEq x)
    rw [eq]
    exact hS _
  · intro x q
    rw [hEq]
    exact hB q _
  · intro x w hw j hj
    have eq : (fun q=>f (x,q))=fun q=>lift q (z x) := funext (hEq x)
    rw [eq]
    exact hJ _ w hw j hj
end
end Falconer
