import Falconer.ActualLiteralNamedNearReached
import Falconer.ActualBCanonicalReachedSplit

open Set MeasureTheory Metric
open scoped ENNReal BigOperators ContDiff ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d N : ℕ}

/-- High A produces an actual lifted derivative word, not merely
an undifferentiated mask times a spatial multiplier. Keep the
complete lifted data unchanged across an angular episode, except
the word may shrink by Leibniz splitting at a true child. -/
structure ActualLiteralLiftedEndpoint (E V : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] where
  cap : E→ℝ
  axial : (ℝ×V)≃L[ℝ] E
  pole : E
  tangent : V→ₗᵢ[ℝ] E
  word : List (Fin (Module.finrank ℝ V))
  scale : ℝ
  spatial : E→ℂ
  modulation : E→ℂ

def ActualLiteralLiftedEndpoint.symbol (ctx : ActualLiteralNamedContext E d N)
    (a₀ t₀ a i : ℕ) (L : ActualLiteralLiftedEndpoint E V) : E×E→ℂ :=
  fun z=>L.modulation z.1 * star (shellActualSphereLift L.cap L.axial L.pole L.tangent L.word
    (ctx.angularSymbol a₀ t₀ a i L.spatial) L.scale z)

/-- Thus the normalized high-A Fourier carrier is exactly a member
of this enlarged literal endpoint family (with a purely spatial
modulation and no angular-dependent coefficient disguised as one). -/
theorem actualLiteralLiftedEndpoint_high_eq
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i : ℕ)
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (W amp : ℝ) (m : E→ℂ) (ex : E→H) (ξ : H) :
    let b : ActualLiteralLiftedEndpoint E V :=
      ⟨η,L,e,T,word,W,m,fun x=>(amp:ℂ)⁻¹ * star (endpointChar ξ (ex x))⟩
    b.symbol ctx a₀ t₀ a i =
      fun z=>amp⁻¹ • shellGraphCarrier ex ξ
        (shellActualSphereLift η L e T word (ctx.angularSymbol a₀ t₀ a i m) W) z := by
  dsimp only
  funext z
  unfold ActualLiteralLiftedEndpoint.symbol shellGraphCarrier
  dsimp only
  simp only [star_mul,Complex.real_smul,Complex.ofReal_inv]
  ring

def ActualLiteralLiftedEndpoint.childWord (L : ActualLiteralLiftedEndpoint E V)
    (j : Fin (endpointWordSplits L.word).length) : ActualLiteralLiftedEndpoint E V :=
  {L with word := (endpointWordSplits L.word)[j].2}

/-- Exact near/direct reached splitting for the genuine high-A lifted
endpoint; only the reached coefficient depends on angle alone. -/
theorem ActualLiteralLiftedEndpoint.reached
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a b i : ℕ)
    (hab : a≤b) (hb : b≤N) (P : List (Fin d→Bool)) (hP : P.length=b)
    (L : ActualLiteralLiftedEndpoint E V) (hW : 0<L.scale) :
    let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
    let r := s.filter (fun D=>D.1≤b)
    let z₀ := suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P)
    let c := bCanonicalReachedCoeff ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube z₀
    ∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P, ∀ w,
      L.symbol ctx a₀ t₀ a i (x,w) =
      ∑ j : Fin (endpointWordSplits L.word).length,
        star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits L.word)[j]).1
          (fun v=>c (gnomonicChart L.pole L.tangent v)) L.scale (shellAxialInverse L.axial w)) *
        (L.childWord j).symbol ctx a₀ t₀ b i (x,w) := by
  dsimp only
  intro x hx w
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let r := s.filter (fun D=>D.1≤b)
  let z₀ := suffixPhysicalCentre ctx.basis ctx.origin (ctx.cube.descend P)
  let c := bCanonicalReachedCoeff ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube z₀
  have hfactor : ∀ q, ctx.angularSymbol a₀ t₀ a i L.spatial (x,q)=c q*ctx.angularSymbol a₀ t₀ b i L.spatial (x,q) := by
    intro q
    have H := anchoredAngularSymbol_reached_factor (ctx.tests.toBAnchor N) i s r
      (Finset.filter_subset _ _) ctx.pole
      (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) L.spatial
      (SuffixParent ctx.basis ctx.origin ctx.cube P)
      (fun D=>bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N D z₀)
      (fun D hD u hu=>bCanonicalAmbientAnchor_child_const ctx.basis ctx.origin ctx.cube N b hb P hP D
        (Finset.mem_filter.mp hD).2 hu (suffixPhysicalCentre_mem ctx.basis ctx.origin _))
      x hx q
    rw [show s\r=actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ b from
      actualNamedActiveDescriptors_drop _ _ _ _ _ _ _ hab] at H
    exact H
  have H := shellActualSphereLift_reached_split L.cap L.axial L.pole L.tangent L.word
    (ctx.angularSymbol a₀ t₀ a i L.spatial) (ctx.angularSymbol a₀ t₀ b i L.spatial) c x w hfactor
      (bCanonicalReachedCoeff_smooth ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube z₀)
      (anchoredAngularSymbol_smooth (ctx.tests.toBAnchor N) i
        (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ b) ctx.pole
        (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) L.spatial x) hW
  unfold ActualLiteralLiftedEndpoint.symbol ActualLiteralLiftedEndpoint.childWord
  rw [H,star_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [star_mul]
  ring

/-- The angular state family includes genuine derivative lifts;
the raw family is retained as a separate exact constructor. -/
inductive ActualLiteralFullState (E V : Type) (d : ℕ)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  | raw (x : ActualLiteralNamedState E d)
  | lifted (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool))
      (u w : ActualLiteralLiftedEndpoint E V)

def ActualLiteralFullState.frame : ActualLiteralFullState E V d→ActualDescentFrame
  | .raw x=>x.frame
  | .lifted a₀ t₀ a v i _ _ _ _ => .angular a₀ t₀ a v i

def ActualLiteralFullState.paths : ActualLiteralFullState E V d→List (Fin d→Bool)×List (Fin d→Bool)
  | .raw x=>x.paths
  | .lifted _ _ _ _ _ P Q _ _ => (P,Q)

def ActualLiteralFullState.valid (x : ActualLiteralFullState E V d) : Prop :=
  x.paths.1.length=x.frame.start ∧ x.paths.2.length=x.frame.start ∧ x.frame.start≤x.frame.finish

def ActualLiteralNamedContext.fullEnergy (ctx : ActualLiteralNamedContext E d N) :
    ActualLiteralFullState E V d→ℝ
  | .raw x=>ctx.energy x
  | .lifted a₀ t₀ a v i P Q u w=>
    (shellNamedH ctx.measure ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)
      (SuffixParent ctx.basis ctx.origin ctx.cube Q) (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase
      (u.symbol ctx a₀ t₀ a i) (w.symbol ctx a₀ t₀ a i) d ((2:ℝ)^a) ((2:ℝ)^v)).toReal

theorem ActualLiteralNamedContext.fullEnergy_nonneg (ctx : ActualLiteralNamedContext E d N)
    (x : ActualLiteralFullState E V d) : 0≤ctx.fullEnergy x := by
  cases x with
  | raw x=>exact ctx.energy_nonneg x
  | lifted=>exact ENNReal.toReal_nonneg

end
end Falconer
