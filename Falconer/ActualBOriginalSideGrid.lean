import Falconer.ActualBAuxiliaryPlateauFamily
import Falconer.ActualBCanonicalGridAssembly
import Falconer.ActualBCanonicalOccupied

open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- Complete one-sided actual B grid construction with auxiliary
plateau derived from the original full-grid certificate. This is
the original occupied canonical lattice and source cell measure. -/
theorem exists_actualB_original_side_grid
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ w∈sphere (0:E) 1, ∀ x∈S,(e,(w,x))∈U) :
    ∃ M≥(0:ℝ), ∀ e∈I, 0<e →
      ∀ (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (cube : FrostmanCube d)
      (N a p g level : ℕ) (hag : a≤g) (hgp : g≤p) (hpN : p≤N)
      (leaves : Finset (FrostmanCube.GridLeaf d N)) (parent : List (Fin d→Bool))
      (hpoint : ∀ j : bCanonicalOccupiedPrefixes leaves p,
        e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)∈S)
      (P : Set S) (hP : MeasurableSet P) (μ : Measure S)
      {R σ Jtest c : ℝ}, 0<R → 0<Jtest → 0<c →
      4*c*(M*(Real.sqrt d*cube.side))*R^(50*σ)≤R^(500*σ)/Jtest →
      ∀ (threshold : ℕ) (w₀ : DirectionSphere E) (profile : E→S→ℂ)
      (β : E→ℝ) (capRadius : ℝ), 0≤capRadius →
      (∀ q : DirectionSphere E,0<β q→dist q w₀≤capRadius) →
      let L := ↥(bCanonicalParentPrefixes leaves a p parent)
      let rad := Real.sqrt d*cube.side/(2:ℝ)^g
      let width := directionTestWidth R σ Jtest (level+1:ℕ) p
      let cell := fun i:L=>bCanonicalCell basis o cube e P i.val
      let f := bCellRestrictedSymbol cell (fun _=>profile)
      (∀ i:L, ∀ q:DirectionSphere E, ∀ x∈cell i, profile q x≠0 →
        q∈retainedPhysicalParallelGood Finset.univ Ψ e
          (fun j : bCanonicalOccupiedPrefixes leaves p => e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val))
          (bCanonicalParentEmbedding leaves a p parent i) rad (directionTestWidth R σ Jtest level p) (threshold:ℝ≥0∞)) →
      ∃ A : ActualRetainedMaskedGrid Ψ e S L S d,
        A.μ=(volume : Measure E).toSphere ∧
        (∀ i,A.ν i=μ.restrict (cell i)) ∧
        (∀ q,A.weight q=β q) ∧
        (∀ i q x,retainedMaskedSymbol A.F A.n A.capCenter A.symbol i q x=f i q x) ∧
        (∀ i,A.point i=e⁻¹ • suffixPhysicalCentre basis o (cube.descend i.val)) ∧
        A.spacing=cube.side/(2:ℝ)^p ∧ A.parentLevel=p-g ∧
        A.parents.card≤2^(d*(g-a)) ∧
        A.width=width ∧ A.capRadius=capRadius ∧ A.spatialRadius=rad ∧ A.threshold=threshold ∧
        A.capCenter=w₀ ∧
        (∀ i x, x∈cell i → ‖e • (x:E)-e • A.point i‖≤Real.sqrt d*(cube.side/(2:ℝ)^p)) ∧
        (∀ i j, ‖e • A.point i-e • A.point j‖≤Real.sqrt d*(cube.side/(2:ℝ)^a)) := by
  classical
  obtain ⟨M,hM,HH⟩ := exists_actualB_auxiliary_plateau hU hΨ hI hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro e he he0 basis o cube N a p g level hag hgp hpN leaves parent hpoint P hP μ R σ Jtest c hR hJ hc hsmall threshold w₀ profile β capRadius hcapR hcap
  dsimp only
  intro hTest
  let L := ↥(bCanonicalParentPrefixes leaves a p parent)
  let Lfull := ↥(bCanonicalOccupiedPrefixes leaves p)
  let ι : L↪Lfull := bCanonicalParentEmbedding leaves a p parent
  let B := Real.sqrt d*cube.side
  let rad := B/(2:ℝ)^g
  let cell := fun i:L=>bCanonicalCell basis o cube e P i.val
  let point := fun j:Lfull=>e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)
  have hB : 0≤B := mul_nonneg (Real.sqrt_nonneg _) cube.pos.le
  have hRad : rad=B*(2:ℝ)^(-(g:ℝ)) := by
    dsimp [rad]; rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,div_eq_mul_inv]
  have Htest (i:L) (q:DirectionSphere E) (x:S) (hx:x∈cell i) (hn:profile q x≠0) :
      q∈retainedPhysicalParallelGood Finset.univ Ψ e point (ι i)
        (B*(2:ℝ)^(-(g:ℝ))) (directionTestWidth R σ Jtest level (g+(p-g))) (threshold:ℝ≥0∞) := by
    rw [←hRad,Nat.add_sub_of_le hgp]
    exact hTest i q x hx hn
  obtain ⟨F,hFgood,hFrad,hcert,hidentity⟩ := HH e he
    (L:=L) (J:=Lfull) (X:=S) Finset.univ ι (Finset.subset_univ _) point (fun j _ => hpoint j)
    g (p-g) level (threshold:ℝ≥0∞) B hB hR hJ hc hsmall w₀ cell (fun _=>profile) Htest
  have hGood (i:L) : F.good (level+1) i = retainedPhysicalParallelGood Finset.univ Ψ e
      (fun j:L=>e⁻¹ • suffixPhysicalCentre basis o (cube.descend j.val)) i rad
        (directionTestWidth R σ Jtest (level+1:ℕ) p) (threshold:ℝ≥0∞) := by
    rw [hFgood,←hRad,Nat.add_sub_of_le hgp]
    rfl
  have hdiam : Real.sqrt d*((cube.side/(2:ℝ)^p)*(2:ℝ)^(p-g))≤rad := by
    dsimp [rad,B]
    have hp : (2:ℝ)^p=(2:ℝ)^g*(2:ℝ)^(p-g) := by rw [←pow_add,Nat.add_sub_of_le hgp]
    rw [hp]
    apply le_of_eq
    field_simp
    ring
  obtain ⟨A,hAμ,hAν,hAβ,hAf,hApoint,hAsp,hApar,hAcard,hAw,hAc,hAr,hAt,hAcenter,hAx,hAd⟩ :=
    exists_actualB_canonical_grid basis o cube a g p hag hgp (fun i:L=>i.val)
      (bCanonicalParent_length leaves a p hpN parent) Subtype.val_injective parent
      (bCanonicalParent_take leaves a p parent) Ψ he0
      (fun i=>hpoint (ι i)) P hP μ F level w₀ (fun _=>profile) β capRadius rad
      (directionTestWidth R σ Jtest (level+1:ℕ) p) threshold hcapR (div_nonneg hB (by positivity))
      hdiam hGood hcap hcert
  -- The constructor keeps its cap center by definition; expose it
  -- through the exact grid interface.
  exact ⟨A,hAμ,hAν,hAβ,hAf,hApoint,hAsp,hApar,hAcard,hAw,hAc,hAr,hAt,hAcenter,hAx,hAd⟩
end
end Falconer
