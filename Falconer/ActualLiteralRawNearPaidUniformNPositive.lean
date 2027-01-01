import Falconer.ActualLiteralNearCanonicalLabelsMem
import Falconer.ActualLiteralRawNearClassTransfer
import Falconer.ActualLiteralNearCanonicalLabels
import Falconer.ActualLiteralNearClassGraphEq

import Falconer.ActualLiteralNamedNearProfile
import Falconer.ActualLiteralDirectConversion
open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
open Classical
set_option maxHeartbeats 2000000
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d : ℕ}

/-- The actual full near split on genuine occupied original floor
codes. Class-null complements are removed before evaluating the
phase, all occupied path/count identities and profile ratios are
actual, the same persistent global endpoint envelope is inherited,
and the remaining far graph is literally unchanged on the original
parent measure. All endpoint constants are fixed before N. -/
theorem actualLiteral_raw_near_paid_uniformN_positive
    [IsFiniteMeasure ((volume : Measure E).toSphere)]
    {N : ℕ} (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (hN : 0<N) (mProfile : ℕ→ℝ)
    (hModel : ctx.mass=actualDyadicModelMass N mProfile)
    (hProfile : ctx.profile=actualDyadicCenteredProfile N d mProfile)
    {Ψ : ℝ×(E×E)→ℝ} {U : Set (ℝ×(E×E))} (hU : IsOpen U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (e : ℝ) (he : 0<e) (leaves : Finset (FrostmanCube.GridLeaf d N))
    (hclass : ∀ᵐ x ∂ctx.measure,x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves)
    (hXS : ∀ x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves,
      literalPhysicalNormalize e he.ne' x∈closedBall (0:E) (1/10))
    (hdom : ∀ w∈sphere (0:E) 1,∀ x∈closedBall (0:E) (1/10),(e,(w,x))∈U)
    (hΦ : Measurable ctx.phase)
    (hPhase : ∀ w : DirectionSphere E,∀ x∈literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves,
      ctx.phase (w,x)=e*Ψ (e,(w,literalPhysicalNormalize e he.ne' x)))
    (err : ℝ) (herr : 0≤err)
    (hLower : ∀ j≤N,∀ u:bCanonicalOccupiedPrefixes leaves j,
      ENNReal.ofReal (((2:ℝ)^N)^(-mProfile j-err))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val))
    (hUpper : ∀ j≤N,∀ P : List (Fin d→Bool),P.length=j→
      ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube P)≤ENNReal.ofReal (((2:ℝ)^N)^(-mProfile j+err)))
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂) (hmB₁:∀ x,‖m₁ x‖≤1) (hmB₂:∀ x,‖m₂ x‖≤1)
    (hP : P.length=a) (hQ : Q.length=a)
    (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
    (hPosP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
    (hPosQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
    (k : ℕ) :
    let R := (2:ℝ)^N
    let σ := (ctx.s:ℝ)/N
    let b := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
    let S := closedBall (0:E) (1/10)
    let F := literalPhysicalNormalize e he.ne'
    let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
    let h := ctx.cube.side/(2:ℝ)^b
    let s₁ := actualLiteralOccupiedFloorCodes leaves a b P
    let s₂ := actualLiteralOccupiedFloorCodes leaves a b Q
    let X := SuffixParent ctx.basis ctx.origin ctx.cube P
    let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
    let B₁ := ctx.angularSymbol a₀ t₀ a i m₁
    let B₂ := ctx.angularSymbol a₀ t₀ a i m₂
    let Vfreq := (2:ℝ)^v
    let ρ := actualGraphParameterMeasure (((volume : Measure E).toSphere).prod ((volume : Measure E).toSphere))
    let C := fun (j : NearShellGridPair d) z => actualGraphChild Ψ e Vfreq
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h X j.1))
        (shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h Y j.2))
        (shellGraphCellSymbol S F B₁) (shellGraphCellSymbol S F B₂) z/
          ((ctx.mass b*ctx.mass b:ℝ):ℂ)
    let Far := (Vfreq/(2:ℝ)^a)^d*((ctx.mass b*ctx.mass b)/(ctx.mass a*ctx.mass a))^2*
            ‖∫ z,farShellTerm ctx.basis o o h k s₁ s₂ (fun j=>C j z) ∂ρ‖
    let Poly := (((2*k+1:ℕ)^(2*d):ℕ):ℝ)
    (Poly≤R^σ) →
    ∃ P' Q' : List (Fin d→Bool),
      let child : ActualLiteralFullState E V d := .raw (.angular a₀ t₀ b v i P' Q' m₁ m₂)
      child.valid ∧ P'.take a=P ∧ Q'.take a=Q ∧
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P') ∧
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q') ∧
      ActualNamedStep ctx.profile ctx.q ctx.s N
        (ActualLiteralFullState.frame (.raw (.angular a₀ t₀ a v i P Q m₁ m₂) : ActualLiteralFullState E V d)) child.frame .near ∧
      shellNamedH ctx.measure ctx.measure X Y (ctx.mass a) (ctx.mass a) ctx.phase ctx.phase B₁ B₂ d ((2:ℝ)^a) Vfreq ≤
        ENNReal.ofReal ((((2*k+1:ℕ)^(2*d):ℕ):ℝ)*R^(-2*(ctx.profile b-ctx.profile a)+2*err+2*err)*
          ctx.fullEnergy child+Far) := by
  classical
  dsimp only
  intro hPoly
  let R := (2:ℝ)^N
  let σ := (ctx.s:ℝ)/N
  let b := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
  let K := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
  let S := closedBall (0:E) (1/10)
  let F : E≃ᵐ E := literalPhysicalNormalize e he.ne'
  let o := suffixCanonicalFloorOrigin ctx.basis ctx.origin ctx.cube
  let h := ctx.cube.side/(2:ℝ)^b
  let s₁ := actualLiteralOccupiedFloorCodes leaves a b P
  let s₂ := actualLiteralOccupiedFloorCodes leaves a b Q
  let X := SuffixParent ctx.basis ctx.origin ctx.cube P
  let Y := SuffixParent ctx.basis ctx.origin ctx.cube Q
  let I := mProfile b-mProfile a
  let Ainc := ctx.profile b-ctx.profile a
  let dstep := (d:ℝ)*((b:ℝ)-a)/N
  have hbv : b≤v := Nat.sub_le _ _
  have hbN : b≤N := hbv.trans hv
  have hab : a≤b := hsplit.le
  have hh : 0<h := div_pos ctx.cube.pos (by positivity)
  have hK : MeasurableSet K := literalCanonicalClassSupport_measurable ctx.basis ctx.origin ctx.cube leaves
  have hR : 0<R := by dsimp [R]; positivity
  obtain ⟨hMass,hscale,hratio,hAinc⟩ := actualLiteralNear_model_packet ctx mProfile hModel hProfile a b v hN hab hbv hv
  have hμP : ctx.measure X≠0 := by
    intro hzero
    rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hPosP
    exact (lt_irrefl (0:ℝ)) hPosP
  have hμQ : ctx.measure Y≠0 := by
    intro hzero
    rw [Measure.real_def,hzero,ENNReal.toReal_zero] at hPosQ
    exact (lt_irrefl (0:ℝ)) hPosQ
  have hs₁ : s₁.Nonempty := actualLiteralOccupiedFloorCodes_nonempty ctx leaves a b hab hbN P hP hclass hμP
  have hs₂ : s₂.Nonempty := actualLiteralOccupiedFloorCodes_nonempty ctx leaves a b hab hbN Q hQ hclass hμQ
  have hcount₁ : (s₁.card:ℝ)≤R^(I+2*err) := by
    have hcoded : (s₁.card:ℝ)≤(bCanonicalParentPrefixes leaves a b P).card := by exact_mod_cast actualLiteralOccupiedFloorCodes_card leaves a b P
    refine hcoded.trans ?_
    exact literalCanonical_parent_count_profile ctx.measure ctx.basis ctx.origin ctx.cube leaves a b hbN P mProfile err
      (fun j=>hLower b hbN (bCanonicalParentEmbedding leaves a b P j)) (hUpper a (hab.trans hbN) P hP)
  have hcount₂ : (s₂.card:ℝ)≤R^(I+2*err) := by
    have hcoded : (s₂.card:ℝ)≤(bCanonicalParentPrefixes leaves a b Q).card := by exact_mod_cast actualLiteralOccupiedFloorCodes_card leaves a b Q
    refine hcoded.trans ?_
    exact literalCanonical_parent_count_profile ctx.measure ctx.basis ctx.origin ctx.cube leaves a b hbN Q mProfile err
      (fun j=>hLower b hbN (bCanonicalParentEmbedding leaves a b Q j)) (hUpper a (hab.trans hbN) Q hQ)
  obtain ⟨path₁,hpath₁M⟩ := actualLiteralOccupiedFloorCodes_labels_class_mem ctx.basis ctx.origin ctx.cube leaves a b hbN P K
  obtain ⟨path₂,hpath₂M⟩ := actualLiteralOccupiedFloorCodes_labels_class_mem ctx.basis ctx.origin ctx.cube leaves a b hbN Q K
  have hpath₁ (j:Fin d→ℤ) (hj:j∈s₁) : (path₁ j).length=b ∧ (path₁ j).take a=P ∧ nearShellCell ctx.basis o h (X∩K) j=SuffixParent ctx.basis ctx.origin ctx.cube (path₁ j)∩K := ⟨(hpath₁M j hj).1,(hpath₁M j hj).2.1,(hpath₁M j hj).2.2.1⟩
  have hpath₂ (j:Fin d→ℤ) (hj:j∈s₂) : (path₂ j).length=b ∧ (path₂ j).take a=Q ∧ nearShellCell ctx.basis o h (Y∩K) j=SuffixParent ctx.basis ctx.origin ctx.cube (path₂ j)∩K := ⟨(hpath₂M j hj).1,(hpath₂M j hj).2.1,(hpath₂M j hj).2.2.1⟩
  have hCover₁ : ctx.measure.restrict (X∩K)=ctx.measure.restrict (⋃ j∈s₁,nearShellCell ctx.basis o h (X∩K) j) :=
    congrArg (Measure.restrict ctx.measure) (actualLiteralOccupiedFloorCodes_class_union ctx.basis ctx.origin ctx.cube leaves a b hab hbN P hP)
  have hCover₂ : ctx.measure.restrict (Y∩K)=ctx.measure.restrict (⋃ j∈s₂,nearShellCell ctx.basis o h (Y∩K) j) :=
    congrArg (Measure.restrict ctx.measure) (actualLiteralOccupiedFloorCodes_class_union ctx.basis ctx.origin ctx.cube leaves a b hab hbN Q hQ)
  obtain ⟨z,hz,hvalid,hPre₁,hPre₂,hStep,hNear⟩ :=
    actualLiteralRawNear_transfer_class_occupied ctx a₀ t₀ a b v i P Q m₁ m₂ hwidth hv ha₀ hvt hslack hsplit rfl hbv
      hm₁ hm₂ hmB₁ hmB₂ hΦ (hMass a) (hMass b)
      (S:=S) isClosed_closedBall.measurableSet F F hU hΨ e hdom K hK hclass o o hh k s₁ s₂ hs₁ hs₂ path₁ path₂
      R I Ainc dstep (2*err) (2*err) hR hscale hratio hAinc hcount₁ hcount₂
      (fun x hx=>hXS x hx.2) (fun x hx=>hXS x hx.2)
      (fun q x hx=>hPhase q x hx.2) (fun q x hx=>hPhase q x hx.2)
      hCover₁ hCover₂ hpath₁ hpath₂
  have hz₁ := (Finset.mem_product.mp hz).1
  have hz₂ := (Finset.mem_product.mp hz).2
  let p₁ : bCanonicalParentPrefixes leaves a b P := ⟨path₁ z.1,(hpath₁M z.1 hz₁).2.2.2⟩
  let p₂ : bCanonicalParentPrefixes leaves a b Q := ⟨path₂ z.2,(hpath₂M z.2 hz₂).2.2.2⟩
  have hPos₁ : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube (path₁ z.1)) := by
    rw [Measure.real_def,ENNReal.toReal_pos_iff]
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity : 0<R^(-mProfile b-err))).trans_le
      (hLower b hbN (bCanonicalParentEmbedding leaves a b P p₁)),measure_lt_top _ _⟩
  have hPos₂ : 0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube (path₂ z.2)) := by
    rw [Measure.real_def,ENNReal.toReal_pos_iff]
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity : 0<R^(-mProfile b-err))).trans_le
      (hLower b hbN (bCanonicalParentEmbedding leaves a b Q p₂)),measure_lt_top _ _⟩
  refine ⟨path₁ z.1,path₂ z.2,hvalid,hPre₁,hPre₂,hPos₁,hPos₂,hStep,?_⟩
  have hGraphX (j:Fin d→ℤ) :
      shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h (X∩K) j)=
        shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h X j) :=
    shellGraphCellMeasure_near_class_inter S F ctx.measure X K ctx.basis o h j hclass
  have hGraphY (j:Fin d→ℤ) :
      shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h (Y∩K) j)=
        shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h Y j) :=
    shellGraphCellMeasure_near_class_inter S F ctx.measure Y K ctx.basis o h j hclass
  change ∀ j, shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h
    (SuffixParent ctx.basis ctx.origin ctx.cube P∩K) j)=
    shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h (SuffixParent ctx.basis ctx.origin ctx.cube P) j) at hGraphX
  change ∀ j, shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h
    (SuffixParent ctx.basis ctx.origin ctx.cube Q∩K) j)=
    shellGraphCellMeasure S F ctx.measure (nearShellCell ctx.basis o h (SuffixParent ctx.basis ctx.origin ctx.cube Q) j) at hGraphY
  simp_rw [hGraphX,hGraphY] at hNear
  exact hNear
end
end Falconer
