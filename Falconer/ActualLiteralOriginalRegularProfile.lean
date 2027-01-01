import Falconer.ActualRegularProfileLipschitz
import Falconer.ActualOriginalClassProfileGrowth
import Falconer.ActualPhysicalRegularProjection
import Falconer.ActualLiteralCanonicalSupport
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {d N : ℕ}

/-- The literal class in the physical root is the inverse image of the
exact original mesh label union, including all original mass in each
retained leaf. -/
def actualLiteralRegularClass (b : OrthonormalBasis (Fin d) ℝ E) (o:E)
    (C : FrostmanCube d) (μ : Measure E) (s : Finset (FrostmanCube.GridLeaf d N))
    (depth : ℕ→ℕ) (M J : ℕ) (ref : FrostmanCube.GridLeaf d N) : Set E :=
  let μc := μ.map (nearShellCoordinates b o)
  literalCanonicalClassSupport b o C (C.actualRegularClassLeaves μc s depth M J ref)

theorem actualLiteralRegularClass_preimage (b : OrthonormalBasis (Fin d) ℝ E) (o:E)
    (C : FrostmanCube d) (μ : Measure E) (s : Finset (FrostmanCube.GridLeaf d N))
    (depth : ℕ→ℕ) (M J : ℕ) (ref : FrostmanCube.GridLeaf d N) :
    actualLiteralRegularClass b o C μ s depth M J ref =
      (nearShellCoordinates b o) ⁻¹' (C.gridLeafUnion (C.actualRegularClassLeaves
        (μ.map (nearShellCoordinates b o)) s depth M J ref)) := by
  ext x
  simp [actualLiteralRegularClass,literalCanonicalClassSupport,FrostmanCube.gridLeafUnion,
    suffixPhysicalCube]

/-- Exact physical class normalization and all actual mass estimates
required by the named descent follow from original mesh counting.
No separately supplied mass model or artificial class weights. -/
theorem actualLiteralRegularClass_profile
    (b : OrthonormalBasis (Fin d) ℝ E) (o:E)
    (C : FrostmanCube d) (μ : Measure E) [IsFiniteMeasure μ]
    (s : Finset (FrostmanCube.GridLeaf d N)) (depth : ℕ→ℕ) (M J : ℕ)
    (ref : FrostmanCube.GridLeaf d N) (hN:0<N)
    (h0 : depth 0=N) (hJ : depth J=0) (hJp : 0<J)
    (hdepth : ∀ j, depth (j+1)≤depth j)
    (hstrict : ∀ j<J,depth (j+1)<depth j)
    (hw : ∀ l∈s, ((2:ℝ)^M)⁻¹≤C.originalLeafWeight (μ.map (nearShellCoordinates b o)) l ∧
        C.originalLeafWeight (μ.map (nearShellCoordinates b o)) l≤1)
    (href : ref∈s) (err : ℝ)
    (herror : ∀ i<J,(J:ℝ)+1+(d:ℝ)*((depth i:ℝ)-(depth (i+1):ℝ))≤(N:ℝ)*err) :
    let μc := μ.map (nearShellCoordinates b o)
    let leaves := C.actualRegularClassLeaves μc s depth M J ref
    let X := actualLiteralRegularClass b o C μ s depth M J ref
    let m := actualRegularNormalizedModelProfile N depth J (C.actualMeshBranchBin μc s depth M ref)
    let α := chargedOriginalClassLaw μ X
    MeasurableSet X ∧ 0<μ X ∧ IsProbabilityMeasure α ∧
      (∀ᵐ x ∂α,x∈literalCanonicalClassSupport b o C leaves) ∧
      (∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→
        α (suffixPhysicalCube b o (C.descend p))≤ENNReal.ofReal (((2:ℝ)^N)^(-m a+err))) ∧
      (∀ a≤N,∀ p:List (Fin d→Bool),p.length=a→
        (∃ l∈leaves,l.val.take a=p)→
        ENNReal.ofReal (((2:ℝ)^N)^(-m a-err))≤α (suffixPhysicalCube b o (C.descend p))) ∧
      (∀ a≤N, ∃ p:List (Fin d→Bool),p.length=a ∧
        ((2:ℝ)^N)^(-m a-err)≤(α (suffixPhysicalCube b o (C.descend p))).toReal) ∧
      (m 0=0 ∧ ∀ a c:ℕ,a≤c→0 ≤ m c-m a ∧ m c-m a≤(d:ℝ)/N*((c:ℝ)-a)) := by
  dsimp only
  let f := nearShellCoordinates b o
  let μc := μ.map f
  let leaves := C.actualRegularClassLeaves μc s depth M J ref
  let U := C.gridLeafUnion leaves
  let X := actualLiteralRegularClass b o C μ s depth M J ref
  let B := C.actualMeshBranchBin μc s depth M ref
  let m₀ := regularMeshInterpolant depth J B
  let m := actualRegularNormalizedModelProfile N depth J B
  let ν := C.actualRegularClassLaw μc s depth M J ref
  let α := chargedOriginalClassLaw μ X
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    exact (show Continuous (fun x:E=>b.repr (x-o) i) from by fun_prop).measurable
  have hU : MeasurableSet U := C.gridLeafUnion_measurable leaves
  have hX : X=f⁻¹' U := actualLiteralRegularClass_preimage b o C μ s depth M J ref
  have hXm : MeasurableSet X := hX.symm ▸ hf hU
  have hmass : μ X=μc U := by rw [hX,show μc=μ.map f from rfl,Measure.map_apply hf hU]
  have href' : ref∈leaves := by simp [leaves,FrostmanCube.actualRegularClassLeaves,href]
  have hwpos : ∀ l∈s,0<C.originalLeafWeight μc l :=
    fun l hl => (show 0<((2:ℝ)^M)⁻¹ by positivity).trans_le (hw l hl).1
  have hrootpos := C.actualClass_prefix_pos μc s depth M J ref hwpos ref href' [] (by simp) (by simp)
  have hνroot : ν C.carrier=μc U := by
    change μc.restrict U C.carrier=μc U
    rw [Measure.restrict_apply C.carrier_measurable]
    congr 1
    apply inter_eq_right.mpr
    intro x hx
    simp only [U,FrostmanCube.gridLeafUnion,Set.mem_iUnion] at hx
    obtain ⟨l,hl,hx⟩ := hx
    exact C.descend_subset l.val hx
  have hpos : 0<μ X := by
    have hh : 0<(ν C.carrier).toReal := by simpa [ν,FrostmanCube.descend] using hrootpos
    rw [hmass,←hνroot]
    exact ENNReal.toReal_pos_iff.mp hh |>.1
  have hαp : IsProbabilityMeasure α := ⟨chargedOriginalClassLaw_mass μ X hpos⟩
  letI : IsFiniteMeasure α := chargedOriginalClassLaw_finite μ X
  have hαsupport : ∀ᵐ x ∂α,x∈literalCanonicalClassSupport b o C leaves :=
    Measure.ae_smul_measure (ae_restrict_mem hXm) _
  have hαmap : α.map f=(μ X)⁻¹ • ν := by
    unfold α chargedOriginalClassLaw
    rw [Measure.map_smul,show ν=μc.restrict U from rfl,show μc=μ.map f from rfl,Measure.restrict_map hf hU,←hX]
  have hratio (p:List (Fin d→Bool)) :
      (α (suffixPhysicalCube b o (C.descend p))).toReal =
        (ν (C.descend p).carrier).toReal/(ν C.carrier).toReal := by
    change (α (f ⁻¹' (C.descend p).carrier)).toReal = _
    rw [←Measure.map_apply hf (C.descend p).carrier_measurable,hαmap,Measure.smul_apply,
      smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,hmass,←hνroot,div_eq_mul_inv,mul_comm]
  have hline : ∀ i<J,∀ t:ℕ,depth (i+1)≤t→t≤depth i→m₀ t=
      regularMeshLine (depth (i+1):ℝ) (depth i:ℝ) (regularMeshProfile B J (i+1):ℝ)
        ((regularMeshProfile B J i:ℝ)-(regularMeshProfile B J (i+1):ℝ)) (t:ℝ) :=
    fun i hi t hlo hhi=>regularMeshInterpolant_on_interval depth J B hdepth hstrict i t hi hlo hhi
  have hN' : (N:ℝ)≠0 := by positivity
  have hscale (a:ℕ) (ha:a≤N) (v:ℝ) :
      ((2:ℝ)^N)^(-m a+v)=(2:ℝ)^(-m₀ a+N*v) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    dsimp [m,actualRegularNormalizedModelProfile,m₀]
    rw [Nat.min_eq_left ha]
    congr 1
    field_simp
    ring
  have heq (a:ℕ) (ha:a≤N) (v:ℝ) :
      ((2:ℝ)^N)^(-m a-v)=(2:ℝ)^(-m₀ a-N*v) := by
    simpa [sub_eq_add_neg,mul_neg] using hscale a ha (-v)
  have hcompare (p:List (Fin d→Bool)) (ha:p.length≤N) (hp:ν (C.descend p).carrier≠0) :=
    C.actualClass_interpolated_prefix μc s depth M J ref h0 hJ hJp hdepth hstrict hw href m₀ (N*err)
      hline herror p ha hp
  have hlow (a:ℕ) (ha:a≤N) (p:List (Fin d→Bool)) (hp:p.length=a)
      (hocc:∃ l∈leaves,l.val.take a=p) :
      ((2:ℝ)^N)^(-m a-err)≤(α (suffixPhysicalCube b o (C.descend p))).toReal := by
    obtain ⟨l,hl,hpre⟩ := hocc
    have hh := C.actualClass_prefix_pos μc s depth M J ref hwpos l hl p (by omega) (by simpa [hp] using hpre)
    have hz : ν (C.descend p).carrier≠0 := ENNReal.toReal_pos_iff.mp hh |>.1.ne'
    rw [heq a ha err,hratio p,←hp]
    exact (hcompare p (by omega) hz).1
  refine ⟨hXm,hpos,hαp,hαsupport,?_,?_,?_,?_⟩
  · intro a ha p hp
    by_cases hz : ν (C.descend p).carrier=0
    · have hh : (α (suffixPhysicalCube b o (C.descend p))).toReal=0 := by rw [hratio p,hz]; simp
      rw [←ENNReal.ofReal_toReal (measure_ne_top _ _),hh,ENNReal.ofReal_zero]
      exact zero_le _
    · have hh := (hcompare p (by omega) hz).2
      rw [←hratio p,hp,←hscale a ha err] at hh
      exact (ENNReal.ofReal_toReal (measure_ne_top α _)) ▸ ENNReal.ofReal_le_ofReal hh
  · intro a ha p hp hocc
    exact (ENNReal.ofReal_le_ofReal (hlow a ha p hp hocc)).trans_eq (ENNReal.ofReal_toReal (measure_ne_top α _))
  · intro a ha
    let p := ref.val.take a
    have hp : p.length=a := by simp [p,ref.property,ha]
    exact ⟨p,hp,hlow a ha p hp ⟨ref,href',rfl⟩⟩
  · exact actualRegularNormalizedModelProfile_lipschitz N d depth J B hN h0 hdepth hstrict hJp hJ
      (fun i hi=>C.actualMeshBranchBin_physical μc s depth M ref i (hdepth i)
        (by rw [←h0]; exact (antitone_nat_of_succ_le hdepth) (Nat.zero_le i)))
end
end Falconer
