import Falconer.RegularActualLeafTrim
import Falconer.RegularMeshProfile
import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualChargedProductClasses
open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {d N : ℕ}

namespace FrostmanCube

/-- All exact terminal dyadic addresses, with no arbitrary choice of
leaf or point. -/
def actualAllGridLeaves (d N:ℕ) : Finset (GridLeaf d N) :=
  (frontier N ([]:List (Fin d→Bool))).attach.map
    ⟨fun p=>⟨p.val,by
      obtain ⟨q,hq,he⟩ := (frontier_spec N).mp p.property
      simpa [he] using hq⟩,by intro x y h; exact Subtype.ext (congrArg (fun z:GridLeaf d N=>z.val) h)⟩

theorem mem_actualAllGridLeaves (l:GridLeaf d N) :
    l∈actualAllGridLeaves d N := by
  apply Finset.mem_map.mpr
  have hl : l.val∈frontier N ([]:List (Fin d→Bool)) :=
    (frontier_spec N).mpr ⟨l.val,l.property,by simp⟩
  exact ⟨⟨l.val,hl⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩

theorem actualAllGridLeaves_card :
    (actualAllGridLeaves d N).card=2^(d*N) := by
  rw [actualAllGridLeaves,Finset.card_map,Finset.card_attach,frontier_card_exact]

theorem actualAllGridLeaves_union (C:FrostmanCube d) :
    C.gridLeafUnion (actualAllGridLeaves d N)=C.carrier := by
  ext x
  constructor
  · intro hx
    obtain ⟨l,hl,hx⟩ := mem_iUnion₂.mp hx
    exact C.descend_subset l.val hx
  · intro hx
    obtain ⟨p,hp,hxp⟩ := C.exists_descend hx N
    exact mem_iUnion₂.mpr ⟨⟨p,hp⟩,mem_actualAllGridLeaves _,hxp⟩

end FrostmanCube

/-- Exact physical measured class family from the original full root
law. The index is the actual final label, not an arbitrary finite
partition introduced after the shell construction. -/
theorem actualLiteralRegularFamily
    (b : OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ:Measure E) [IsProbabilityMeasure μ]
    (hroot : μ (suffixPhysicalCube b o C)=1)
    (depth:ℕ→ℕ) (J:ℕ) (h0:depth 0=N)
    (hdepth:∀ i,depth (i+1)≤depth i)
    (lam:ℝ) (hlam:0≤lam) :
    let R := (2:ℝ)^N
    let M := (d+2)*N
    let μc := μ.map (nearShellCoordinates b o)
    let s := (FrostmanCube.actualAllGridLeaves d N).filter
      (fun l=>((2:ℝ)^M)⁻¹≤C.originalLeafWeight μc l)
    let label := regularTreeLabel s (fun i=>FrostmanCube.meshNode depth (i+1))
      (FrostmanCube.meshNode depth) (fun l=>regularMassBin M (C.originalLeafWeight μc l)) J
    let X := fun t:List ℕ=>literalCanonicalClassSupport b o C (s.filter (fun l=>label l=t))
    let I := (s.image label).filter (fun t=>R^(-lam)≤(μ (X t)).toReal)
    (∀ t∈I,MeasurableSet (X t) ∧ X t⊆suffixPhysicalCube b o C ∧ 0<μ (X t) ∧
      ((μ (X t))⁻¹).toReal≤R^lam) ∧
    (∀ t∈I,∃ ref∈s,label ref=t ∧
      X t=literalCanonicalClassSupport b o C (C.actualRegularClassLeaves μc s depth M J ref)) ∧
    (∀ l∈s,((2:ℝ)^M)⁻¹≤C.originalLeafWeight μc l ∧ C.originalLeafWeight μc l≤1) ∧
    (∀ t∈I,∀ u∈I,t≠u→Disjoint (X t) (X u)) ∧
    I.card≤((d+2)*N+1)^(J+1) ∧
    μ (⋃ t∈I,X t)ᶜ≤ENNReal.ofReal (R^(-2:ℝ)+(((d+2)*N+1:ℕ):ℝ)^(J+1)*R^(-lam)) := by
  classical
  dsimp only
  let R := (2:ℝ)^N
  let M := (d+2)*N
  let f := nearShellCoordinates b o
  let μc := μ.map f
  let S := FrostmanCube.actualAllGridLeaves d N
  let s := S.filter (fun l=>((2:ℝ)^M)⁻¹≤C.originalLeafWeight μc l)
  let label := regularTreeLabel s (fun i=>FrostmanCube.meshNode depth (i+1))
    (FrostmanCube.meshNode depth) (fun l=>regularMassBin M (C.originalLeafWeight μc l)) J
  let X := fun t:List ℕ=>literalCanonicalClassSupport b o C (s.filter (fun l=>label l=t))
  let I := (s.image label).filter (fun t=>R^(-lam)≤(μ (X t)).toReal)
  have hf : Measurable f := by
    apply measurable_pi_lambda
    intro i
    exact (show Continuous (fun x:E=>b.repr (x-o) i) from by fun_prop).measurable
  haveI : IsProbabilityMeasure μc := isProbabilityMeasure_map hf.aemeasurable
  have hR : 0<R := by positivity
  have hXm (t:List ℕ) : MeasurableSet (X t) := literalCanonicalClassSupport_measurable b o C _
  have hXsub (t:List ℕ) : X t⊆suffixPhysicalCube b o C := by
    intro x hx
    change f x∈C.gridLeafUnion _ at hx
    obtain ⟨l,hl,hx⟩ := mem_iUnion₂.mp hx
    exact C.descend_subset l.val hx
  have hw (l:FrostmanCube.GridLeaf d N) (hl:l∈s) :
      ((2:ℝ)^M)⁻¹≤C.originalLeafWeight μc l ∧ C.originalLeafWeight μc l≤1 :=
    ⟨(Finset.mem_filter.mp hl).2,by
      unfold FrostmanCube.originalLeafWeight
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one (μ:=μc))⟩
  have hcount : (s.image label).card≤((d+2)*N+1)^(J+1) := by
    have H := regularTreeLabel_count_le s (fun i=>FrostmanCube.meshNode depth (i+1))
      (FrostmanCube.meshNode depth) (fun l=>regularMassBin M (C.originalLeafWeight μc l)) M (d*N)
      (fun l hl=>(regularMassBin_bounds M (hw l hl).1 (hw l hl).2).1)
      (fun n l hl=>by
        have hNn : depth n≤N := by rw [←h0]; exact (antitone_nat_of_succ_le hdepth) (Nat.zero_le n)
        have hh := C.actualMeshBranchBin_physical μc s depth M l n (hdepth n) hNn
        exact hh.trans (Nat.mul_le_mul_left d (Nat.sub_le _ _ |>.trans hNn))) J
    refine H.trans ?_
    change (M+1)*(d*N+1)^J≤(M+1)^(J+1)
    rw [pow_succ,mul_comm _ (M+1)]
    exact Nat.mul_le_mul_left (M+1) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right N (by omega : d≤d+2))) _)
  have hmass (t:List ℕ) : (μ (X t)).toReal =
      originalRegularClassWeight s label (C.originalLeafWeight μc) t := by
    change (μ (f ⁻¹' C.gridLeafUnion (s.filter (fun l=>label l=t)))).toReal=_
    rw [←Measure.map_apply hf (C.gridLeafUnion_measurable _),C.gridLeafUnion_mass]
    rfl
  have hXdis (t u:List ℕ) (htu:t≠u) : Disjoint (X t) (X u) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change f x∈C.gridLeafUnion _ at hx hy
    obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hx
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp hy
    have he : l=k := Subtype.ext (C.descend_eq_of_mem _ _ (l.property.trans k.property.symm) hxl hxk)
    exact htu ((Finset.mem_filter.mp hl).2.symm.trans (he.symm ▸ (Finset.mem_filter.mp hk).2))
  let A := literalCanonicalClassSupport b o C s
  let B := ⋃ t∈I,X t
  have hAroot : suffixPhysicalCube b o C\A =
      literalCanonicalClassSupport b o C (S\s) := by
    ext x
    change (f x∈C.carrier ∧ f x∉C.gridLeafUnion s) ↔ f x∈C.gridLeafUnion (S\s)
    rw [←C.actualAllGridLeaves_union (N:=N)]
    constructor
    · rintro ⟨hx,hnot⟩
      obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨l,Finset.mem_sdiff.mpr ⟨hl,fun hs=>hnot (mem_iUnion₂.mpr ⟨l,hs,hxl⟩)⟩,hxl⟩
    · intro hx
      obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hx
      refine ⟨mem_iUnion₂.mpr ⟨l,(Finset.mem_sdiff.mp hl).1,hxl⟩,?_⟩
      intro h
      obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp h
      have he:l=k := Subtype.ext (C.descend_eq_of_mem _ _ (l.property.trans k.property.symm) hxl hxk)
      exact (Finset.mem_sdiff.mp hl).2 (he.symm ▸ hk)
  have hAloss : μ (suffixPhysicalCube b o C\A)≤ENNReal.ofReal (R^(-2:ℝ)) := by
    rw [hAroot]
    have hsum : (μ (literalCanonicalClassSupport b o C (S\s))).toReal =
        ∑ l∈S\s,C.originalLeafWeight μc l := by
      change (μ (f ⁻¹' C.gridLeafUnion (S\s))).toReal=_
      rw [←Measure.map_apply hf (C.gridLeafUnion_measurable _),C.gridLeafUnion_mass]
    have he : S\s=S.filter (fun l=>C.originalLeafWeight μc l<((2:ℝ)^M)⁻¹) := by
      ext l; simp [s,not_le,and_left_comm,and_assoc]; tauto
    have h := regularMass_discard_bound S (C.originalLeafWeight μc) M
    rw [←he,←hsum,FrostmanCube.actualAllGridLeaves_card] at h
    have heq : ((2^(d*N):ℕ):ℝ)*((2:ℝ)^M)⁻¹=R^(-2:ℝ) := by
      dsimp [M,R]
      push_cast
      rw [show (d+2)*N=d*N+N*2 by ring,pow_add,pow_mul,
        Real.rpow_neg (by positivity : (0:ℝ)≤(2:ℝ)^N),
        show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp
      rw [pow_mul]
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (h.trans_eq heq)
  have hAB : A\B⊆⋃ t∈((s.image label)\I),X t := by
    intro x hx
    have hx' : f x∈C.gridLeafUnion s := hx.1
    obtain ⟨l,hl,hxl⟩ := mem_iUnion₂.mp hx'
    have hmem : x∈X (label l) := mem_iUnion₂.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩,hxl⟩
    exact mem_iUnion₂.mpr ⟨label l,Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hl,
      fun hI=>hx.2 (mem_iUnion₂.mpr ⟨_,hI,hmem⟩)⟩,hmem⟩
  have hBloss : μ (A\B)≤ENNReal.ofReal ((((d+2)*N+1:ℕ):ℝ)^(J+1)*R^(-lam)) := by
    apply (measure_mono hAB).trans
    apply (measure_biUnion_finset_le _ _).trans
    have hterm : ∀ t∈(s.image label)\I,μ (X t)≤ENNReal.ofReal (R^(-lam)) := by
      intro t ht
      have ht' := Finset.mem_sdiff.mp ht
      have h : (μ (X t)).toReal<R^(-lam) := lt_of_not_ge (fun h=>ht'.2 (Finset.mem_filter.mpr ⟨ht'.1,h⟩))
      rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal h.le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    have hcard : (((s.image label)\I).card:ℝ≥0∞)≤(((d+2)*N+1:ℕ)^(J+1):ℕ) := by
      exact_mod_cast ((Finset.card_le_card Finset.sdiff_subset).trans hcount)
    apply (mul_le_mul_right' hcard _).trans_eq
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    push_cast
    rfl
  have hrootnull : μ (suffixPhysicalCube b o C)ᶜ=0 := by
    rw [measure_compl (suffixPhysicalCube_measurable _ _ _) (measure_ne_top _ _),hroot,measure_univ,tsub_self]
  have hBcompl : Bᶜ⊆(suffixPhysicalCube b o C)ᶜ ∪ (suffixPhysicalCube b o C\A) ∪ (A\B) := by
    intro x hx
    by_cases h:x∈suffixPhysicalCube b o C
    · by_cases ha:x∈A
      · exact Or.inr ⟨ha,hx⟩
      · exact Or.inl (Or.inr ⟨h,ha⟩)
    · exact Or.inl (Or.inl h)
  refine ⟨?_,?_,hw,fun t ht u hu htu=>hXdis t u htu,(Finset.card_filter_le _ _).trans hcount,?_⟩
  · intro t ht
    have hh := (Finset.mem_filter.mp ht).2
    have hpos : 0<(μ (X t)).toReal := (Real.rpow_pos_of_pos hR _).trans_le hh
    refine ⟨hXm _,hXsub _,ENNReal.toReal_pos_iff.mp hpos |>.1,?_⟩
    rw [ENNReal.toReal_inv,←show (R^(-lam))⁻¹=R^lam by rw [Real.rpow_neg hR.le,inv_inv]]
    exact (inv_le_inv₀ hpos (Real.rpow_pos_of_pos hR _)).2 hh
  · intro t ht
    obtain ⟨ref,href,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    exact ⟨ref,href,he,by simp [X,label,he,FrostmanCube.actualRegularClassLeaves]⟩
  · calc
      _ ≤ μ ((suffixPhysicalCube b o C)ᶜ ∪ (suffixPhysicalCube b o C\A) ∪ (A\B)) := measure_mono hBcompl
      _ ≤ μ ((suffixPhysicalCube b o C)ᶜ ∪ (suffixPhysicalCube b o C\A))+μ (A\B) := measure_union_le _ _
      _ ≤ (μ (suffixPhysicalCube b o C)ᶜ+μ (suffixPhysicalCube b o C\A))+μ (A\B) := add_le_add_right (measure_union_le _ _) _
      _ ≤ ENNReal.ofReal (R^(-2:ℝ))+ENNReal.ofReal ((((d+2)*N+1:ℕ):ℝ)^(J+1)*R^(-lam)) := by
        rw [hrootnull,zero_add]
        exact add_le_add hAloss hBloss
      _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
end
end Falconer
