import Falconer.RadialActualOneScaleTwoSided

/-! Instantiate the abstract three-level contact tree by actual full
half-open Frostman cells. The index type is independent of the selected
depths and of the resolution N; all invalid indices are empty terminal
nodes. Thus the same index type works across all labelled classes and
all resolutions. -/
namespace Falconer
noncomputable section
open Set MeasureTheory
variable {d : ℕ}

abbrev RadialGridNode (d : ℕ) := ℕ × List (Fin d → Bool)

def radialGridValid (lv : ℕ → ℕ) (n : RadialGridNode d) : Prop :=
  n.1 ≤ 3 ∧ n.2.length = lv n.1

def radialGridDepth (lv : ℕ → ℕ) (n : RadialGridNode d) : ℕ := by
  classical
  exact if radialGridValid lv n then n.1 else 0

def radialGridCell (C : FrostmanCube d) (lv : ℕ → ℕ) (n : RadialGridNode d) :
    Set (Fin d → ℝ) := by
  classical
  exact if radialGridValid lv n then (C.descend n.2).carrier else ∅

def radialGridParents (lv : ℕ → ℕ) (k : ℕ) : Finset (RadialGridNode d) :=
  (FrostmanCube.frontier (lv (k+1)) []).image (fun p => (k+1,p))

def radialGridChildren (lv : ℕ → ℕ) (n : RadialGridNode d) : Finset (RadialGridNode d) := by
  classical
  exact if radialGridValid lv n ∧ 0<n.1 then
    (FrostmanCube.frontier (lv (n.1-1)-lv n.1) n.2).image (fun p => (n.1-1,p))
  else ∅

theorem radialGridChildren_spec (lv : ℕ → ℕ)
    (hmono : ∀ k < 3, lv (k+1) ≤ lv k)
    {n j : RadialGridNode d} (hj : j ∈ radialGridChildren lv n) :
    radialGridValid lv n ∧ 0<n.1 ∧ j.1=n.1-1 ∧ radialGridValid lv j ∧
      ∃ t, j.2=n.2++t := by
  classical
  unfold radialGridChildren at hj
  split at hj
  · rename_i hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨t,ht,rfl⟩ := (FrostmanCube.frontier_spec _).mp hp
    obtain ⟨⟨hn3,hnl⟩,hnpos⟩ := hn
    have hm := hmono (n.1-1) (by omega)
    have he : n.1-1+1=n.1 := by omega
    rw [he] at hm
    refine ⟨⟨hn3,hnl⟩,hnpos,rfl,⟨by omega,?_⟩,t,rfl⟩
    simp only [List.length_append]
    omega
  · simp at hj

theorem radialGridDepth_eq {lv : ℕ → ℕ} {n : RadialGridNode d}
    (k : ℕ) (hk : radialGridDepth lv n = k+1) :
    radialGridValid lv n ∧ n.1=k+1 := by
  classical
  unfold radialGridDepth at hk
  split at hk
  · exact ⟨by assumption,hk⟩
  · omega

/-- Concrete true half-open source tree with physical depths lv(3)=0,
lv(2)=j, lv(1)=k, lv(0)=N. -/
def radialFrostmanContactTree (C : FrostmanCube d) (lv : ℕ → ℕ)
    (hzero : lv 3 = 0) (hmono : ∀ k < 3, lv (k+1) ≤ lv k) :
    RadialActualClassTree (Fin d → ℝ) (RadialGridNode d) := by
  classical
  refine ⟨radialGridCell C lv,radialGridParents lv,radialGridChildren lv,radialGridDepth lv,
    (3,[]),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [radialGridDepth,radialGridValid,hzero]
  · intro n
    unfold radialGridDepth
    split
    · exact (show radialGridValid lv n from by assumption).1
    · omega
  · intro n
    unfold radialGridCell
    split
    · exact (C.descend n.2).carrier_measurable
    · exact MeasurableSet.empty
  · intro k hk n hn
    obtain ⟨hval,he⟩ := radialGridDepth_eq k hn
    apply Finset.mem_image.mpr
    refine ⟨n.2,(FrostmanCube.frontier_spec _).mpr ⟨n.2,?_,rfl⟩,?_⟩
    · rw [← he]; exact hval.2
    · exact Prod.ext he.symm rfl
  · intro k hk n hn j hj hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have hpl : p.length=lv (k+1) := by
      obtain ⟨t,ht,rfl⟩ := (FrostmanCube.frontier_spec _).mp hp
      simpa using ht
    have hql : q.length=lv (k+1) := by
      obtain ⟨t,ht,rfl⟩ := (FrostmanCube.frontier_spec _).mp hq
      simpa using ht
    have hpv : radialGridValid lv (k+1,p) := ⟨by omega,hpl⟩
    have hqv : radialGridValid lv (k+1,q) := ⟨by omega,hql⟩
    change Disjoint (radialGridCell C lv (k+1,p)) (radialGridCell C lv (k+1,q))
    simp only [radialGridCell,hpv,hqv,if_true]
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (Prod.ext rfl (C.descend_eq_of_mem p q (hpl.trans hql.symm) hx hy))
  · intro k n hn j hj
    obtain ⟨hnv,he⟩ := radialGridDepth_eq k hn
    obtain ⟨_,_,hje,hjv,_⟩ := radialGridChildren_spec lv hmono hj
    simp [radialGridDepth,hjv,hje,he]
  · intro n j hj
    obtain ⟨hnv,_,_,hjv,t,he⟩ := radialGridChildren_spec lv hmono hj
    simp only [radialGridCell,hnv,hjv,if_true,he,FrostmanCube.descend_append]
    exact (C.descend n.2).descend_subset t
  · intro k n hn x hx
    obtain ⟨hnv,he⟩ := radialGridDepth_eq k hn
    have hnpos : 0<n.1 := by omega
    have hm := hmono k (by have hh := hnv.1; omega)
    have hx' : x ∈ (C.descend n.2).carrier := by simpa [radialGridCell,hnv] using hx
    obtain ⟨t,ht,htx⟩ := (C.descend n.2).exists_descend hx' (lv k-lv (k+1))
    let j : RadialGridNode d := (k,n.2++t)
    have hjv : radialGridValid lv j := by
      refine ⟨by have hh := hnv.1; dsimp [j]; omega,?_⟩
      have hnl := hnv.2
      rw [he] at hnl
      change (n.2++t).length=lv k
      simp only [List.length_append,hnl,ht]
      omega
    refine mem_iUnion₂.mpr ⟨j,?_,?_⟩
    · unfold radialGridChildren
      rw [if_pos ⟨hnv,hnpos⟩]
      apply Finset.mem_image.mpr
      refine ⟨n.2++t,(FrostmanCube.frontier_spec _).mpr ⟨t,?_,rfl⟩,?_⟩
      · simpa [he] using ht
      · simp [j,he]
    · simpa [radialGridCell,hjv,j,FrostmanCube.descend_append] using htx
  · intro n j hj k hk hne
    obtain ⟨_,_,hje,hjv,_⟩ := radialGridChildren_spec lv hmono hj
    obtain ⟨_,_,hke,hkv,_⟩ := radialGridChildren_spec lv hmono hk
    change Disjoint (radialGridCell C lv j) (radialGridCell C lv k)
    simp only [radialGridCell,hjv,hkv,if_true]
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hjl := hjv.2
    have hkl := hkv.2
    rw [hje] at hjl
    rw [hke] at hkl
    exact hne (Prod.ext (hje.trans hke.symm)
      (C.descend_eq_of_mem j.2 k.2 (hjl.trans hkl.symm) hx hy))

theorem radialFrostmanContactTree_root (C : FrostmanCube d) (lv : ℕ → ℕ)
    (hzero : lv 3 = 0) (hmono : ∀ k < 3, lv (k+1) ≤ lv k) :
    (radialFrostmanContactTree C lv hzero hmono).cell
      (radialFrostmanContactTree C lv hzero hmono).root = C.carrier := by
  simp [radialFrostmanContactTree,radialGridCell,radialGridValid,hzero,FrostmanCube.descend]

theorem radialOriginalClasses_cover (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool))) :
    (⋃ L ∈ P.image (C.radialOriginalLabel μ R step depths),
      C.radialOriginalClass μ R step depths P L) = ⋃ p ∈ P, (C.descend p).carrier := by
  classical
  ext x
  simp only [FrostmanCube.radialOriginalClass,Set.mem_iUnion,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨L,_,p,⟨hp,_⟩,hx⟩
    exact ⟨p,hp,hx⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨_,⟨p,hp,rfl⟩,p,⟨hp,rfl⟩,hx⟩

theorem radialOriginalClasses_root (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool))) (L : List ℕ) :
    C.radialOriginalClass μ R step depths P L ⊆ C.carrier := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
  exact C.descend_subset p hx

/-- Selected physical dyadic depths at the three contacts. -/
def radialFrostmanContactLevels (j k N : ℕ) : ℕ → ℕ
  | 0 => N
  | 1 => k
  | 2 => j
  | _ => 0

theorem radialFrostmanContactLevels_antitone (j k N : ℕ) (hjk : j ≤ k) (hkN : k ≤ N) :
    ∀ i < 3, radialFrostmanContactLevels j k N (i+1) ≤ radialFrostmanContactLevels j k N i := by
  intro i hi
  interval_cases i <;> simp [radialFrostmanContactLevels,hjk,hkN]

/-- Concrete selected-depth tree with root source cube, actual full
half-open cells at depths 0,j,k,N. -/
def radialFrostmanContactTree_of_depths (C : FrostmanCube d) (j k N : ℕ)
    (hjk : j ≤ k) (hkN : k ≤ N) :
    RadialActualClassTree (Fin d → ℝ) (RadialGridNode d) :=
  radialFrostmanContactTree C (radialFrostmanContactLevels j k N) rfl
    (radialFrostmanContactLevels_antitone j k N hjk hkN)

theorem radialFrostmanContactTree_of_depths_root (C : FrostmanCube d) (j k N : ℕ)
    (hjk : j ≤ k) (hkN : k ≤ N) :
    (radialFrostmanContactTree_of_depths C j k N hjk hkN).cell
      (radialFrostmanContactTree_of_depths C j k N hjk hkN).root = C.carrier :=
  radialFrostmanContactTree_root C (radialFrostmanContactLevels j k N) rfl
    (radialFrostmanContactLevels_antitone j k N hjk hkN)

/-- Child diameters are those of the actual full half-open cube of the
selected physical depth. Invalid nodes are never children. -/
theorem radialGridChildren_physicalDepth (lv : ℕ → ℕ)
    (hmono : ∀ k < 3, lv (k+1) ≤ lv k)
    {n j : RadialGridNode d} {k : ℕ} (hn : radialGridDepth lv n=k+1)
    (hj : j ∈ radialGridChildren lv n) :
    j.2.length = lv k ∧ radialGridValid lv j := by
  obtain ⟨_,he⟩ := radialGridDepth_eq k hn
  obtain ⟨_,_,hje,hjv,_⟩ := radialGridChildren_spec lv hmono hj
  refine ⟨?_,hjv⟩
  have hh := hjv.2
  rw [hje,he,add_tsub_cancel_right] at hh
  exact hh

theorem radialOriginalClasses_pairwise (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool)))
    (N : ℕ) (hlen : ∀ p ∈ P, p.length=N) :
    PairwiseDisjoint (↑(P.image (C.radialOriginalLabel μ R step depths)) : Set (List ℕ))
      (C.radialOriginalClass μ R step depths P) := by
  intro L _ K _ hne
  exact C.radialOriginalClass_disjoint μ R step depths P N hlen hne

end
end Falconer
