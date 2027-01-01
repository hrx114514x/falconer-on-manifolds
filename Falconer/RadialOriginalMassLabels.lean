import Falconer.RadialAncestryEnvelope
import Falconer.RegularClassCounting
import Falconer.RegularConditionalFrostman

/-! The radial proof's labels record original cube mass at sampled depths.
They are neither the analytic label tree nor labels of a pruned measure. -/
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace Falconer
namespace FrostmanCube

noncomputable section

variable {d : ℕ}

/-- Original mass of the ancestor of a terminal address at depth j. -/
def radialAncestorMass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (p : List (Fin d → Bool)) (j : ℕ) : ℝ :=
  μ.real (C.descend (p.take j)).carrier

theorem radialAncestorMass_anti (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (p : List (Fin d → Bool)) :
    Antitone (C.radialAncestorMass μ p) := by
  intro i j hij
  unfold radialAncestorMass
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  have he : (p.take j).take i = p.take i := by simp [List.take_take, Nat.min_eq_left hij]
  have he' := List.take_append_drop i (p.take j)
  rw [he] at he'
  rw [← he', descend_append]
  exact descend_subset _ _

theorem radialAncestorMass_nonneg (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (p : List (Fin d → Bool)) (j : ℕ) : 0 ≤ C.radialAncestorMass μ p j := by
  exact measureReal_nonneg

theorem radialAncestorMass_le_one (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (p : List (Fin d → Bool)) (j : ℕ) :
    C.radialAncestorMass μ p j ≤ 1 := by
  calc
    _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp

theorem radialAncestorMass_leaf (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (p : List (Fin d → Bool)) : C.radialAncestorMass μ p p.length =
      μ.real (C.descend p).carrier := by
  simp [radialAncestorMass]

theorem radialAncestorMass_root (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (p : List (Fin d → Bool)) : C.radialAncestorMass μ p 0 = μ.real C.carrier := by
  simp [radialAncestorMass,descend]

/-- Quantize actual normalized log mass into a mesh bin of width step.
For R=2^N and step=1/N this is floor(-log_2(original cube mass)). -/
def radialMassBin (R step mass : ℝ) : ℕ :=
  ⌊ancestryLogMass R mass / step⌋₊

theorem radialMassBin_eq_close (R step a b : ℝ) (hR : 1<R) (hstep : 0<step)
    (ha : 0<a) (hb : 0<b) (ha1 : a≤1) (hb1 : b≤1)
    (heq : radialMassBin R step a = radialMassBin R step b) :
    |ancestryLogMass R a-ancestryLogMass R b| ≤ step := by
  have ha' := div_nonneg (ancestryLogMass_nonneg R a hR ha ha1) hstep.le
  have hb' := div_nonneg (ancestryLogMass_nonneg R b hR hb hb1) hstep.le
  have hal := Nat.floor_le ha'
  have hbl := Nat.floor_le hb'
  have hau := Nat.lt_floor_add_one (ancestryLogMass R a / step)
  have hbu := Nat.lt_floor_add_one (ancestryLogMass R b / step)
  change ⌊ancestryLogMass R a / step⌋₊ = ⌊ancestryLogMass R b / step⌋₊ at heq
  rw [heq] at hal hau
  rw [le_div_iff₀ hstep] at hal hbl
  rw [div_lt_iff₀ hstep] at hau hbu
  rw [abs_le]
  constructor <;> linarith

theorem radialMassBin_upper (R step a : ℝ) (B : ℕ) (hR : 1<R)
    (hstep : 0<step) (ha : 0<a)
    (h : R^(-((B:ℝ)*step)) ≤ a) : radialMassBin R step a ≤ B := by
  unfold radialMassBin
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hstep]
  have hR0 : 0<R := by linarith
  have hp := Real.rpow_pos_of_pos hR0 (-((B:ℝ)*step))
  have hlog := (Real.log_le_log_iff hp ha).2 h
  rw [Real.log_rpow hR0] at hlog
  rw [ancestryLogMass, div_le_iff₀ (Real.log_pos hR)]
  linarith

/-- The actual sampled label is a list with one entry per chosen depth. -/
def radialOriginalLabel (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (p : List (Fin d → Bool)) : List ℕ :=
  depths.map fun j => radialMassBin R step (C.radialAncestorMass μ p j)

theorem radialOriginalLabel_length (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (p : List (Fin d → Bool)) :
    (C.radialOriginalLabel μ R step depths p).length=depths.length := by
  simp [radialOriginalLabel]

private theorem radial_map_eq_at_mem {α β : Type*} (xs : List α) (f g : α → β)
    (heq : xs.map f=xs.map g) (x : α) (hx : x ∈ xs) : f x=g x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.map_cons,List.cons.injEq] at heq
    rcases List.mem_cons.mp hx with h|h
    · rw [h]; exact heq.1
    · exact ih heq.2 h

theorem radialOriginalLabel_sample_close (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (R step : ℝ) (hR : 1<R) (hstep : 0<step) (depths : List ℕ)
    (p q : List (Fin d → Bool))
    (hposp : ∀ j ∈ depths, 0<C.radialAncestorMass μ p j)
    (hposq : ∀ j ∈ depths, 0<C.radialAncestorMass μ q j)
    (heq : C.radialOriginalLabel μ R step depths p =
      C.radialOriginalLabel μ R step depths q) (j : ℕ) (hj : j ∈ depths) :
    |ancestryLogMass R (C.radialAncestorMass μ p j) -
      ancestryLogMass R (C.radialAncestorMass μ q j)| ≤ step := by
  exact radialMassBin_eq_close R step _ _ hR hstep (hposp j hj) (hposq j hj)
    (C.radialAncestorMass_le_one μ p j) (C.radialAncestorMass_le_one μ q j)
    (radial_map_eq_at_mem depths _ _ heq j hj)

/-- Label count from the full original ancestor masses. A threshold on each
original occupied terminal cell suffices, since all its ancestors contain it. -/
theorem radialOriginalLabel_card (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (R step : ℝ) (hR : 1<R) (hstep : 0<step) (B : ℕ)
    (depths : List ℕ) (P : Finset (List (Fin d → Bool)))
    (hdepth : ∀ p ∈ P, ∀ j ∈ depths, j≤p.length)
    (hweight : ∀ p ∈ P, R^(-((B:ℝ)*step)) ≤ μ.real (C.descend p).carrier) :
    (P.image (C.radialOriginalLabel μ R step depths)).card ≤ (B+1)^depths.length := by
  apply regular_label_image_card
  · intro p hp
    exact C.radialOriginalLabel_length μ R step depths p
  · intro p hp b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have hmass : R^(-((B:ℝ)*step)) ≤ C.radialAncestorMass μ p j := by
      calc
        _ ≤ μ.real (C.descend p).carrier := hweight p hp
        _ = C.radialAncestorMass μ p p.length := (C.radialAncestorMass_leaf μ p).symm
        _ ≤ _ := C.radialAncestorMass_anti μ p (hdepth p hp j hj)
    have hR0 : 0<R := by linarith
    have hpos := (Real.rpow_pos_of_pos hR0 (-((B:ℝ)*step))).trans_le hmass
    exact Nat.lt_succ_of_le (radialMassBin_upper R step _ B hR hstep hpos hmass)

/-- The class contains full original cells of the selected addresses, not just
surviving witnesses. Any further witness deletion leaves its measure unchanged. -/
def radialOriginalClass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool))) (L : List ℕ) :
    Set (Fin d → ℝ) :=
  ⋃ p ∈ P.filter (fun p => C.radialOriginalLabel μ R step depths p = L),
    (C.descend p).carrier

theorem radialOriginalClass_measurable (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool))) (L : List ℕ) :
    MeasurableSet (C.radialOriginalClass μ R step depths P L) := by
  unfold radialOriginalClass
  exact Finset.measurableSet_biUnion _ (fun p _ => (C.descend p).carrier_measurable)

theorem radialOriginalClass_mass (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool)))
    (N : ℕ) (hlen : ∀ p ∈ P, p.length=N) (L : List ℕ) :
    μ.real (C.radialOriginalClass μ R step depths P L) =
      ∑ p ∈ P.filter (fun p => C.radialOriginalLabel μ R step depths p=L),
        μ.real (C.descend p).carrier := by
  unfold radialOriginalClass
  let Q := P.filter (fun p => C.radialOriginalLabel μ R step depths p=L)
  have hd : (↑Q : Set (List (Fin d → Bool))).PairwiseDisjoint
      (fun p => (C.descend p).carrier) := by
    intro p hp q hq hpq
    change Disjoint (C.descend p).carrier (C.descend q).carrier
    rw [Set.disjoint_left]
    intro x hxp hxq
    exact hpq (C.descend_eq_of_mem p q
      ((hlen p (Finset.mem_filter.mp hp).1).trans (hlen q (Finset.mem_filter.mp hq).1).symm)
      hxp hxq)
  change (μ (⋃ p ∈ Q, (C.descend p).carrier)).toReal = _
  rw [measure_biUnion_finset hd (fun p _ => (C.descend p).carrier_measurable),
    ENNReal.toReal_sum]
  · rfl
  · intro p _
    exact measure_ne_top _ _

theorem radialOriginalClass_disjoint (C : FrostmanCube d) (μ : Measure (Fin d → ℝ))
    (R step : ℝ) (depths : List ℕ) (P : Finset (List (Fin d → Bool)))
    (N : ℕ) (hlen : ∀ p ∈ P, p.length=N) {L K : List ℕ} (hne : L≠K) :
    Disjoint (C.radialOriginalClass μ R step depths P L)
      (C.radialOriginalClass μ R step depths P K) := by
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [radialOriginalClass,Set.mem_iUnion,Finset.mem_filter] at hx hy
  obtain ⟨p,⟨hp,hpL⟩,hxp⟩ := hx
  obtain ⟨q,⟨hq,hqK⟩,hxq⟩ := hy
  have he := C.descend_eq_of_mem p q ((hlen p hp).trans (hlen q hq).symm) hxp hxq
  subst q
  exact hne (hpL.symm.trans hqK)


/-- Same actual sampled label gives physical mass control at every bracketed
depth against the representative's finite original-mass envelope. -/
theorem radialOriginalLabel_bracket_mass (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (R step dim loss gap : ℝ) (hR : 1<R) (hstep : 0<step)
    (hd : 0≤dim) (hloss : 0≤loss) (depths : List ℕ)
    (p q : List (Fin d → Bool)) (N : ℕ) (hN : 0<N)
    (hpl : p.length=N) (hql : q.length=N)
    (hpp : 0<μ.real (C.descend p).carrier)
    (hqp : 0<μ.real (C.descend q).carrier)
    (hchild : ∀ i ≤ N, ∀ j ≤ N, i≤j →
      R^(-(dim*((j:ℝ)/N-(i:ℝ)/N)+loss))*C.radialAncestorMass μ p i ≤
        C.radialAncestorMass μ p j)
    (heq : C.radialOriginalLabel μ R step depths p =
      C.radialOriginalLabel μ R step depths q)
    (l k v : ℕ) (hlk : l≤k) (hkv : k≤v) (hv : v≤N)
    (hl : l ∈ depths) (hvs : v ∈ depths) (hgap : (v:ℝ)/N-(l:ℝ)/N≤gap) :
    let m := dyadicAncestryEnvelope N dim (fun j => ancestryLogMass R (C.radialAncestorMass μ p j))
    R^(-m ((k:ℝ)/N)-(step+dim*gap+2*loss)) ≤ C.radialAncestorMass μ q k ∧
      C.radialAncestorMass μ q k ≤ R^(-m ((k:ℝ)/N)+(step+dim*gap+2*loss)) := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hp : ∀ j, j≤N → 0<C.radialAncestorMass μ p j := by
    intro j hj
    have h := C.radialAncestorMass_anti μ p (show j≤p.length by omega)
    rw [C.radialAncestorMass_leaf μ p] at h
    exact hpp.trans_le h
  have hq : ∀ j, j≤N → 0<C.radialAncestorMass μ q j := by
    intro j hj
    have h := C.radialAncestorMass_anti μ q (show j≤q.length by omega)
    rw [C.radialAncestorMass_leaf μ q] at h
    exact hqp.trans_le h
  have hclose (j : ℕ) (hj : j∈depths) (hjn : j≤N) :
      |ancestryLogMass R (C.radialAncestorMass μ p j) -
        ancestryLogMass R (C.radialAncestorMass μ q j)| ≤ step := by
    apply radialMassBin_eq_close R step _ _ hR hstep (hp j hjn) (hq j hjn)
      (C.radialAncestorMass_le_one μ p j) (C.radialAncestorMass_le_one μ q j)
    exact radial_map_eq_at_mem depths _ _ heq j hj
  let I := Finset.range (N+1)
  let a := fun j : ℕ => (j:ℝ)/N
  let b := fun j => ancestryLogMass R (C.radialAncestorMass μ p j)
  let c := fun j => ancestryLogMass R (C.radialAncestorMass μ q j)
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  have hmem (i : ℕ) : i ∈ I ↔ i≤N := Finset.mem_range_succ_iff
  have hmono (i j : ℕ) (hi : i∈I) (hj : j∈I) (hij : a i≤a j) : b i≤b j := by
    exact ancestryLogMass_antitone R _ _ hR (hp j ((hmem _).mp hj))
      (hp i ((hmem _).mp hi)) (C.radialAncestorMass_anti μ p
      (by exact_mod_cast (div_le_div_iff_of_pos_right hN').mp hij))
  have hcmono (i j : ℕ) (hi : i∈I) (hj : j∈I) (hij : a i≤a j) : c i≤c j := by
    exact ancestryLogMass_antitone R _ _ hR (hq j ((hmem _).mp hj))
      (hq i ((hmem _).mp hi)) (C.radialAncestorMass_anti μ q
      (by exact_mod_cast (div_le_div_iff_of_pos_right hN').mp hij))
  have hchild' (i j : ℕ) (hi : i∈I) (hj : j∈I) (hij : a i≤a j) :
      b j≤b i+dim*(a j-a i)+loss :=
    ancestryLogMass_child R _ _ _ loss hR (hp i ((hmem _).mp hi))
      (hp j ((hmem _).mp hj))
      (hchild i ((hmem _).mp hi) j ((hmem _).mp hj)
        (by exact_mod_cast (div_le_div_iff_of_pos_right hN').mp hij))
  have hbound := ancestryEnvelope_class_at_bracket I hI dim loss step gap a b c hd hloss
    (fun i hi j hj h => hmono i j hi hj h) (fun i hi j hj h => hcmono i j hi hj h)
    (fun i hi j hj h => hchild' i j hi hj h)
    ((hmem l).mpr (hlk.trans (hkv.trans hv))) ((hmem k).mpr (hkv.trans hv)) ((hmem v).mpr hv)
    (show a l≤a k from (div_le_div_iff_of_pos_right hN').mpr (by exact_mod_cast hlk))
    (show a k≤a v from (div_le_div_iff_of_pos_right hN').mpr (by exact_mod_cast hkv))
    hgap (by rw [abs_sub_comm]; exact hclose l hl (hlk.trans (hkv.trans hv)))
    (by rw [abs_sub_comm]; exact hclose v hvs hv)
  exact ancestryLogMass_power_bounds R _ _ _ hR (hq k (hkv.trans hv)) hbound

end
end FrostmanCube
end Falconer
