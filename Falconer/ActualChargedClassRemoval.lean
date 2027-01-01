import Falconer.ActualDirectionTestRemoval
import Falconer.ActualChargedClassLaw
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section

/-- Original class-wise bad fibres. The first endpoint's original
class mass weights the sum; only the number of opposite endpoint
classes and descriptors is charged, as required by §6. -/
theorem charged_bad_class_fibres {X Y I J L : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (I₀ : Finset I) (J₀ : Finset J) (C : I→Set X)
    (hC : ∀ i∈I₀,MeasurableSet (C i))
    (hdis : ∀ i∈I₀,∀ j∈I₀,i≠j→Disjoint (C i) (C j))
    (tests : I→J→Finset L) (K : ℕ)
    (hK : ∀ i∈I₀,∀ j∈J₀,(tests i j).card≤K)
    (bad : I→J→L→Set (X×Y))
    (hbad : ∀ i∈I₀,∀ j∈J₀,∀ l∈tests i j,MeasurableSet (bad i j l))
    (η : ℝ≥0∞)
    (hfib : ∀ i∈I₀,∀ j∈J₀,∀ l∈tests i j,∀ x∈C i,
      ν {y | (x,y)∈bad i j l}≤η) :
    (μ.prod ν) (⋃ i∈I₀, ⋃ j∈J₀, ⋃ l∈tests i j, (C i×ˢuniv)∩bad i j l) ≤
      μ univ*(J₀.card:ℝ≥0∞)*(K:ℝ≥0∞)*η := by
  classical
  have hμsum : ∑ i∈I₀,μ (C i)≤μ univ := by
    rw [←measure_biUnion_finset hdis hC]
    exact measure_mono (subset_univ _)
  have hsingle (i:I) (hi:i∈I₀) (j:J) (hj:j∈J₀) (l:L) (hl:l∈tests i j) :
      (μ.prod ν) ((C i×ˢuniv)∩bad i j l)≤μ (C i)*η := by
    rw [Measure.prod_apply (((hC i hi).prod MeasurableSet.univ).inter (hbad i hi j hj l hl))]
    calc
      _ ≤ ∫⁻ x, (C i).indicator (fun _=>η) x ∂μ := by
        apply lintegral_mono
        intro x
        by_cases hx : x∈C i
        · rw [indicator_of_mem hx]
          exact (measure_mono (fun y hy=>hy.2)).trans (hfib i hi j hj l hl x hx)
        · rw [indicator_of_not_mem hx]
          have he : {y | (x,y)∈(C i×ˢuniv)∩bad i j l}=∅ := by
            ext y
            simp [hx]
          change ν {y | (x,y)∈(C i×ˢuniv)∩bad i j l}≤0
          rw [he,measure_empty]
      _ = _ := by rw [lintegral_indicator (hC i hi),lintegral_const,
        Measure.restrict_apply_univ,mul_comm]
  calc
    _ ≤ ∑ i∈I₀, (μ.prod ν) (⋃ j∈J₀,⋃ l∈tests i j,(C i×ˢuniv)∩bad i j l) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ i∈I₀,∑ j∈J₀,(μ.prod ν) (⋃ l∈tests i j,(C i×ˢuniv)∩bad i j l) :=
      Finset.sum_le_sum (fun i hi=>measure_biUnion_finset_le _ _)
    _ ≤ ∑ i∈I₀,∑ j∈J₀,∑ l∈tests i j,(μ.prod ν) ((C i×ˢuniv)∩bad i j l) :=
      Finset.sum_le_sum (fun i hi=>Finset.sum_le_sum (fun j hj=>measure_biUnion_finset_le _ _))
    _ ≤ ∑ i∈I₀,∑ j∈J₀,∑ l∈tests i j,μ (C i)*η :=
      Finset.sum_le_sum (fun i hi=>Finset.sum_le_sum (fun j hj=>Finset.sum_le_sum (fun l hl=>hsingle i hi j hj l hl)))
    _ ≤ ∑ i∈I₀,∑ j∈J₀,(K:ℝ≥0∞)*(μ (C i)*η) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_right' (by exact_mod_cast hK i hi j hj) _
    _ = (∑ i∈I₀,μ (C i))*J₀.card*K*η := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ac_rfl
    _ ≤ _ := by gcongr

/-- The original endpoint class discards are paid once before the
original fibre test losses; no independence between the good relation
and the classes is required. -/
theorem charged_class_discard_mass {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set X) (B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (G : Set (X×Y)) :
    (μ.prod ν) (G\(A×ˢB))≤μ Aᶜ*ν univ+μ univ*ν Bᶜ := by
  have H : G\(A×ˢB)⊆(Aᶜ×ˢuniv)∪(univ×ˢBᶜ) := by
    intro p hp
    by_cases h : p.1∈A
    · right
      exact ⟨mem_univ _,fun hB=>hp.2 ⟨h,hB⟩⟩
    · left
      exact ⟨h,mem_univ _⟩
  exact (measure_mono H).trans ((measure_union_le _ _).trans_eq (by rw [Measure.prod_prod,Measure.prod_prod]))
/-- Assemble the true two-sided bad-test deletion and original class
discards. Each endpoint pays only the number of opposite classes. The
good set is measurable and is a literal subset of the prepared filter. -/
theorem charged_two_sided_good_set {X Y I J L L' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (I₀ : Finset I) (J₀ : Finset J) (C : I→Set X) (D : J→Set Y)
    (hC : ∀ i∈I₀,MeasurableSet (C i)) (hD : ∀ j∈J₀,MeasurableSet (D j))
    (hCdis : ∀ i∈I₀,∀ j∈I₀,i≠j→Disjoint (C i) (C j))
    (hDdis : ∀ i∈J₀,∀ j∈J₀,i≠j→Disjoint (D i) (D j))
    (tests : I→J→Finset L) (tests' : J→I→Finset L') (K K' : ℕ)
    (hK : ∀ i∈I₀,∀ j∈J₀,(tests i j).card≤K)
    (hK' : ∀ j∈J₀,∀ i∈I₀,(tests' j i).card≤K')
    (bad : I→J→L→Set (X×Y)) (bad' : J→I→L'→Set (Y×X))
    (hbad : ∀ i∈I₀,∀ j∈J₀,∀ l∈tests i j,MeasurableSet (bad i j l))
    (hbad' : ∀ j∈J₀,∀ i∈I₀,∀ l∈tests' j i,MeasurableSet (bad' j i l))
    (η η' : ℝ≥0∞)
    (hfib : ∀ i∈I₀,∀ j∈J₀,∀ l∈tests i j,∀ x∈C i,
      ν {y | (x,y)∈bad i j l}≤η)
    (hfib' : ∀ j∈J₀,∀ i∈I₀,∀ l∈tests' j i,∀ y∈D j,
      μ {x | (y,x)∈bad' j i l}≤η')
    (S : Set (X×Y)) (hS : MeasurableSet S) :
    ∃ G : Set (X×Y), MeasurableSet G ∧ G⊆S ∧
      (∀ p∈G, ∃ i∈I₀,∃ j∈J₀,p.1∈C i ∧ p.2∈D j ∧
        (∀ l∈tests i j,p∉bad i j l) ∧ (∀ l∈tests' j i,p.swap∉bad' j i l)) ∧
      (μ.prod ν) (S\G)≤
        μ (⋃ i∈I₀,C i)ᶜ+ν (⋃ j∈J₀,D j)ᶜ+
        (J₀.card:ℝ≥0∞)*(K:ℝ≥0∞)*η+(I₀.card:ℝ≥0∞)*(K':ℝ≥0∞)*η' := by
  let A := ⋃ i∈I₀,C i
  let B := ⋃ j∈J₀,D j
  let H := ⋃ i∈I₀,⋃ j∈J₀,⋃ l∈tests i j,(C i×ˢuniv)∩bad i j l
  let H' := ⋃ j∈J₀,⋃ i∈I₀,⋃ l∈tests' j i,(D j×ˢuniv)∩bad' j i l
  let G := (S∩(A×ˢB))\(H∪Prod.swap ⁻¹' H')
  have hA : MeasurableSet A := I₀.measurableSet_biUnion hC
  have hB : MeasurableSet B := J₀.measurableSet_biUnion hD
  have hH : MeasurableSet H := I₀.measurableSet_biUnion (fun i hi=>
    J₀.measurableSet_biUnion (fun j hj=>(tests i j).measurableSet_biUnion
      (fun l hl=>((hC i hi).prod MeasurableSet.univ).inter (hbad i hi j hj l hl))))
  have hH' : MeasurableSet H' := J₀.measurableSet_biUnion (fun j hj=>
    I₀.measurableSet_biUnion (fun i hi=>(tests' j i).measurableSet_biUnion
      (fun l hl=>((hD j hj).prod MeasurableSet.univ).inter (hbad' j hj i hi l hl))))
  refine ⟨G,(hS.inter (hA.prod hB)).diff (hH.union (measurable_swap hH')),fun _ hp=>hp.1.1,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,hpC⟩ := mem_iUnion₂.mp hp.1.2.1
    obtain ⟨j,hj,hpD⟩ := mem_iUnion₂.mp hp.1.2.2
    refine ⟨i,hi,j,hj,hpC,hpD,?_,?_⟩
    · intro l hl hb
      exact hp.2 (Or.inl (mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,
        mem_iUnion₂.mpr ⟨l,hl,⟨⟨hpC,mem_univ _⟩,hb⟩⟩⟩⟩))
    · intro l hl hb
      exact hp.2 (Or.inr (mem_iUnion₂.mpr ⟨j,hj,mem_iUnion₂.mpr ⟨i,hi,
        mem_iUnion₂.mpr ⟨l,hl,⟨⟨hpD,mem_univ _⟩,hb⟩⟩⟩⟩))
  · have HH := charged_bad_class_fibres μ ν I₀ J₀ C hC hCdis tests K hK bad hbad η hfib
    have HH' := charged_bad_class_fibres ν μ J₀ I₀ D hD hDdis tests' K' hK' bad' hbad' η' hfib'
    simp only [measure_univ,one_mul] at HH HH'
    have hswap : (μ.prod ν) (Prod.swap ⁻¹' H')=(ν.prod μ) H' := by
      rw [←Measure.map_apply measurable_swap hH',Measure.prod_swap]
    have hsub : S\G⊆(S\(A×ˢB))∪H∪(Prod.swap ⁻¹' H') := by
      intro p hp
      by_cases hAB : p∈A×ˢB
      · by_cases hH0 : p∈H
        · exact Or.inl (Or.inr hH0)
        · right
          by_contra h'
          exact hp.2 ⟨⟨hp.1,hAB⟩,fun hU=>hU.elim hH0 h'⟩
      · exact Or.inl (Or.inl ⟨hp.1,hAB⟩)
    have HD := charged_class_discard_mass μ ν A B hA hB S
    simp only [measure_univ,mul_one,one_mul] at HD
    calc
      _ ≤ (μ.prod ν) (S\(A×ˢB))+(μ.prod ν) H+(μ.prod ν) (Prod.swap ⁻¹' H') :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
      _ ≤ _ := by
        rw [hswap]
        exact add_le_add (add_le_add HD HH) HH'

/-- Quantitative power-small loss after class and descriptor counts.
Both finite class/descriptor cardinal losses are small relative to
the fixed bad-fibre exponent. The two class discards and removed
cap-controlled mass are accounted for separately. -/
theorem charged_class_test_power_loss {R σ : ℝ} (hR : 1≤R) (hσ : 0≤σ)
    (I J K K' : ℕ) (hI : (I:ℝ)≤R^(σ/4)) (hJ : (J:ℝ)≤R^(σ/4))
    (hK : (K:ℝ)≤R^(σ/4)) (hK' : (K':ℝ)≤R^(σ/4))
    (di dj dc η η' : ℝ≥0∞)
    (hdi : di≤ENNReal.ofReal (R^(-σ/2))) (hdj : dj≤ENNReal.ofReal (R^(-σ/2)))
    (hdc : dc≤ENNReal.ofReal (R^(-σ/2)))
    (hη : η≤ENNReal.ofReal (R^(-σ))) (hη' : η'≤ENNReal.ofReal (R^(-σ))) :
    dc+di+dj+(J:ℝ≥0∞)*K*η+(I:ℝ≥0∞)*K'*η'≤ENNReal.ofReal (5*R^(-σ/2)) := by
  have hp : 0<R := by linarith
  have hmul (a b : ℕ) (ha : (a:ℝ)≤R^(σ/4)) (hb : (b:ℝ)≤R^(σ/4))
      (e:ℝ≥0∞) (he : e≤ENNReal.ofReal (R^(-σ))) :
      (a:ℝ≥0∞)*b*e≤ENNReal.ofReal (R^(-σ/2)) := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_natCast]
    refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) (ENNReal.ofReal_le_ofReal hb)) he).trans ?_
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←Real.rpow_add hp,←Real.rpow_add hp]
    rw [show σ/4+σ/4+ -σ= -σ/2 by ring]
  have ha := hmul J K hJ hK η hη
  have hb := hmul I K' hI hK' η' hη'
  refine (add_le_add (add_le_add (add_le_add (add_le_add hdc hdi) hdj) ha) hb).trans ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  exact le_rfl

end
end Falconer
