import Falconer.ActualNamedFarFinalOriginal
import Falconer.ActualNamedFarCoarse

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

/-- Actual larger of the two internal physical separations. -/
def actualFarInternalMax (p : (E×E)×(E×E)) : ℝ :=
  max (dist p.1.1 p.1.2) (dist p.2.1 p.2.2)

theorem actualNamedFarFineUnion_lower
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0<h)
    (k : ℕ) (X Y : Set E) (s₁ s₂ : Finset (Fin d→ℤ))
    (p : (E×E)×(E×E)) (hp : p∈actualNamedFarFineUnion b o₁ o₂ h k X Y s₁ s₂) :
    ((k:ℝ)-2*d)*h < actualFarInternalMax p := by
  obtain ⟨z,hz,hp⟩ := mem_iUnion₂.mp hp
  have hn := (Finset.mem_filter.mp hz).2
  have hnear (o : E) (X : Set E) (i : Fin d→ℤ) (x : E) (hx : x∈nearShellCell b o h X i) :
      dist x (retainedGridCenter b o h i)≤(d:ℝ)*h := by
    have he : x∈renPhysicalCell b (fun j=>b.repr o j) h i :=
      (nearShellAddress_eq_sampleCellAddress b o h x).symm.trans hx.2
    have H := renPhysicalCell_corner_near b (fun j=>b.repr o j) hh i x he
    rwa [renSampleCellCorner_eq_retainedGridCenter,renGraphLift_repr] at H
  have h₁ := hnear o₁ X z.1.1 p.1.1 hp.1.1
  have h₂ := hnear o₁ X z.2.1 p.1.2 hp.1.2
  have h₃ := hnear o₂ Y z.1.2 p.2.1 hp.2.1
  have h₄ := hnear o₂ Y z.2.2 p.2.2 hp.2.2
  change ¬(dist (retainedGridCenter b o₁ h z.1.1) (retainedGridCenter b o₁ h z.2.1) ≤ (k:ℝ)*h ∧
    dist (retainedGridCenter b o₂ h z.1.2) (retainedGridCenter b o₂ h z.2.2) ≤ (k:ℝ)*h) at hn
  rcases not_and_or.mp hn with hs|hs
  · have he := dist_triangle (retainedGridCenter b o₁ h z.1.1) p.1.1 (retainedGridCenter b o₁ h z.2.1)
    have he' := dist_triangle p.1.1 p.1.2 (retainedGridCenter b o₁ h z.2.1)
    rw [dist_comm (retainedGridCenter b o₁ h z.1.1) p.1.1] at he
    have H : ((k:ℝ)-2*d)*h<dist p.1.1 p.1.2 := by linarith [lt_of_not_ge hs]
    exact H.trans_le (le_max_left _ _)
  · have he := dist_triangle (retainedGridCenter b o₂ h z.1.2) p.2.1 (retainedGridCenter b o₂ h z.2.2)
    have he' := dist_triangle p.2.1 p.2.2 (retainedGridCenter b o₂ h z.2.2)
    rw [dist_comm (retainedGridCenter b o₂ h z.1.2) p.2.1] at he
    have H : ((k:ℝ)-2*d)*h<dist p.2.1 p.2.2 := by linarith [lt_of_not_ge hs]
    exact H.trans_le (le_max_right _ _)

def actualFarDyadicBand (j : ℕ) : Set ((E×E)×(E×E)) :=
  {p | (2:ℝ)^(-((j+1:ℕ):ℝ))<actualFarInternalMax p ∧
    actualFarInternalMax p≤(2:ℝ)^(-(j:ℝ))}

theorem actualFarDyadicBand_close (j : ℕ) :
    actualFarDyadicBand (E:=E) j ⊆ actualFarCoarseClose 1 ((2:ℝ)^(-(j:ℝ))) := by
  intro p hp
  exact ⟨by simpa using (le_max_left (dist p.1.1 p.1.2) (dist p.2.1 p.2.2)).trans hp.2,
    by simpa using (le_max_right (dist p.1.1 p.1.2) (dist p.2.1 p.2.2)).trans hp.2⟩

theorem actualFarDyadicBand_disjoint (B : Finset ℕ) :
    Set.PairwiseDisjoint (↑B) (actualFarDyadicBand (E:=E)) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne hij with h|h
  · have hpow : (2:ℝ)^(-(j:ℝ))≤(2:ℝ)^(-((i+1:ℕ):ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast (by omega : i + 1 ≤ j)))
    exact (not_lt_of_ge (hq.2.trans hpow)) hp.1
  · have hpow : (2:ℝ)^(-(i:ℝ))≤(2:ℝ)^(-((j+1:ℕ):ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (by exact_mod_cast (by omega : j + 1 ≤ i)))
    exact (not_lt_of_ge (hp.2.trans hpow)) hq.1

theorem actualFarDyadicBand_measurable (j : ℕ) : MeasurableSet (actualFarDyadicBand (E:=E) j) := by
  have hm : Measurable (actualFarInternalMax (E:=E)) := by unfold actualFarInternalMax; fun_prop
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- The actual finite band list covers an original far tuple whenever
its larger internal separation lies in the explicit dyadic range. -/
theorem actualFarDyadicBand_cover (a t : ℕ) (hat : a≤t)
    (p : (E×E)×(E×E))
    (hlo : (2:ℝ)^(-((t+1:ℕ):ℝ))<actualFarInternalMax p)
    (hhi : actualFarInternalMax p≤(2:ℝ)^(-(a:ℝ))) :
    p∈⋃ j∈Finset.Icc a t,actualFarDyadicBand j := by
  let Q : Finset ℕ := (Finset.Icc a t).filter fun j : ℕ => actualFarInternalMax p≤(2:ℝ)^(-(j:ℝ))
  have hQ : Q.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hat⟩,hhi⟩⟩
  let j : ℕ := Q.max' hQ
  have hj := Finset.mem_filter.mp (Finset.max'_mem Q hQ)
  refine mem_iUnion₂.mpr ⟨j,hj.1,?_,hj.2⟩
  by_contra! hn
  have hja : a≤j := (Finset.mem_Icc.mp hj.1).1
  have hjt : j≤t := (Finset.mem_Icc.mp hj.1).2
  by_cases he : j=t
  · exact (not_le_of_gt (by simpa only [he] using hlo)) hn
  · have hmem : j+1∈Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩
    have hmax := Finset.le_max' Q (j+1) hmem
    omega

end
end Falconer
