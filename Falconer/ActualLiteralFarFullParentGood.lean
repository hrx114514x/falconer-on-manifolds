import Falconer.ActualLiteralFarClassCellPos
import Falconer.ActualLiteralFarWitnessSep
import Falconer.ActualLiteralFarWitnessUpper

open Set MeasureTheory Metric Filter
open scoped ENNReal
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d N : ℕ}

/-- The active accepted class witness and the actual close coarse
witness certify the entire descendant physical pair, not merely the
measured class. Uniform root metric comparison supplies the same
fixed constants needed by the positive suffix and low/high rules.
Only the witness, not the rest of either full cube, is required to
belong to the occupied measured class. -/
theorem actualLiteralFar_full_parent_good
    (μ : Measure E) [IsFiniteMeasure μ]
    (basis : OrthonormalBasis (Fin d) ℝ E) (origin : E) (cube : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (b : ℕ) (hb : b≤N)
    (P Q : List (Fin d→Bool)) (hP : P.length=b) (hQ : Q.length=b)
    (mProf : ℕ→ℝ) (err : ℝ)
    (hLower : ∀ u:bCanonicalOccupiedPrefixes leaves b,
      ENNReal.ofReal (((2:ℝ)^N)^(-mProf b-err))≤μ (SuffixParent basis origin cube u.val))
    (Z : Set E) (hRoot : suffixPhysicalCube basis origin cube⊆Z)
    (D : E×E→ℝ) (c m M L : ℝ) (hc : 0 < c) (hm : 0 < m) (hM : 0 < M) (hL : 0 < L)
    (hdiam : 2*Real.sqrt d*cube.side≤c/(2*M))
    (hmetric : ∀ x∈Z,∀ y∈Z,m*dist x y≤D (x,y) ∧ D (x,y)≤M*dist x y)
    (hAccepted : ∃ p:E×E,p.1∈SuffixParent basis origin cube P∩literalCanonicalClassSupport basis origin cube leaves ∧
      p.2∈SuffixParent basis origin cube Q∩literalCanonicalClassSupport basis origin cube leaves ∧ c/(2:ℝ)^b≤D p)
    (hClose : ∃ p:E×E,p.1∈SuffixParent basis origin cube P ∧ p.2∈SuffixParent basis origin cube Q ∧
      dist p.1 p.2≤L/(2:ℝ)^b) :
    let sep := c/(2*M)
    let dmin := m*c/(2*M)
    let dmax := M*(L+2*Real.sqrt d*cube.side)
    0 < sep ∧ 0 < dmin ∧ 0 < dmax ∧
    0<μ.real (SuffixParent basis origin cube P) ∧ 0<μ.real (SuffixParent basis origin cube Q) ∧
    SuffixParent basis origin cube P⊆Z ∧ SuffixParent basis origin cube Q⊆Z ∧
    (∀ x∈SuffixParent basis origin cube P,∀ y∈SuffixParent basis origin cube Q,
      sep*(2:ℝ)^(-(b:ℝ))≤dist y x) ∧
    (∀ xy : SuffixParent basis origin cube P×SuffixParent basis origin cube Q,
      dmin≤(2:ℝ)^b*D (xy.1,xy.2) ∧ (2:ℝ)^b*D (xy.1,xy.2)≤dmax) := by
  obtain ⟨p,hp,hq,hD⟩ := hAccepted
  obtain ⟨r,hr₁,hr₂,hrD⟩ := hClose
  have hPZ : SuffixParent basis origin cube P⊆Z := fun x hx=>hRoot (cube.descend_subset P hx)
  have hQZ : SuffixParent basis origin cube Q⊆Z := fun x hx=>hRoot (cube.descend_subset Q hx)
  have hpZ : p.1∈SuffixParent basis origin cube P∩Z ∧ p.2∈SuffixParent basis origin cube Q∩Z :=
    ⟨⟨hp.1,hPZ hp.1⟩,⟨hq.1,hQZ hq.1⟩⟩
  have hlo := actualFar_pair_witness_separation basis origin cube P Q b hP hQ Z D c m M hc hm hM hdiam hmetric p hpZ hD
  have hup := actualFar_pair_witness_upper basis origin cube P Q b hP hQ Z D M L hM.le (fun x hx y hy=>(hmetric x hx y hy).2) r ⟨hr₁,hr₂⟩ hrD
  have hpow : 0<(2:ℝ)^b := by positivity
  have hpdist : (c/M)/(2:ℝ)^b≤dist p.1 p.2 := by
    have H := hD.trans (hmetric _ hpZ.1.2 _ hpZ.2.2).2
    apply (div_le_iff₀ hpow).mpr
    apply (div_le_iff₀ hM).mpr
    have H' := (div_le_iff₀ hpow).mp H
    nlinarith only [H']
  have hdiam' : 2*Real.sqrt d*cube.side≤(c/M)/(2*(1:ℝ)) := by
    refine hdiam.trans_eq ?_
    simp [div_div,mul_comm]
  have hsep := actualFar_pair_witness_separation basis origin cube P Q b hP hQ Set.univ
    (fun xy=>dist xy.1 xy.2) (c/M) 1 1 (div_pos hc hM) zero_lt_one zero_lt_one hdiam'
    (fun x _ y _=>by simp) p ⟨⟨hp.1,mem_univ _⟩,⟨hq.1,mem_univ _⟩⟩ hpdist
  dsimp only
  have hcubeside := cube.pos
  refine ⟨by positivity,by positivity,by positivity,
    actualLiteral_class_cell_mass_pos μ basis origin cube leaves b hb P hP mProf err hLower hp,
    actualLiteral_class_cell_mass_pos μ basis origin cube leaves b hb Q hQ mProf err hLower hq,
    hPZ,hQZ,?_,?_⟩
  · intro x hx y hy
    have H := hsep x ⟨hx,mem_univ _⟩ y ⟨hy,mem_univ _⟩
    have H' : c/(2*M)≤(2:ℝ)^b*dist x y := by
      refine le_trans ?_ H
      field_simp [hM.ne'] <;> ring_nf <;> rfl
    rw [dist_comm y x,Real.rpow_neg (by positivity : 0≤(2:ℝ)),Real.rpow_natCast]
    rw [←div_eq_mul_inv]
    exact (div_le_iff₀ hpow).mpr (by simpa [mul_comm] using H')
  · intro xy
    exact ⟨hlo xy.1 ⟨xy.1.property,hPZ xy.1.property⟩ xy.2 ⟨xy.2.property,hQZ xy.2.property⟩,
      hup xy.1 ⟨xy.1.property,hPZ xy.1.property⟩ xy.2 ⟨xy.2.property,hQZ xy.2.property⟩⟩
end
end Falconer
