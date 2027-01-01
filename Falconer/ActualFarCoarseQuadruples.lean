import Falconer.ActualNearShellPairing
import Falconer.RenActualPointCubeTests

open Set Metric
open scoped BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {d : ℕ}

/-- At the coarse depth selected from the larger true internal
distance, each pair of first cells is free but the two partner cells
must be close in the actual spatial lattice. This counts original
quadruples of cell labels, without any radial cap assumptions. -/
theorem far_coarse_actual_quadruples_card
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : E) {h : ℝ} (hh : 0 < h)
    (s₁ s₂ : Finset (Fin d → ℤ)) (Q : Finset (NearShellGridPair d × NearShellGridPair d))
    (K : ℕ) (L r : ℝ) (hL : 0 ≤ L) (hK : L+2*r ≤ K)
    (hQ : ∀ q ∈ Q, q.1 ∈ s₁ ×ˢ s₂ ∧ q.2 ∈ s₁ ×ˢ s₂ ∧
      ∃ x x' y y' : E,
        dist x (retainedGridCenter b o₁ h q.1.1) ≤ r*h ∧
        dist x' (retainedGridCenter b o₁ h q.2.1) ≤ r*h ∧
        dist y (retainedGridCenter b o₂ h q.1.2) ≤ r*h ∧
        dist y' (retainedGridCenter b o₂ h q.2.2) ≤ r*h ∧
        dist x x' ≤ L*h ∧ dist y y' ≤ L*h) :
    Q.card ≤ s₁.card*s₂.card*(2*K+1)^(2*d) := by
  classical
  let S := s₁ ×ˢ s₂
  let F := fun i : NearShellGridPair d =>
    S.filter (fun j =>
      dist (retainedGridCenter b o₁ h j.1) (retainedGridCenter b o₁ h i.1) ≤ (K:ℝ)*h ∧
      dist (retainedGridCenter b o₂ h j.2) (retainedGridCenter b o₂ h i.2) ≤ (K:ℝ)*h)
  have H (q) (hq : q ∈ Q) : q.1 ∈ S ∧ q.2 ∈ F q.1 := by
    obtain ⟨h₁,h₂,x,x',y,y',hx,hx',hy,hy',hxx,hyy⟩ := hQ q hq
    refine ⟨h₁,Finset.mem_filter.mpr ⟨h₂,?_,?_⟩⟩
    · have H₁ := dist_triangle (retainedGridCenter b o₁ h q.2.1) x' (retainedGridCenter b o₁ h q.1.1)
      have H₂ := dist_triangle x' x (retainedGridCenter b o₁ h q.1.1)
      rw [dist_comm x' x] at H₂
      rw [dist_comm (retainedGridCenter b o₁ h q.2.1) x'] at H₁
      nlinarith [mul_le_mul_of_nonneg_right hK hh.le]
    · have H₁ := dist_triangle (retainedGridCenter b o₂ h q.2.2) y' (retainedGridCenter b o₂ h q.1.2)
      have H₂ := dist_triangle y' y (retainedGridCenter b o₂ h q.1.2)
      rw [dist_comm (retainedGridCenter b o₂ h q.2.2) y'] at H₁
      rw [dist_comm y' y] at H₂
      nlinarith [mul_le_mul_of_nonneg_right hK hh.le]
  let Q' := S.biUnion (fun i => (F i).image (Prod.mk i))
  have hsub : Q ⊆ Q' := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨q.1,(H q hq).1,Finset.mem_image.mpr ⟨q.2,(H q hq).2,rfl⟩⟩
  calc
    Q.card ≤ Q'.card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ S, ((F i).image (Prod.mk i)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ S, (2*K+1)^(2*d) := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (near_pair_grid_degree b o₁ o₂ hh s₁ s₂ i K)
    _ = _ := by simp [S,Finset.card_product]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem renSampleCellCorner_eq_retainedGridCenter (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (h : ℝ) (z : Fin d → ℤ) :
    renSampleCellCorner b o h z = retainedGridCenter b (renGraphLift b o) h z := by
  apply b.repr.injective
  ext i
  simp [renSampleCellCorner,retainedGridCenter,RenGraphNetTube.gridPoint,renGraphLift_coord]

/-- No abstract proximity of the source labels is needed: the original
points in the four actual half-open physical cubes supply it. -/
theorem far_coarse_halfOpen_quadruples_card
    (b : OrthonormalBasis (Fin d) ℝ E) (o₁ o₂ : Fin d → ℝ) {h : ℝ} (hh : 0 < h)
    (s₁ s₂ : Finset (Fin d → ℤ)) (Q : Finset (NearShellGridPair d × NearShellGridPair d))
    (K : ℕ) (L : ℝ) (hL : 0 ≤ L) (hK : L+2*(d:ℝ) ≤ K)
    (hQ : ∀ q ∈ Q, q.1 ∈ s₁ ×ˢ s₂ ∧ q.2 ∈ s₁ ×ˢ s₂ ∧
      ∃ x x' y y' : E,
        x ∈ renPhysicalCell b o₁ h q.1.1 ∧ x' ∈ renPhysicalCell b o₁ h q.2.1 ∧
        y ∈ renPhysicalCell b o₂ h q.1.2 ∧ y' ∈ renPhysicalCell b o₂ h q.2.2 ∧
        dist x x' ≤ L*h ∧ dist y y' ≤ L*h) :
    Q.card ≤ s₁.card*s₂.card*(2*K+1)^(2*d) := by
  apply far_coarse_actual_quadruples_card b (renGraphLift b o₁) (renGraphLift b o₂) hh s₁ s₂ Q K L d hL hK
  intro q hq
  obtain ⟨h₁,h₂,x,x',y,y',hx,hx',hy,hy',hxx,hyy⟩ := hQ q hq
  refine ⟨h₁,h₂,x,x',y,y',?_,?_,?_,?_,hxx,hyy⟩ <;>
    rw [← renSampleCellCorner_eq_retainedGridCenter]
  · exact renPhysicalCell_corner_near b o₁ hh q.1.1 x hx
  · exact renPhysicalCell_corner_near b o₁ hh q.2.1 x' hx'
  · exact renPhysicalCell_corner_near b o₂ hh q.1.2 y hy
  · exact renPhysicalCell_corner_near b o₂ hh q.2.2 y' hy'
end
end Falconer
