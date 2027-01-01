import Falconer.ActualSuffixParentData
import Falconer.ActualLiteralCanonicalSupport

open Set Metric MeasureTheory
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- A coarse tuple's exact geometric close witness bounds all
class-supported point pairs in its true half-open children. -/
theorem actualFar_pair_witness_upper
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (b : ℕ) (hP : P.length=b) (hQ : Q.length=b)
    (K : Set E) (D : E×E→ℝ) (M L : ℝ) (hM : 0≤M)
    (hmetric : ∀ x∈K,∀ y∈K,D (x,y) ≤ M*dist x y)
    (p : E×E) (hp : p.1∈SuffixParent basis o C P ∧ p.2∈SuffixParent basis o C Q)
    (hD : dist p.1 p.2≤L/(2:ℝ)^b) :
    ∀ x∈SuffixParent basis o C P∩K,∀ y∈SuffixParent basis o C Q∩K,
      (2:ℝ)^b*D (x,y)≤M*(L+2*Real.sqrt d*C.side) := by
  have hpow : 0<(2:ℝ)^b := by positivity
  intro x hx y hy
  have h₁ := suffixPhysicalCube_diam basis o (C.descend P) hx.1 hp.1
  have h₂ := suffixPhysicalCube_diam basis o (C.descend Q) hy.1 hp.2
  rw [C.descend_side,hP,←mul_div_assoc] at h₁
  rw [C.descend_side,hQ,←mul_div_assoc] at h₂
  have htri₁ := dist_triangle x p.1 y
  have htri₂ := dist_triangle p.1 p.2 y
  rw [dist_comm p.2 y] at htri₂
  have hd₁ := (le_div_iff₀ hpow).mp h₁
  have hd₂ := (le_div_iff₀ hpow).mp h₂
  have hd := (le_div_iff₀ hpow).mp hD
  have H : dist x y*(2:ℝ)^b≤(dist x p.1+dist p.1 p.2+dist y p.2)*(2:ℝ)^b :=
    mul_le_mul_of_nonneg_right (by linarith) hpow.le
  have H' : dist x y*(2:ℝ)^b≤L+2*Real.sqrt d*C.side := by
    rw [add_mul,add_mul] at H
    linarith only [H,hd₁,hd₂,hd]
  calc
    _ ≤ (2:ℝ)^b*(M*dist x y) := mul_le_mul_of_nonneg_left (hmetric x hx.2 y hy.2) hpow.le
    _ = M*(dist x y*(2:ℝ)^b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left H' hM

end
end Falconer
