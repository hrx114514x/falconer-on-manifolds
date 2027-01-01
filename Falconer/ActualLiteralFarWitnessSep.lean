import Falconer.ActualSuffixParentData
import Falconer.ActualLiteralCanonicalSupport

open Set Metric MeasureTheory
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}

/-- A genuine accepted far pair witnesses uniform positive separation
of its actual physical descendant rectangles, provided the original
root side is chosen smaller than the fixed metric-comparison margin.
Only actual class points need satisfy metric comparison. -/
theorem actualFar_pair_witness_separation
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (P Q : List (Fin d→Bool)) (b : ℕ) (hP : P.length=b) (hQ : Q.length=b)
    (K : Set E) (D : E×E→ℝ) (c m M : ℝ) (hc : 0 < c) (hm : 0 < m) (hM : 0 < M)
    (hdiam : 2*Real.sqrt d*C.side ≤ c/(2*M))
    (hmetric : ∀ x∈K,∀ y∈K,m*dist x y ≤ D (x,y) ∧ D (x,y) ≤ M*dist x y)
    (p : E×E) (hp : p.1∈SuffixParent basis o C P∩K ∧ p.2∈SuffixParent basis o C Q∩K)
    (hD : c/(2:ℝ)^b ≤ D p) :
    ∀ x∈SuffixParent basis o C P∩K,∀ y∈SuffixParent basis o C Q∩K,
      m*c/(2*M) ≤ (2:ℝ)^b*D (x,y) := by
  have hpow : 0<(2:ℝ)^b := by positivity
  have hpd : c/(2:ℝ)^b ≤ M*dist p.1 p.2 := hD.trans (hmetric _ hp.1.2 _ hp.2.2).2
  intro x hx y hy
  have h₁ := suffixPhysicalCube_diam basis o (C.descend P) hx.1 hp.1.1
  have h₂ := suffixPhysicalCube_diam basis o (C.descend Q) hy.1 hp.2.1
  rw [C.descend_side,hP,←mul_div_assoc] at h₁
  rw [C.descend_side,hQ,←mul_div_assoc] at h₂
  have htri₁ := dist_triangle p.1 x p.2
  have htri₂ := dist_triangle x y p.2
  rw [dist_comm p.1 x] at htri₁
  have hd₁ := (le_div_iff₀ hpow).mp h₁
  have hd₂ := (le_div_iff₀ hpow).mp h₂
  have hpD := (div_le_iff₀ hpow).mp hpd
  have hd : c/(2*M) ≤ (2:ℝ)^b*dist x y := by
    apply (div_le_iff₀ (by positivity : 0<2*M)).mpr
    have H := mul_le_mul_of_nonneg_right (show dist p.1 p.2≤dist x p.1+dist x y+dist y p.2 by linarith) hpow.le
    have H' := (mul_le_mul_of_nonneg_right hdiam (show 0 ≤ M from hM.le))
    have he : c/(2*M)*M=c/2 := by field_simp <;> ring
    rw [he] at H'
    have hsum : c ≤ M*((dist x p.1+dist x y+dist y p.2)*(2:ℝ)^b) := by
      calc
        _ ≤ (M*dist p.1 p.2)*(2:ℝ)^b := hpD
        _ = M*(dist p.1 p.2*(2:ℝ)^b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left H hM.le
    have hs : M*(dist x p.1*(2:ℝ)^b)+M*(dist y p.2*(2:ℝ)^b) ≤ c/2 := by
      calc
        _ ≤ M*(Real.sqrt d*C.side)+M*(Real.sqrt d*C.side) := add_le_add (mul_le_mul_of_nonneg_left hd₁ hM.le) (mul_le_mul_of_nonneg_left hd₂ hM.le)
        _ = (2*Real.sqrt d*C.side)*M := by ring
        _ ≤ _ := H'
    have hsum' : c ≤ M*(dist x p.1*(2:ℝ)^b)+M*(dist y p.2*(2:ℝ)^b)+M*(dist x y*(2:ℝ)^b) :=
      hsum.trans_eq (by ring)
    have H'' : c≤2*(M*(dist x y*(2:ℝ)^b)) := by linarith only [hs,hsum']
    convert H'' using 1 <;> ring
  calc
    _ = m*(c/(2*M)) := by ring
    _ ≤ m*((2:ℝ)^b*dist x y) := mul_le_mul_of_nonneg_left hd hm.le
    _ = (2:ℝ)^b*(m*dist x y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmetric x hx.2 y hy.2).1 hpow.le

end
end Falconer
