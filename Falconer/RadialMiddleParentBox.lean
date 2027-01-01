import Falconer.RadialActualContactBounds
import Falconer.RadialMiddleActualGood

/-! The true middle parent in Hilbert coordinates is convex, with its
actual diameter and a fixed rescaling bound independent of its depth.
The original conditional class law is not changed by this geometry. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem radial_cube_convex (C : FrostmanCube d) : Convex ℝ C.carrier := by
  intro x hx y hy a b ha hb hab i
  have hx' := hx i
  have hy' := hy i
  change C.origin i ≤ a*x i+b*y i ∧ a*x i+b*y i < C.origin i+C.side
  constructor
  · calc
      _ = a*C.origin i+b*C.origin i := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx'.1 ha)
        (mul_le_mul_of_nonneg_left hy'.1 hb)
  · have heq : a*(C.origin i+C.side)+b*(C.origin i+C.side) =
        C.origin i+C.side := by rw [← add_mul,hab,one_mul]
    by_cases h : 0<a
    · have h1 := mul_lt_mul_of_pos_left hx'.2 h
      have h2 := mul_le_mul_of_nonneg_left hy'.2.le hb
      exact (add_lt_add_of_lt_of_le h1 h2).trans_eq heq
    · have hb' : 0<b := by linarith
      have h1 := mul_le_mul_of_nonneg_left hx'.2.le ha
      have h2 := mul_lt_mul_of_pos_left hy'.2 hb'
      exact (add_lt_add_of_le_of_lt h1 h2).trans_eq heq

theorem radial_cube_Hilbert_convex (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ)) :
    Convex ℝ (coord.symm '' C.carrier) :=
  (C.radial_cube_convex).linear_image coord.symm.toLinearEquiv.toLinearMap

theorem radial_cube_Hilbert_diameter (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (p : List (Fin d → Bool)) (x z : E)
    (hx : x ∈ coord.symm '' (C.descend p).carrier)
    (hz : z ∈ coord.symm '' (C.descend p).carrier) :
    dist x z ≤ (‖coord.symm.toContinuousLinearMap‖*C.side)/2^p.length := by
  obtain ⟨x',hx',rfl⟩ := hx
  obtain ⟨z',hz',rfl⟩ := hz
  calc
    _ ≤ ‖coord.symm.toContinuousLinearMap‖*dist x' z' := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact ContinuousLinearMap.le_opNorm coord.symm.toContinuousLinearMap _
    _ ≤ ‖coord.symm.toContinuousLinearMap‖*(C.descend p).side :=
      mul_le_mul_of_nonneg_left ((C.descend p).dist_le_side hx' hz') (norm_nonneg _)
    _ = _ := by rw [C.descend_side,mul_div_assoc]

theorem radial_dyadic_contact_scale (N j : ℕ) (hN : 0 < N) :
    ((2:ℝ)^N)^((j:ℝ)/N) = (2:ℝ)^j := by
  rw [← Real.rpow_natCast (2:ℝ) N,← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (N:ℝ)*((j:ℝ)/N) = j by field_simp]
  exact Real.rpow_natCast _ _

theorem radial_dyadic_contact_scale_neg (N j : ℕ) (hN : 0 < N) :
    ((2:ℝ)^N)^(-((j:ℝ)/N)) = 1/(2:ℝ)^j := by
  rw [Real.rpow_neg (by positivity),radial_dyadic_contact_scale N j hN,one_div]

theorem radial_cube_Hilbert_parent_ball (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (p : List (Fin d → Bool)) (z : E)
    (hz : z ∈ coord.symm '' (C.descend p).carrier)
    (N j : ℕ) (hN : 0<N) (hdepth : p.length = j) :
    coord.symm '' (C.descend p).carrier ⊆
      closedBall z ((‖coord.symm.toContinuousLinearMap‖*C.side)*((2:ℝ)^N)^(-((j:ℝ)/N))) := by
  intro x hx
  rw [mem_closedBall,radial_dyadic_contact_scale_neg N j hN, mul_one_div]
  simpa only [hdepth] using C.radial_cube_Hilbert_diameter coord p x z hx hz

theorem radial_cube_scaled_support (C : FrostmanCube d) (coord : E ≃L[ℝ] (Fin d → ℝ))
    (p : List (Fin d → Bool)) (N j : ℕ) (hN : 0<N) (hdepth : p.length = j)
    (z : Fin d → ℝ) (hz : z ∈ (C.descend p).carrier) :
    ‖((2:ℝ)^N)^((j:ℝ)/N) • (coord.symm z - coord.symm (C.descend p).origin)‖ ≤
      ‖coord.symm.toContinuousLinearMap‖*C.side := by
  have hd := C.radial_cube_Hilbert_diameter coord p (coord.symm z)
    (coord.symm (C.descend p).origin) ⟨z,hz,rfl⟩
    ⟨_,(C.descend p).origin_mem,rfl⟩
  rw [hdepth,dist_eq_norm] at hd
  rw [radial_dyadic_contact_scale N j hN,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(2:ℝ)^j)]
  simpa [mul_comm] using (le_div_iff₀ (by positivity : 0<(2:ℝ)^j)).mp hd

end
end FrostmanCube
end Falconer
