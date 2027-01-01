import Falconer.RadialActualContactSlope

/-! The representative's upper Frostman profile is a consequence of the
actual original cell mass and global Frostman ball bound. The fixed
cube side and Frostman constant are absorbed once at large resolution. -/
namespace Falconer
namespace FrostmanCube
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal
variable {d : ℕ}

theorem radialAncestorMass_frostman_upper (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (p : List (Fin d → Bool)) (j : ℕ) (hj : j ≤ p.length)
    {K s : ℝ} (hK : 0 ≤ K)
    (hF : ∀ y r, 0 < r → μ (closedBall y r) ≤ ENNReal.ofReal (K*r^s)) :
    C.radialAncestorMass μ p j ≤ (K*C.side^s)*(2:ℝ)^(-s*j) := by
  let Q := C.descend (p.take j)
  have hsub : Q.carrier ⊆ closedBall Q.origin Q.side := fun x hx =>
    Q.dist_le_side hx Q.origin_mem
  have hmass := (measure_mono (μ:=μ) hsub).trans (hF Q.origin Q.side Q.pos)
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (mul_nonneg hK (Real.rpow_nonneg Q.pos.le _))] at hm
  change μ.real Q.carrier ≤ _
  calc
    _ ≤ K*Q.side^s := hm
    _ = _ := by
      rw [show Q.side = C.side/(2:ℝ)^j by
        dsimp [Q]; rw [descend_side,List.length_take,Nat.min_eq_left hj]]
      rw [Real.div_rpow C.pos.le (by positivity),← Real.rpow_natCast (2:ℝ) j,
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        show -s*(j:ℝ) = -((j:ℝ)*s) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv]
      ring

theorem radialAncestorMass_frostman_eventual (C : FrostmanCube d)
    (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {K s err : ℝ} (hK : 0 ≤ K) (herr : 0 < err)
    (hF : ∀ y r, 0 < r → μ (closedBall y r) ≤ ENNReal.ofReal (K*r^s)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : List (Fin d → Bool), p.length = N →
      ∀ j ≤ N, C.radialAncestorMass μ p j ≤ ((2:ℝ)^N)^(err-s*((j:ℝ)/N)) := by
  let M := max 1 (K*C.side^s)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hl : 0 < err*Real.log 2 := mul_pos herr (Real.log_pos (by norm_num))
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 1 (Real.log M/(err*Real.log 2)))
  refine ⟨N₀,fun N hN p hp j hj => ?_⟩
  have hNr : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := zero_lt_one.trans_le ((le_max_left _ _).trans (hN₀.le.trans hNr))
  have hm := (div_le_iff₀ hl).mp ((le_max_right _ _).trans (hN₀.le.trans hNr))
  have hbudget : K*C.side^s ≤ (2:ℝ)^(err*N) := by
    calc
      _ ≤ M := le_max_right _ _
      _ = Real.exp (Real.log M) := (Real.exp_log hM).symm
      _ ≤ Real.exp (Real.log 2*(err*N)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := (Real.rpow_def_of_pos (by norm_num) _).symm
  calc
    _ ≤ (K*C.side^s)*(2:ℝ)^(-s*j) :=
      C.radialAncestorMass_frostman_upper μ p j (by rwa [hp]) hK hF
    _ ≤ (2:ℝ)^(err*N)*(2:ℝ)^(-s*j) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),← Real.rpow_natCast (2:ℝ) N,
        ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      field_simp [hNpos.ne']
      ring

end
end FrostmanCube
end Falconer
