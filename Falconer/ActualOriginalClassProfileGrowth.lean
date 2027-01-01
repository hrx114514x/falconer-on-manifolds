import Falconer.ActualChargedProductClasses
import Falconer.ActualSuffixCubeGeometry
import Falconer.ActualBModelScalePacket
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {d N : ℕ}

/-- The fixed original class has the normalized original Frostman upper
bound on its exact half-open original descendant cell. Its model mass
lower bound therefore forces the genuine centered profile growth; no
separate growth postulate for the regular class is needed. -/
theorem actual_original_class_profile_growth
    (b : OrthonormalBasis (Fin d) ℝ E) (o:E) (C₀:FrostmanCube d)
    (μ : Measure E) [IsFiniteMeasure μ] (X:Set E)
    (m : ℕ→ℝ) (s K err lam κ : ℝ) (hN : 0<N) (hd : 0<d)
    (hK : 0≤K) (hclass : 0 < μ X)
    (hF : ∀ x:E,∀ r>0,μ (closedBall x r)≤ENNReal.ofReal (K*r^s))
    (hweight : ((μ X)⁻¹).toReal≤((2:ℝ)^N)^lam)
    (hconst : K*(Real.sqrt d*C₀.side)^s≤((2:ℝ)^N)^κ)
    (hmodel : ∀ a≤N,∃ p:List (Fin d→Bool),p.length=a ∧
      ((2:ℝ)^N)^(-m a-err)≤(chargedOriginalClassLaw μ X (suffixPhysicalCube b o (C₀.descend p))).toReal) :
    ∀ a≤N,(s-(d:ℝ)/2)*((a:ℝ)/N)-(err+lam+κ)≤actualDyadicCenteredProfile N d m a := by
  let R := (2:ℝ)^N
  have hR : 1<R := one_lt_pow₀ (by norm_num) hN.ne'
  have hRp : 0<R := zero_lt_one.trans hR
  have hN' : (N:ℝ)≠0 := by positivity
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  let ρ := Real.sqrt d*C₀.side
  have hρ : 0<ρ := mul_pos (Real.sqrt_pos.mpr hd') C₀.pos
  intro a ha
  obtain ⟨p,hp,hpmodel⟩ := hmodel a ha
  let Y := suffixPhysicalCube b o (C₀.descend p)
  let r := ρ/(2:ℝ)^a
  have hr : 0<r := div_pos hρ (by positivity)
  have hY : Y⊆closedBall (suffixPhysicalCentre b o (C₀.descend p)) r := by
    intro y hy
    apply mem_closedBall.mpr
    have h := suffixPhysicalCube_diam b o (C₀.descend p) hy (suffixPhysicalCentre_mem b o _)
    rw [FrostmanCube.descend_side,hp] at h
    simpa [r,ρ,mul_div_assoc] using h
  have hμY : (μ Y).toReal≤K*r^s := by
    have h := (measure_mono (μ:=μ) hY).trans (hF _ r hr)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hK (Real.rpow_nonneg hr.le _)))
  have hνY : (chargedOriginalClassLaw μ X Y).toReal≤R^lam*(μ Y).toReal := by
    unfold chargedOriginalClassLaw
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
    exact mul_le_mul hweight (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _))
      ENNReal.toReal_nonneg (by positivity)
  have hscale : r^s=ρ^s*R^(-s*((a:ℝ)/N)) := by
    dsimp [r,R]
    rw [Real.div_rpow hρ.le (by positivity)]
    rw [←Real.rpow_natCast (2:ℝ) a,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    rw [←Real.rpow_natCast (2:ℝ) N,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    rw [show (N:ℝ)*(-s*((a:ℝ)/N))= -((a:ℝ)*s) by field_simp; ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    rw [div_eq_mul_inv]
  have h := calc
    R^(-m a-err) ≤ (chargedOriginalClassLaw μ X Y).toReal := hpmodel
    _ ≤ R^lam*(μ Y).toReal := hνY
    _ ≤ R^lam*(K*r^s) := mul_le_mul_of_nonneg_left hμY (by positivity)
    _ = (R^lam*(K*ρ^s))*R^(-s*((a:ℝ)/N)) := by rw [hscale]; ring
    _ ≤ (R^lam*R^κ)*R^(-s*((a:ℝ)/N)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by positivity)) (by positivity)
    _ = R^(lam+κ-s*((a:ℝ)/N)) := by rw [←Real.rpow_add hRp,←Real.rpow_add hRp]; congr 1; ring
  have hh := (Real.rpow_le_rpow_left_iff hR).mp h
  unfold actualDyadicCenteredProfile
  linarith
end
end Falconer
