import Falconer.ActualLiteralNamedPolyAbsorb
import Falconer.ActualOuterProfileSelection
import Falconer.ActualOriginalClassProfileGrowth
import Falconer.ActualRegularProfileLipschitz
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The fixed number of mesh blocks makes the exact original label
count subpower uniformly in N. All class-mass trimming losses are
then one genuine power of the global frequency. -/
theorem actualLiteralRegularFamilyRate (d J:ℕ) {lam:ℝ} (hlam:0<lam) (hsmall:lam≤1) :
    ∃ N₀:ℕ,∀ N≥N₀,
      ((((d+2)*N+1:ℕ):ℝ)^(J+1))≤((2:ℝ)^N)^(lam/4) ∧
      ((2:ℝ)^N)^(-2:ℝ)+((((d+2)*N+1:ℕ):ℝ)^(J+1))*((2:ℝ)^N)^(-lam)≤
        ((2:ℝ)^N)^(-lam/2) := by
  obtain ⟨N₀,H⟩ := actualLiteral_dyadic_poly_absorb (C:=((d:ℝ)+2)^(J+1)) (by positivity) (show 0<lam/4 by positivity) (J+1)
  obtain ⟨N₁,H₁⟩ := actualLiteral_dyadic_poly_absorb (C:=2) (by norm_num) (show 0<lam/4 by positivity) 0
  refine ⟨max 1 (max N₀ N₁),?_⟩
  intro N hN
  let R := (2:ℝ)^N
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hRp : 0<R := by positivity
  have hpoly : ((((d+2)*N+1:ℕ):ℝ)^(J+1))≤R^(lam/4) := by
    refine (pow_le_pow_left₀ (b:=((d:ℝ)+2)*((N:ℝ)+1)) (by positivity) ?_ _).trans ?_
    · push_cast
      nlinarith
    · rw [mul_pow]
      exact H N (by omega)
  refine ⟨hpoly,?_⟩
  have htwo : 2≤R^(lam/4) := by simpa using H₁ N (by omega)
  calc
    _ ≤ R^(-3*lam/4)+R^(lam/4)*R^(-lam) :=
      add_le_add (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
        (mul_le_mul_of_nonneg_right hpoly (by positivity))
    _ = 2*R^(-3*lam/4) := by
      rw [←Real.rpow_add hRp,show lam/4+ -lam= -3*lam/4 by ring]
      ring
    _ ≤ R^(lam/4)*R^(-3*lam/4) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = R^(-lam/2) := by rw [←Real.rpow_add hRp]; congr 1; ring

/-- No separate cutoff or centered-profile growth is postulated for
the actual class. The true Frostman bound and actual occupied original
model rows yield both growth and Lipschitz hypotheses of the outer
selection theorem with the exact normalized mass profile. -/
theorem actualLiteral_class_centered_growth
    {d N:ℕ} (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d)
    (μ:Measure E) [IsFiniteMeasure μ] (X:Set E)
    (depth:ℕ→ℕ) (J:ℕ) (B:ℕ→ℕ) (hN:0<N) (hd:0<d)
    (h0:depth 0=N) (hJ:depth J=0) (hJp:0<J)
    (hdepth:∀ i,depth (i+1)≤depth i) (hstrict:∀ i<J,depth (i+1)<depth i)
    (hbin:∀ i<J,B i≤d*(depth i-depth (i+1)))
    (s K err lam κ:ℝ) (hK:0≤K) (hX:0<μ X)
    (hF:∀ x:E,∀ r>0,μ (closedBall x r)≤ENNReal.ofReal (K*r^s))
    (hweight:((μ X)⁻¹).toReal≤((2:ℝ)^N)^lam)
    (hconst:K*(Real.sqrt d*C.side)^s≤((2:ℝ)^N)^κ)
    (hmodel:∀ a≤N,∃ p:List (Fin d→Bool),p.length=a ∧
      ((2:ℝ)^N)^(-actualRegularNormalizedModelProfile N depth J B a-err)≤
      (chargedOriginalClassLaw μ X (suffixPhysicalCube b o (C.descend p))).toReal) :
    let A := actualDyadicCenteredProfile N d (actualRegularNormalizedModelProfile N depth J B)
    A 0=0 ∧ (∀ i j:ℕ,i≤j→|A j-A i|≤(d:ℝ)/N*((j:ℝ)-i)) ∧
      ∀ j≤N,(s-(d:ℝ)/2)*((j:ℝ)/N)-(err+lam+κ)≤A j := by
  obtain ⟨hA,hLip⟩ := actualRegularNormalizedCentered_lipschitz N d depth J B hN h0 hdepth hstrict hJp hJ hbin
  exact ⟨hA,hLip,actual_original_class_profile_growth b o C μ X _
    s K err lam κ hN hd hK hX hF hweight hconst hmodel⟩
end
end Falconer
