import Falconer.ActualNamedShellH
import Falconer.IntervalPotentialPayment
open Set MeasureTheory
namespace Falconer
noncomputable section

/-- Exact original dyadic model mass and centered profile at one
depth, with the normalized m(j/N) represented by m j. -/
def actualDyadicModelMass (N : ℕ) (m : ℕ→ℝ) (a : ℕ) : ℝ :=
  ((2:ℝ)^N)^(-m a)
def actualDyadicCenteredProfile (N d : ℕ) (m : ℕ→ℝ) (a : ℕ) : ℝ :=
  m a-((d:ℝ)/2)*((a:ℝ)/N)

/-- Exact model normalizations used by the canonical B coefficient,
including both the radial scale and the centered profile increment.
No actual child mass is substituted for the original model mass. -/
theorem actualB_model_scale_packet (N d a p v : ℕ) (hN : 0<N) (hap : a≤p) (hpv : p≤v) (hvN : v≤N)
    (m₁ m₂ : ℕ→ℝ) :
    let R := (2:ℝ)^N
    let I₁ := m₁ p-m₁ a
    let I₂ := m₂ p-m₂ a
    let dstep := (d:ℝ)*((p:ℝ)-a)/N
    let childScale := ((2:ℝ)^v/(2:ℝ)^p)^d
    (∀ j,0<actualDyadicModelMass N m₁ j) ∧ (∀ j,0<actualDyadicModelMass N m₂ j) ∧
    (actualDyadicModelMass N m₁ p*actualDyadicModelMass N m₂ p)/
      (actualDyadicModelMass N m₁ a*actualDyadicModelMass N m₂ a)=R^(-I₁)*R^(-I₂) ∧
    actualDyadicCenteredProfile N d m₁ p-actualDyadicCenteredProfile N d m₁ a=I₁-dstep/2 ∧
    actualDyadicCenteredProfile N d m₂ p-actualDyadicCenteredProfile N d m₂ a=I₂-dstep/2 ∧
    R^dstep*childScale=((2:ℝ)^v/(2:ℝ)^a)^d ∧ 0<childScale ∧
    R^dstep*childScale≤R^d := by
  dsimp only
  let R := (2:ℝ)^N
  have hR : 0<R := by dsimp [R]; positivity
  have hN' : 0<(N:ℝ) := by exact_mod_cast hN
  refine ⟨fun _=>Real.rpow_pos_of_pos hR _,fun _=>Real.rpow_pos_of_pos hR _,?_,?_,?_,?_,by positivity,?_⟩
  · unfold actualDyadicModelMass
    rw [mul_div_mul_comm,←Real.rpow_sub hR,←Real.rpow_sub hR]
    dsimp [R]
    congr 1 <;> ring
  · unfold actualDyadicCenteredProfile
    ring
  · unfold actualDyadicCenteredProfile
    ring
  · have hr : R^((d:ℝ)*((p:ℝ)-a)/N)=((2:ℝ)^p/(2:ℝ)^a)^d := by
      dsimp [R]
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rw [show (N:ℝ)*((d:ℝ)*((p:ℝ)-a)/N)=((p:ℝ)-a)*d by field_simp; ring,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),Real.rpow_sub (by norm_num : (0:ℝ)<2),
        Real.rpow_natCast,Real.rpow_natCast]
    rw [hr,←mul_pow]
    congr 1
    field_simp
    ring
  · have hr : R^((d:ℝ)*((p:ℝ)-a)/N)=((2:ℝ)^p/(2:ℝ)^a)^d := by
      dsimp [R]
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      rw [show (N:ℝ)*((d:ℝ)*((p:ℝ)-a)/N)=((p:ℝ)-a)*d by field_simp; ring,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),Real.rpow_sub (by norm_num : (0:ℝ)<2),
        Real.rpow_natCast,Real.rpow_natCast]
    rw [hr,←mul_pow,show ((2:ℝ)^p/(2:ℝ)^a)*((2:ℝ)^v/(2:ℝ)^p)=(2:ℝ)^v/(2:ℝ)^a by field_simp; ring]
    apply pow_le_pow_left₀ (by positivity)
    refine (div_le_self (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans ?_
    exact pow_le_pow_right₀ (by norm_num) hvN

/-- Effective σ from the actual rounded integer s, so the powers of
the slack exactly agree with the physical dyadic frame convention. -/
theorem actualDyadicSlack_eq (N s : ℕ) (hN : 0<N) :
    ((2:ℝ)^N)^((s:ℝ)/N)=(2:ℝ)^s := by
  have hN' : (N:ℝ)≠0 := by positivity
  have he : (N:ℝ)*((s:ℝ)/N)=s := by field_simp
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),he,Real.rpow_natCast]

/-- The original regular parent mass upper bound yields precisely
the model-mass ratio used in B's residual, not a child renormalization. -/
theorem actualB_model_mass_loss {R M₁ M₂ u v loss₁ loss₂ : ℝ}
    (hR : 0<R) (hM₁ : 0<M₁) (hM₂ : 0<M₂) (hu : 0≤u) (hv : 0≤v)
    (hu' : u≤M₁*R^loss₁) (hv' : v≤M₂*R^loss₂) :
    u*v/(M₁*M₂)≤R^(loss₁+loss₂) := by
  apply (div_le_iff₀ (mul_pos hM₁ hM₂)).mpr
  calc
    _ ≤ (M₁*R^loss₁)*(M₂*R^loss₂) := mul_le_mul hu' hv' hv (by positivity)
    _ = _ := by rw [Real.rpow_add hR]; ring
end
end Falconer
