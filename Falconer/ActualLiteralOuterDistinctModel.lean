import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualBModelScalePacket
import Falconer.ActualBDegreeProfilePacket
open Set MeasureTheory
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {N d : ℕ}
/-- The original distinct regular families have independent model
increments and profile costs at the common outer contact depth. -/
theorem actualLiteralOuter_distinct_model_packet
    (hN : 0<N) (c : ℕ) (hc : c≤N)
    (μ ν : Measure E)
    (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves₁ leaves₂ : Finset (FrostmanCube.GridLeaf d N))
    (m₁ m₂ : ℕ→ℝ) (err : ℝ)
    (hL₁ : ∀ j : bCanonicalParentPrefixes leaves₁ 0 c [],
      ENNReal.ofReal (((2:ℝ)^N)^(-m₁ c-err))≤μ (SuffixParent b o C j.val))
    (hL₂ : ∀ j : bCanonicalParentPrefixes leaves₂ 0 c [],
      ENNReal.ofReal (((2:ℝ)^N)^(-m₂ c-err))≤ν (SuffixParent b o C j.val))
    (hU₁ : μ (SuffixParent b o C [])≤ENNReal.ofReal (((2:ℝ)^N)^(-m₁ 0+err)))
    (hU₂ : ν (SuffixParent b o C [])≤ENNReal.ofReal (((2:ℝ)^N)^(-m₂ 0+err))) :
    let R := (2:ℝ)^N
    let I₁ := m₁ c-m₁ 0
    let I₂ := m₂ c-m₂ 0
    let A₁ := actualDyadicCenteredProfile N d m₁
    let A₂ := actualDyadicCenteredProfile N d m₂
    let dstep := (d:ℝ)*(c:ℝ)/N
    let childScale := ((2:ℝ)^N/(2:ℝ)^c)^d
    (((bCanonicalParentPrefixes leaves₁ 0 c []).card:ℝ)≤R^(I₁+2*err)) ∧
    (((bCanonicalParentPrefixes leaves₂ 0 c []).card:ℝ)≤R^(I₂+2*err)) ∧
    (((bCanonicalParentPrefixes leaves₁ 0 c []).card*(bCanonicalParentPrefixes leaves₂ 0 c []).card:ℕ):ℝ)
      ≤R^(I₁+I₂+4*err) ∧
    (actualDyadicModelMass N m₁ c*actualDyadicModelMass N m₂ c)/
      (actualDyadicModelMass N m₁ 0*actualDyadicModelMass N m₂ 0)=R^(-I₁)*R^(-I₂) ∧
    A₁ c-A₁ 0=I₁-dstep/2 ∧ A₂ c-A₂ 0=I₂-dstep/2 ∧
    R^dstep*childScale=R^d ∧ 0<childScale := by
  dsimp only
  have H₁ := literalCanonical_parent_count_profile μ b o C leaves₁ 0 c hc [] m₁ err hL₁ hU₁
  have H₂ := literalCanonical_parent_count_profile ν b o C leaves₂ 0 c hc [] m₂ err hL₂ hU₂
  have HP := bCanonical_occupied_pair_count (R:=(2:ℝ)^N) (l₁:=2*err) (l₂:=2*err)
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2)) _ _ H₁ H₂
  obtain ⟨_,_,hm,ha₁,ha₂,hS,hSp,_⟩ :=
    actualB_model_scale_packet N d 0 c N hN (Nat.zero_le c) hc le_rfl m₁ m₂
  simp only [Nat.cast_zero,sub_zero,pow_zero,div_one] at ha₁ ha₂ hS
  exact ⟨H₁,H₂,by simpa only [show (2:ℝ)*err+2*err=4*err by ring] using HP,hm,ha₁,ha₂,hS,hSp⟩
/-- Cross-class outer profile cost uses the smaller of the
independent row and column bounds, not the cost of either arbitrarily. -/
theorem actualLiteralOuter_degree_min
    (A₁ A₂ : ℕ→ℝ) (d s c loss k : ℕ)
    {R σ base : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hZpow : R^σ=(2:ℝ)^s) (hs : 0<s)
    (hbase : 0<base) (hC : (16/base+3)^d≤R^σ)
    (hk : ((2*k+1:ℕ):ℝ)^d≤(16/base+3)^d*(R^σ)^(30*d)) :
    min ((actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A₁ p g p) 0 c*(2*k+1)^d:ℕ):ℝ)
        ((actualParallelThreshold R σ loss (fun g p=>profileIntervalCost A₂ p g p) 0 c*(2*k+1)^d:ℕ):ℝ)
    ≤ R^(min (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c)+
      σ*((32*d+loss+2:ℕ):ℝ)) := by
  have H₁ := actualB_degree_profile_packet A₁ d s 0 0 c loss k hR hσ hZpow hs le_rfl (Nat.zero_le c)
    (by omega) hbase hC hk
  have H₂ := actualB_degree_profile_packet A₂ d s 0 0 c loss k hR hσ hZpow hs le_rfl (Nat.zero_le c)
    (by omega) hbase hC hk
  simp only [Nat.sub_self,mul_zero,pow_zero,one_mul] at H₁ H₂
  rw [show 32*d=2*d+30*d by omega]
  rcases le_total (profileIntervalCost A₁ c 0 c) (profileIntervalCost A₂ c 0 c) with h|h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans H₁
  · rw [min_eq_right h]; exact (min_le_right _ _).trans H₂
end
end Falconer
