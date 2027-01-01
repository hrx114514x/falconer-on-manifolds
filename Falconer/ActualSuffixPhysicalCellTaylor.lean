import Falconer.ActualSuffixSamePhaseTaylor
import Falconer.ActualSuffixLinearization

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The true same-phase suffix cell Taylor estimate, with a frozen
actual witness pair, and the original canonical positive angle
selector. Its dyadic error is exactly 2^(a−2p); no separate
direction-derivative or distance-Hessian assumption remains. -/
theorem actual_suffix_physicalCell_taylor
    (Φ : E×E → ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U) (hcZ : Convex ℝ Z)
    (hunit : ∀ w : E, ‖w‖=1 → w∈O)
    (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU))
    (zoom sep cell L : ℝ) (hz : 0<zoom) (hsep : 0<sep) (hcell : 0<cell) (hL : 0≤L)
    (C : Set (FixedFrameMorseParameter E)) (w₀ : FixedFrameMorseParameter E → E)
    (D : E×E → ℝ)
    (hparams : ∀ x∈Z, ∀ y∈Z, x≠y → smoothPatchPhysicalMorseParameter zoom (x,y)∈C)
    (hLip : ∀ p∈C, ∀ p'∈C, dist (w₀ p) (w₀ p') ≤ L*dist p p')
    (hmax : ∀ x∈Z, ∀ y∈Z, ∀ w:E, ‖w‖=1 → Φ (w,y)-Φ (w,x)≤D (x,y))
    (htouch : ∀ x∈Z, ∀ y∈Z, x≠y →
      let w := w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))
      ‖w‖=1 ∧ Φ (w,y)-Φ (w,x)=D (x,y)) :
    ∃ K>0, ∀ a p : ℕ, ∀ x∈Z, ∀ y∈Z, ∀ z∈Z, ∀ x₀∈Z, ∀ y₀∈Z,
      sep*(2:ℝ)^(-(a:ℝ))≤dist y₀ x₀ →
      x≠y → x≠z →
      dist x x₀+dist y y₀≤cell*(2:ℝ)^(-(p:ℝ)) →
      dist x x₀+dist z y₀≤cell*(2:ℝ)^(-(p:ℝ)) →
      dist z y≤cell*(2:ℝ)^(-(p:ℝ)) →
      let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
      |D (x,y) - (D (x,z) + fderiv ℝ (fun u => Φ (wstar,u)) z (y-z))| ≤ K*(2:ℝ)^((a:ℝ)-2*p) := by
  obtain ⟨H,hH,HT⟩ := actual_suffix_samePhase_taylor Φ O U Z hO hU hZ hZU hcZ hunit hΦ
  let C₀ := zoom⁻¹ + 2/sep
  let K := H*(1+L*C₀)*cell^2
  have hC₀ : 0≤C₀ := by dsimp [C₀]; positivity
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro a p x hx y hy z hz' x₀ hx₀ y₀ hy₀ hsy hxy hxz hclosey hclosez hzy
  let ρ := sep*(2:ℝ)^(-(a:ℝ))
  let r := cell*(2:ℝ)^(-(p:ℝ))
  let L' := L*C₀*(2:ℝ)^(a:ℝ)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hr : 0<r := by dsimp [r]; positivity
  have hL' : 0≤L' := by dsimp [L']; positivity
  have hx₀y₀ : x₀≠y₀ := by
    intro he
    rw [he,dist_self] at hsy
    exact (not_le_of_gt hρ) hsy
  let wstar := w₀ (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
  let wy := w₀ (smoothPatchPhysicalMorseParameter zoom (x,y))
  let wz := w₀ (smoothPatchPhysicalMorseParameter zoom (x,z))
  have hdy : dist wy wstar≤L'*r := by
    rw [dist_comm]
    have H₁ := hLip _ (hparams x₀ hx₀ y₀ hy₀ hx₀y₀) _ (hparams x hx y hy hxy)
    have H₂ := actualPhysicalMorseParameter_drift hz hρ x₀ y₀ x y hsy hxy
    have hbound : max zoom⁻¹ (2/ρ) ≤ C₀*(2:ℝ)^(a:ℝ) := by
      apply max_le
      · have hpow : 1≤(2:ℝ)^(a:ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
        dsimp [C₀]
        have h0 : 0≤2/sep := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpow (show 0≤zoom⁻¹ by positivity)]
      · dsimp [ρ,C₀]
        rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,mul_inv_rev,inv_inv]
        have hz0 : 0≤zoom⁻¹*(2:ℝ)^(a:ℝ) := by positivity
        rw [add_mul]
        simp only [div_eq_mul_inv] at *
        nlinarith
    have hcl : dist x₀ x+dist y₀ y≤r := by rw [dist_comm x₀ x,dist_comm y₀ y]; exact hclosey
    calc
      _ ≤ L*dist (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
          (smoothPatchPhysicalMorseParameter zoom (x,y)) := H₁
      _ ≤ L*(max zoom⁻¹ (2/ρ)*(dist x₀ x+dist y₀ y)) := mul_le_mul_of_nonneg_left H₂ hL
      _ ≤ L*((C₀*(2:ℝ)^(a:ℝ))*r) := by gcongr
      _ = _ := by dsimp [L']; ring
  have hdz : dist wz wstar≤L'*r := by
    rw [dist_comm]
    have H₁ := hLip _ (hparams x₀ hx₀ y₀ hy₀ hx₀y₀) _ (hparams x hx z hz' hxz)
    have H₂ := actualPhysicalMorseParameter_drift hz hρ x₀ y₀ x z hsy hxz
    have hbound : max zoom⁻¹ (2/ρ) ≤ C₀*(2:ℝ)^(a:ℝ) := by
      apply max_le
      · have hpow : 1≤(2:ℝ)^(a:ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
        dsimp [C₀]
        have h0 : 0≤2/sep := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpow (show 0≤zoom⁻¹ by positivity)]
      · dsimp [ρ,C₀]
        rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,mul_inv_rev,inv_inv]
        have hz0 : 0≤zoom⁻¹*(2:ℝ)^(a:ℝ) := by positivity
        rw [add_mul]
        simp only [div_eq_mul_inv] at *
        nlinarith
    have hcl : dist x₀ x+dist y₀ z≤r := by rw [dist_comm x₀ x,dist_comm y₀ z]; exact hclosez
    calc
      _ ≤ L*dist (smoothPatchPhysicalMorseParameter zoom (x₀,y₀))
          (smoothPatchPhysicalMorseParameter zoom (x,z)) := H₁
      _ ≤ L*(max zoom⁻¹ (2/ρ)*(dist x₀ x+dist y₀ z)) := mul_le_mul_of_nonneg_left H₂ hL
      _ ≤ L*((C₀*(2:ℝ)^(a:ℝ))*r) := by gcongr
      _ = _ := by dsimp [L']; ring
  have Ht := HT x hx z hz' y hy wstar wy wz (htouch x₀ hx₀ y₀ hy₀ hx₀y₀).1
    (htouch x hx y hy hxy).1 (htouch x hx z hz' hxz).1
    hr.le hL' hzy hdy hdz (D (x,y)) (D (x,z)) (hmax x hx y hy) (hmax x hx z hz')
    (htouch x hx y hy hxy).2 (htouch x hx z hz' hxz).2
  refine Ht.trans ?_
  have hpow : 1≤(2:ℝ)^(a:ℝ) := Real.one_le_rpow (by norm_num) (by positivity)
  have hLbound : 1+L'≤(1+L*C₀)*(2:ℝ)^(a:ℝ) := by dsimp [L']; linarith
  calc
    _ ≤ H*((1+L*C₀)*(2:ℝ)^(a:ℝ))*r^2 := by gcongr
    _ = _ := by
      dsimp [r,K]
      rw [mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
      have he : (2:ℝ)^(a:ℝ)*(2:ℝ)^(-(p:ℝ)*2)=(2:ℝ)^((a:ℝ)-2*p) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        ring
      rw [← he]
      ring
end
end Falconer
