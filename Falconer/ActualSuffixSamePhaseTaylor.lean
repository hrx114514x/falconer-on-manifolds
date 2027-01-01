import Falconer.SmoothPatchEikonalVelocity
import Falconer.ActualMorseParameterDrift
import Falconer.ActualZoomGivenRootLipschitz

open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Genuine positive maximizers at the two original ordered pairs
give a two-sided Taylor comparison without differentiating the
selector or even assuming a priori differentiability of distance.
Only the actual common phase's spatial derivative and its compact
Lipschitz constant are used. The sign here is the positive x→y
phase convention; reversing the parameter reverses the covector. -/
theorem actual_suffix_samePhase_taylor
    (Φ : E×E → ℝ) (O U Z : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z⊆U) (hcZ : Convex ℝ Z)
    (hunit : ∀ w : E, ‖w‖=1 → w∈O)
    (hΦ : ContDiffOn ℝ ∞ Φ (O×ˢU)) :
    ∃ K>0, ∀ x∈Z, ∀ z∈Z, ∀ y∈Z, ∀ (w₀ wy wz : E),
      ‖w₀‖=1 → ‖wy‖=1 → ‖wz‖=1 →
      ∀ {r L : ℝ}, 0≤r → 0≤L → dist z y≤r →
      dist wy w₀≤L*r → dist wz w₀≤L*r →
      ∀ Dxy Dxz : ℝ,
      (∀ w:E, ‖w‖=1 → Φ (w,y)-Φ (w,x)≤Dxy) →
      (∀ w:E, ‖w‖=1 → Φ (w,z)-Φ (w,x)≤Dxz) →
      Φ (wy,y)-Φ (wy,x)=Dxy → Φ (wz,z)-Φ (wz,x)=Dxz →
      |Dxy-(Dxz+fderiv ℝ (fun u => Φ (w₀,u)) z (y-z))|≤K*(1+L)*r^2 := by
  let F := fun p : E×E => fderiv ℝ (fun u => Φ (p.1,u)) p.2
  have hF : ContDiffOn ℝ ∞ F (O×ˢU) :=
    smoothPatch_partial_right_smooth Φ (hO.prod hU) hΦ
  let S := sphere (0:E) 1
  have hSO : S⊆O := fun w hw => hunit w (by simpa [S,mem_sphere,dist_zero_right] using hw)
  obtain ⟨K,hK,HK⟩ := smoothPatch_compact_open_lipschitz (S×ˢZ) (O×ˢU)
    ((isCompact_sphere (0:E) 1).prod hZ) (hO.prod hU) (Set.prod_mono hSO hZU) F (hF.of_le (by simp))
  refine ⟨K,hK,?_⟩
  intro x hx z hz y hy w₀ wy wz hw₀ hwy hwz r L hr hL hzy hyw hzw Dxy Dxz hmaxy hmaxz htouchy htouchz
  let B := fderiv ℝ (fun u => Φ (w₀,u)) z
  let V := Z ∩ closedBall z r
  have hVc : Convex ℝ V := hcZ.inter (convex_closedBall z r)
  have hzV : z∈V := ⟨hz,mem_closedBall_self hr⟩
  have hyV : y∈V := ⟨hy,mem_closedBall.mpr (by rwa [dist_comm])⟩
  have hTaylor (w : E) (hw : ‖w‖=1) (hdw : dist w w₀≤L*r) :
      |(Φ (w,y)-Φ (w,z))-B (y-z)|≤K*(1+L)*r^2 := by
    let f := fun u : E => Φ (w,u)-B (u-z)
    have hder (u : E) (hu : u∈V) : HasFDerivAt f ((F (w,u))-B) u := by
      have hPhi := (hΦ.contDiffAt ((hO.prod hU).mem_nhds ⟨hunit w hw,hZU hu.1⟩)).comp u
        (contDiff_const.prodMk contDiff_id).contDiffAt
      have h := (hPhi.differentiableAt (by simp)).hasFDerivAt
      exact h.sub (B.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const z))
    have hbound (u : E) (hu : u∈V) : ‖fderiv ℝ f u‖≤K*(1+L)*r := by
      rw [(hder u hu).fderiv,← dist_eq_norm]
      have h1 : (w,u)∈S×ˢZ := ⟨mem_sphere_zero_iff_norm.mpr hw,hu.1⟩
      have h0 : (w₀,z)∈S×ˢZ := ⟨mem_sphere_zero_iff_norm.mpr hw₀,hz⟩
      have H := HK (w,u) h1 (w₀,z) h0
      change dist (F (w,u)) (F (w₀,z))≤_ at H
      change dist (F (w,u)) (F (w₀,z))≤_
      refine H.trans ?_
      rw [Prod.dist_eq]
      have hu' := mem_closedBall.mp hu.2
      have hm : max (dist w w₀) (dist u z) ≤ (1+L)*r := by
        apply max_le
        · nlinarith
        · nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm hK.le
    have H := hVc.norm_image_sub_le_of_norm_fderiv_le (fun u hu => (hder u hu).differentiableAt)
      hbound hzV hyV
    have he : |(Φ (w,y)-Φ (w,z))-B (y-z)|=‖f y-f z‖ := by
      simp [f,Real.norm_eq_abs]
      ring_nf
    rw [he]
    refine H.trans ?_
    have hzy' : ‖y-z‖≤r := by rw [← dist_eq_norm,dist_comm]; exact hzy
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hzy' (by positivity)
  have HY := abs_le.mp (hTaylor wy hwy hyw)
  have HZ := abs_le.mp (hTaylor wz hwz hzw)
  have h_upper : Dxy-Dxz ≤ Φ (wy,y)-Φ (wy,z) := by
    linarith [hmaxz wy hwy,htouchy]
  have h_lower : Φ (wz,y)-Φ (wz,z)≤Dxy-Dxz := by
    linarith [hmaxy wz hwz,htouchz]
  apply abs_le.mpr
  constructor <;> linarith [HY.2,HZ.1]
end
end Falconer
