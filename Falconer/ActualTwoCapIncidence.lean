import Falconer.ActualTwoCapScaling
import Falconer.TwoCapGradientGrowth

/-! The first directional test of the geodesic transfer: two angular caps
for small difference of the genuine physical angular phase covectors.
The normalized statement is valid at collision, while the cap-radius
quotient is used only on distinct endpoints. -/
open Set Metric Filter
open scoped InnerProductSpace ContDiff Topology
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem uniform_physical_retained_twoCap
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {Ψ : ℝ × (E × E) → ℝ} {O B : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)))
    (hflat : ∀ q ∈ O, ∀ x ∈ B, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ B,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ B,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ B ∧ p.1 + p.2.1 • p.2.2 ∈ B)
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    ∃ C > (0 : ℝ), ∃ ε > (0 : ℝ), ε ≤ δ ∧ ∀ a, |a| < ε → ∀ p ∈ K, ∃ q : E,
      ‖q‖ = 1 ∧ 0 < zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 q ∧
      (∀ w, ‖w‖ = 1 → (zoomAngularGradient Ψ a ((w,p.1),p.2) = 0 ↔ w = q ∨ w = -q)) ∧
      (∀ w, ‖w‖ = 1 → min (dist w q) (dist w (-q)) ≤ C * ‖zoomAngularGradient Ψ a ((w,p.1),p.2)‖) ∧
      let d := dist (a • (p.1+p.2.1 • p.2.2)) (a • p.1)
      ∀ τ w, ‖w‖ = 1 → 0 < d →
        ‖a • retainedAngular Ψ (a,(w,p.1+p.2.1 • p.2.2)) - a • retainedAngular Ψ (a,(w,p.1))‖ ≤ τ →
        dist w q ≤ C * τ / d ∨ dist w (-q) ≤ C * τ / d := by
  obtain ⟨C,hC,ε,hε,H⟩ := uniform_zoomSegment_twoCap_growth n hδ hO hB hcB
    hΨ hflat hSphere hinv hodd hK hends hunit
  refine ⟨C,hC,min δ ε,lt_min hδ hε,min_le_left _ _,fun a ha p hp => ?_⟩
  obtain ⟨q,hq,hpos,hclass,hgrowth⟩ := H a (ha.trans_le (min_le_right _ _)) p hp
  have haI : a ∈ Ioo (-δ) δ := abs_lt.mp (ha.trans_le (min_le_left _ _))
  have hdist : ∀ w, ‖w‖ = 1 → min (dist w q) (dist w (-q)) ≤ C * ‖zoomAngularGradient Ψ a ((w,p.1),p.2)‖ := by
    intro w hw
    simpa only [dist_eq_norm,sub_neg_eq_add] using hgrowth w hw
  refine ⟨q,hq,hpos,hclass,hdist,?_⟩
  dsimp only
  intro τ w hw hd hsmall
  have hEq := norm_physical_retainedAngular_sub_eq_chord_gradient hδ hO hB hcB hΨ hflat haI
    (hSphere w hw) (hends p hp).1 (hends p hp).2 (hunit p hp)
  rw [hEq] at hsmall
  have h := mul_le_mul_of_nonneg_right (hdist w hw) hd.le
  have h' := mul_le_mul_of_nonneg_left hsmall hC.le
  have hmin := (le_div_iff₀ hd).2 (h.trans (by convert h' using 1 <;> ring))
  exact min_le_iff.mp hmin

/-- Supply the actual smooth signed coordinate metric phase rather than
an independently assumed abstract phase. The angular differences are
those of the physical phase at the two endpoints, exactly as in §1. -/
theorem exists_actual_metricPhase_twoCap_incidence
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ)
    (hsym : ∀ x ∈ U, ∀ v w, ⟪G x v,w⟫_ℝ = ⟪G x w,v⟫_ℝ)
    (h0 : (0:E) ∈ U) (hG0 : G 0 = ContinuousLinearMap.id ℝ E)
    {C O : Set E} (hC : IsCompact C) (hC₀ : ∀ q ∈ C, q ≠ 0)
    (hO : IsOpen O) (hOC : O ⊆ C) (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {S : ℝ} (hS : 0 < S) (hnz : ∃ x : E, ‖x‖ ≠ 0)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ ball (0:E) (S/4) ∧ p.1 + p.2.1 • p.2.2 ∈ ball (0:E) (S/4))
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    ∃ δ > (0 : ℝ), ∃ C₀ > (0 : ℝ), ∃ Φ : MetricPhaseInput E → ℝ,
      ∃ Ψ : ℝ × (E × E) → ℝ,
        let B := ball (0:E) (S/4)
        ContDiffOn ℝ ∞ Φ ((Ioo (-δ) δ ×ˢ O) ×ˢ B) ∧
        ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)) ∧
        (∀ a ∈ Ioo (-δ) δ, ∀ w ∈ O, ∀ y ∈ B, Φ ((a,w),y) = a * Ψ (a,(w,y))) ∧
        ∀ a, |a| < δ → ∀ p ∈ K, ∃ q : E, ‖q‖ = 1 ∧
          0 < zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 q ∧
          (∀ w, ‖w‖ = 1 → (zoomAngularGradient Ψ a ((w,p.1),p.2) = 0 ↔ w = q ∨ w = -q)) ∧
          let d := dist (a • (p.1+p.2.1 • p.2.2)) (a • p.1)
          let ang := fun (w y : E) => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun v => Φ ((a,v),y)) w)
          ∀ τ w, ‖w‖ = 1 → 0 < d →
            ‖ang w (p.1+p.2.1 • p.2.2) - ang w p.1‖ ≤ τ →
            dist w q ≤ C₀ * τ / d ∨ dist w (-q) ≤ C₀ * τ / d := by
  obtain ⟨δ,hδ,ρ,hρ,Φ,F,T,R,hΦ,_,_,_,_,⟨ψ,hψ,heq,hflat,hinv,hodd⟩,_⟩ :=
    exists_actual_metricPhase hU hG hp hsym h0 hG0 hC hC₀ hO hOC hS hnz
  let B := ball (0:E) (S/4)
  let Ψ : ℝ × (E × E) → ℝ := fun w => ψ ((w.1,w.2.1),w.2.2)
  have hM : ContDiff ℝ ∞ (fun w : ℝ × (E × E) => ((w.1,w.2.1),w.2.2)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  have hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ B)) :=
    hψ.comp hM.contDiffOn (fun _ hw => ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩)
  obtain ⟨C₀,hC₀',ε,hε,hεδ,H⟩ := uniform_physical_retained_twoCap n hδ hO isOpen_ball (convex_ball _ _) hΨ
    (fun q hq y hy => hflat q y ⟨⟨⟨neg_lt_zero.mpr hδ,hδ⟩,hq⟩,hy⟩) hSphere
    (fun a ha q₁ hq₁ q₂ hq₂ y hy h => hinv a q₂ q₁ y ⟨⟨ha,hq₂⟩,hy⟩ ⟨⟨ha,hq₁⟩,hy⟩ h)
    (fun a ha q hq hnq y hy => hodd a q y ⟨⟨ha,hq⟩,hy⟩ ⟨⟨ha,hnq⟩,hy⟩)
    hK hends hunit
  have hsub : Ioo (-ε) ε ⊆ Ioo (-δ) δ := fun _ h => ⟨(neg_le_neg hεδ).trans_lt h.1,h.2.trans_le hεδ⟩
  refine ⟨ε,hε,C₀,hC₀',Φ,Ψ,hΦ.mono (Set.prod_mono (Set.prod_mono hsub Subset.rfl) Subset.rfl),
    hΨ.mono (Set.prod_mono hsub Subset.rfl),fun a ha w hw y hy => heq _ ⟨⟨hsub ha,hw⟩,hy⟩,fun a ha p hpk => ?_⟩
  obtain ⟨q,hq,hpos,hclass,_,Hcap⟩ := H a ha p hpk
  refine ⟨q,hq,hpos,hclass,?_⟩
  dsimp only
  intro τ w hw hd hsmall
  have haI : a ∈ Ioo (-δ) δ := hsub (abs_lt.mp ha)
  have hwO := hSphere w hw
  have hangle (y : E) (hy : y ∈ B) : (InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fun v => Φ ((a,v),y)) w) = a • retainedAngular Ψ (a,(w,y)) := by
    apply actualRetainedPair_physical_angular
    · exact (hΨ.contDiffAt ((isOpen_Ioo.prod (hO.prod isOpen_ball)).mem_nhds
        (show (a,(w,y)) ∈ Ioo (-δ) δ ×ˢ (O ×ˢ B) from ⟨haI,hwO,hy⟩))).differentiableAt (by simp)
    · filter_upwards [hO.mem_nhds hwO] with v hv
      exact heq _ ⟨⟨haI,hv⟩,hy⟩
  rw [hangle _ (hends p hpk).1, hangle _ (hends p hpk).2] at hsmall
  exact Hcap τ w hw hd hsmall

end Falconer
