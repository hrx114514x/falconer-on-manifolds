import Falconer.PlateActualFreeCover
import Falconer.PlateActualTransverseCount

open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The first actual normal block and a scalar row realized by the
second actual normal block, together with a fixed free-coordinate
projection, give an invertible derivative. -/
theorem plateCanonicalTransverse_selected
    (H H' : Submodule ℝ E) (T T' : E ≃L[ℝ] E)
    (n : E) (hn : ‖n‖ = 1) (hn' : n ∈ (plateActualTangent H' T')ᗮ)
    {M Δ : ℝ} (hM : 0 < M) (hT : ‖T.symm.toContinuousLinearMap‖ ≤ M)
    (hT' : ‖T'.symm.toContinuousLinearMap‖ ≤ M)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hcross : Δ ≤ ‖plateOrthProj (plateActualTangent H T) n‖) :
    ∃ B' : E →L[ℝ] ℝ, ∃ w : E,
      ‖w‖ = 1 ∧ w ∈ plateActualTangent H T ∧
      let Z₀ := plateActualFreeMap (plateActualTangent H T) w
      ‖B'‖ ≤ M ∧ ‖Z₀‖ ≤ 2 ∧
      (∀ z, |B' z| ≤ M * ‖H'ᗮ.orthogonalProjection z‖) ∧
      ∀ v : E, (Δ/(2*M+2))*‖v‖ ≤
        ‖(plateActualNormal H T v, B' (T' v), Z₀ v)‖ := by
  let V := plateActualTangent H T
  let P := plateOrthProj V
  let w := ‖P n‖⁻¹ • P n
  let Z₀ := P - ((innerSL ℝ w).smulRight w).comp P
  obtain ⟨B',hB',hrow⟩ := plateActualFrozen_normal_row H' T' n hn hn'
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hΔ.trans_le hcross)),
      inv_mul_cancel₀ (hΔ.trans_le hcross).ne']
  have hp : ‖P‖ ≤ 1 := by
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [Submodule.norm_subtypeL_le V, Submodule.orthogonalProjection_norm_le V,
        norm_nonneg V.orthogonalProjection,norm_nonneg V.subtypeL])
  have hz : ‖Z₀‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    change ‖P v - ⟪w,P v⟫_ℝ • w‖ ≤ 2*‖v‖
    have hi : |⟪w,P v⟫_ℝ| ≤ ‖P v‖ := by simpa [hw] using abs_real_inner_le_norm w (P v)
    have hv : ‖P v‖ ≤ ‖v‖ := (P.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hp (norm_nonneg v))
    have h := norm_sub_le (P v) (⟪w,P v⟫_ℝ • w)
    rw [norm_smul,Real.norm_eq_abs,hw,mul_one] at h
    linarith
  have hwV : w ∈ V := V.smul_mem _ (V.orthogonalProjection n).property
  refine ⟨B',w,hw,hwV,hB'.trans hT',hz, ?_,fun v => ?_⟩
  · intro z
    exact (plateActualTransverse_row_band H' T' n hn' B' hrow z).trans
      (mul_le_mul_of_nonneg_right (hB'.trans hT') (norm_nonneg _))
  · let A := (plateActualNormal H T).prod ((B'.comp T'.toContinuousLinearMap).prod Z₀)
    have hD : ∀ v : E, M⁻¹*‖v-P v‖ ≤ ‖plateActualNormal H T v‖ := by
      intro v
      have hh := plateActualNormal_quotient H T v
      have hh' := hh.trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hM).mpr (by simpa [P,plateOrthProj,V,mul_comm] using hh')
    have hDb (v : E) : ‖plateActualNormal H T v‖ ≤ ‖A v‖ := by
      change ‖_‖ ≤ max ‖plateActualNormal H T v‖ _
      exact le_max_left _ _
    have hRb (v : E) : |⟪n,v⟫_ℝ| ≤ ‖A v‖ := by
      rw [← hrow v, ← Real.norm_eq_abs]
      change ‖B' (T' v)‖ ≤ max _ (max ‖B' (T' v)‖ _)
      exact (le_max_left _ _).trans (le_max_right _ _)
    have hZb (v : E) : ‖P v - ⟪‖P n‖⁻¹ • P n,P v⟫_ℝ • (‖P n‖⁻¹ • P n)‖ ≤ ‖A v‖ := by
      change ‖Z₀ v‖ ≤ max _ (max _ ‖Z₀ v‖)
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hl := plate_frozen_square_lower P (plateOrthProj_idem V) (plateOrthProj_selfAdjoint V)
      (plateActualNormal H T) A n hn (inv_pos.mpr hM) hΔ hΔ1 hcross hD
      hDb hRb hZb v
    have he : 2/M⁻¹+2 = 2*M+2 := by field_simp
    rw [he] at hl
    exact hl

/-- The actual nonlinear plate-pair on a convex target ball inherits the
frozen lower bound, for sufficiently small radius relative to the
projector gap. The constrained blocks are bounded by the two plate
band widths. Thus only free-coordinate target boxes need to be counted. -/
theorem plateCanonicalTransverse_local_boxes
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ (x x' y₀ : E) (S : Set E) (H H' : Submodule ℝ E)
      (T T' : E ≃L[ℝ] E) (n : E) (M Δ h : ℝ),
      Convex ℝ S → (x,y₀) ∈ K → (x',y₀) ∈ K →
      (∀ y ∈ S, (x,y) ∈ K ∧ (x',y) ∈ K) → S ⊆ closedBall y₀ h →
      T.toContinuousLinearMap = plateActualSpatialD Log (x,y₀) →
      T'.toContinuousLinearMap = plateActualSpatialD Log (x',y₀) →
      ‖n‖ = 1 → n ∈ (plateActualTangent H' T')ᗮ →
      0 < M → ‖T.symm.toContinuousLinearMap‖ ≤ M → ‖T'.symm.toContinuousLinearMap‖ ≤ M →
      0 < Δ → Δ ≤ 1 → Δ ≤ ‖plateOrthProj (plateActualTangent H T) n‖ →
      0 ≤ h → max 1 M * (C*h) ≤ (Δ/(2*M+2))/2 →
      ∃ B' : E →L[ℝ] ℝ, ∃ w : E,
        ‖w‖ = 1 ∧ w ∈ plateActualTangent H T ∧
        let Z₀ := plateActualFreeMap (plateActualTangent H T) w
        ‖B'‖ ≤ M ∧ ‖Z₀‖ ≤ 2 ∧
        ∀ y ∈ S, ∀ z ∈ S, ∀ r : ℝ, 0 ≤ r →
          ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ r →
          ‖Hᗮ.orthogonalProjection (Log (x,z))‖ ≤ r →
          ‖H'ᗮ.orthogonalProjection (Log (x',y))‖ ≤ r →
          ‖H'ᗮ.orthogonalProjection (Log (x',z))‖ ≤ r →
          dist (Z₀ y) (Z₀ z) ≤ r →
          dist y z ≤ 4*(max 1 M)*(2*M+2)*r/Δ := by
  obtain ⟨C,hC,hErr⟩ := plateActualFrozen_pair_error (F := E) (G := ℝ) (Z := E) Log hU hL hK hcK hsub
  refine ⟨C,hC,fun x x' y₀ S H H' T T' n M Δ h hc hx hx' hdom hball
    hT hT' hn hn' hM hInv hInv' hΔ hΔ1 hcross hh hscale => ?_⟩
  obtain ⟨B',w,hw,hwV,hB,hZ,hband,hLower⟩ := plateCanonicalTransverse_selected H H' T T' n hn hn'
    hM hInv hInv' hΔ hΔ1 hcross
  let Z₀ := plateActualFreeMap (plateActualTangent H T) w
  let f := fun y => (Hᗮ.orthogonalProjection (Log (x,y)), B' (Log (x',y)), Z₀ y)
  let A := (plateActualNormal H T).prod ((B'.comp T'.toContinuousLinearMap).prod Z₀)
  have hlow : ∀ v : E, (Δ/(2*M+2))*‖v‖ ≤ ‖A v‖ := hLower
  have hTaylor : ∀ y ∈ S, ∀ z ∈ S, ‖f y-f z-A (y-z)‖ ≤ (Δ/(2*M+2)/2)*‖y-z‖ := by
    intro y hy z hz
    have he := hErr x x' y₀ S h hc hx hx' hdom hball (Hᗮ.subtypeL.comp Hᗮ.orthogonalProjection) B' Z₀ y hy z hz
    dsimp only at he
    rw [← hT,← hT'] at he
    change ‖f y-f z-A (y-z)‖ ≤ _ at he
    have hQ : ‖Hᗮ.subtypeL.comp Hᗮ.orthogonalProjection‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [Submodule.norm_subtypeL_le Hᗮ,Submodule.orthogonalProjection_norm_le Hᗮ,norm_nonneg Hᗮ.subtypeL,norm_nonneg Hᗮ.orthogonalProjection])
    have hb := max_le_max hQ hB
    refine he.trans ?_
    calc
      _ ≤ max 1 M * (C*h*‖y-z‖) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (max 1 M*(C*h))*‖y-z‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
  refine ⟨B',w,hw,hwV,hB,hZ,fun y hy z hz r hr h1 h2 h3 h4 hf => ?_⟩
  have hd := plateActualFrozen_distance_lower f A S (by positivity) hlow hTaylor y hy z hz
  have hcon1 : dist (Hᗮ.orthogonalProjection (Log (x,y))) (Hᗮ.orthogonalProjection (Log (x,z))) ≤ 2*r := by
    rw [dist_eq_norm]
    linarith [norm_sub_le (Hᗮ.orthogonalProjection (Log (x,y))) (Hᗮ.orthogonalProjection (Log (x,z)))]
  have hcon2 : dist (B' (Log (x',y))) (B' (Log (x',z))) ≤ 2*M*r := by
    rw [Real.dist_eq]
    have hy' := (hband (Log (x',y))).trans (mul_le_mul_of_nonneg_left h3 hM.le)
    have hz' := (hband (Log (x',z))).trans (mul_le_mul_of_nonneg_left h4 hM.le)
    linarith [abs_sub (B' (Log (x',y))) (B' (Log (x',z)))]
  have hb : dist (f y) (f z) ≤ 2*max 1 M*r := by
    change max _ (max _ _) ≤ _
    apply max_le
    · exact hcon1.trans (by nlinarith [le_max_left (1:ℝ) M])
    · apply max_le
      · exact hcon2.trans (by nlinarith [le_max_right (1:ℝ) M])
      · exact hf.trans (by nlinarith [le_max_left (1:ℝ) M])
  have he := hd.trans hb
  apply (le_div_iff₀ hΔ).mpr
  have hp := (div_le_iff₀ (by positivity : 0 < 2*M+2)).mp
    (show Δ * dist y z / (2*M+2) ≤ 4*max 1 M*r by
      calc
        _ = 2*(Δ/(2*M+2)/2*dist y z) := by ring
        _ ≤ _ := by linarith)
  nlinarith only [hp]

/-- The actual canonical free block has the dimension of the source
plane minus one, in either orientation selected by the gap. -/
theorem plateCanonicalTransverse_local_mass [MeasurableSpace E] [BorelSpace E]
    (Log : E × E → E) {U K : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ Log U)
    (hK : IsCompact K) (hcK : Convex ℝ K) (hsub : K ⊆ U) :
    ∃ C ≥ (0:ℝ), ∀ (x x' y₀ : E) (S : Set E) (H H' : Submodule ℝ E)
      (T T' : E ≃L[ℝ] E) (M δ h R r F : ℝ) (k : ℕ) (μ : Measure E),
      Convex ℝ S → (x,y₀) ∈ K → (x',y₀) ∈ K →
      (∀ y ∈ S, (x,y) ∈ K ∧ (x',y) ∈ K) → S ⊆ closedBall y₀ h →
      T.toContinuousLinearMap = plateActualSpatialD Log (x,y₀) →
      T'.toContinuousLinearMap = plateActualSpatialD Log (x',y₀) →
      Module.finrank ℝ H = k → Module.finrank ℝ H' = k →
      0 < M → ‖T.symm.toContinuousLinearMap‖ ≤ M → ‖T'.symm.toContinuousLinearMap‖ ≤ M →
      0 < δ → δ ≤ 1 →
      δ < ‖plateOrthProj (plateActualTangent H T) -
        plateOrthProj (plateActualTangent H' T')‖ →
      0 ≤ h → max 1 M * (C*h) ≤ (δ/2/(2*M+2))/2 →
      0 ≤ R → (∀ y ∈ S, ‖y‖ ≤ R) → 0 < r → 0 ≤ F →
      (∀ y, μ (closedBall y (4*(max 1 M)*(2*M+2)*r/(δ/2))) ≤ ENNReal.ofReal F) →
      μ {y ∈ S | ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ r ∧
        ‖H'ᗮ.orthogonalProjection (Log (x',y))‖ ≤ r} ≤
        ENNReal.ofReal ((8*R/r+1)^(k-1)) * ENNReal.ofReal F := by
  obtain ⟨C,hC,hlocal⟩ := plateCanonicalTransverse_local_boxes Log hU hL hK hcK hsub
  refine ⟨C,hC,?_⟩
  intro x x' y₀ S H H' T T' M δ h R r F k μ hc hx hx' hdom hball hT hT' hk hk' hM hi hi' hd hd1 hgap hh hs hR hRbound hr hF hmass
  let V := plateActualTangent H T
  let V' := plateActualTangent H' T'
  let A := {y ∈ S | ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ r ∧
        ‖H'ᗮ.orthogonalProjection (Log (x',y))‖ ≤ r}
  have aux (W : Submodule ℝ E) (w : E) (hw : ‖w‖ = 1) (hwW : w ∈ W)
      (hwk : Module.finrank ℝ W = k) (hZ : ‖plateActualFreeMap W w‖ ≤ 2)
      (hdiam : ∀ y ∈ A, ∀ z ∈ A, dist (plateActualFreeMap W w y) (plateActualFreeMap W w z) ≤ r →
        dist y z ≤ 4*(max 1 M)*(2*M+2)*r/(δ/2)) :
      μ A ≤ ENNReal.ofReal ((8*R/r+1)^(k-1)) * ENNReal.ofReal F := by
    have hb : ∀ y ∈ A, ‖plateActualFreeMap W w y‖ ≤ 2*R := by
      intro y hy
      exact ((plateActualFreeMap W w).le_opNorm y).trans
        (mul_le_mul hZ (hRbound y hy.1) (norm_nonneg _) (by norm_num))
    have h := plateActualFreeCover_mass W w hw hwW μ A (M := 2*R) (r := r)
      (ρ := 4*(max 1 M)*(2*M+2)*r/(δ/2)) (H := F) (by positivity) hr
      (by positivity) hF hb hdiam hmass
    rw [hwk] at h
    rw [show 4*(2*R)/r+1 = 8*R/r+1 by ring] at h
    exact h
  rcases plate_projection_transverse_normal (plateOrthProj V) (plateOrthProj V') hd.le
    (plateOrthProj_idem V) (plateOrthProj_idem V') (plateOrthProj_selfAdjoint V)
    (plateOrthProj_selfAdjoint V') (plateOrthProj_complement_norm V)
    (plateOrthProj_complement_norm V') hgap with ⟨n,hn,hzero,hnorm⟩ | ⟨n,hn,hzero,hnorm⟩
  · obtain ⟨B,w,hw,hwV,hB,hZ,hdiam⟩ := hlocal x x' y₀ S H H' T T' n M (δ/2) h hc hx hx' hdom hball hT hT'
      hn (plateOrthProj_ker V' n hzero) hM hi hi' (by positivity) (by linarith) hnorm.le hh hs
    have hVk : Module.finrank ℝ V = k := by
      dsimp [V]; rw [plateActualTangent_eq_image,LinearEquiv.finrank_map_eq,hk]
    exact aux V w hw hwV hVk hZ (fun y hy z hz hf => hdiam y hy.1 z hz.1 r hr.le hy.2.1 hz.2.1 hy.2.2 hz.2.2 hf)
  · obtain ⟨B,w,hw,hwV,hB,hZ,hdiam⟩ := hlocal x' x y₀ S H' H T' T n M (δ/2) h hc hx' hx
      (fun y hy => ⟨(hdom y hy).2,(hdom y hy).1⟩) hball hT' hT
      hn (plateOrthProj_ker V n hzero) hM hi' hi (by positivity) (by linarith) hnorm.le hh hs
    have hVk : Module.finrank ℝ V' = k := by
      dsimp [V']; rw [plateActualTangent_eq_image,LinearEquiv.finrank_map_eq,hk']
    exact aux V' w hw hwV hVk hZ (fun y hy z hz hf => hdiam y hy.1 z hz.1 r hr.le hy.2.2 hz.2.2 hy.2.1 hz.2.1 hf)

end
end Falconer
