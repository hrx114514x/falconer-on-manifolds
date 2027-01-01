import Falconer.RenGraphCoarseImage
import Falconer.RenActualBushPlateBridge
import Falconer.RenActualGraphPlateTests

namespace Falconer
noncomputable section
open Classical Set Metric
open scoped InnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Normalization is quantitatively Lipschitz at the actual
nonzero chart vectors, with no sign ambiguity. -/
theorem renUnit_sub_bound_one (x y : E) (hx : 1≤‖x‖) (hy : 1≤‖y‖) :
    ‖renUnit x-renUnit y‖≤2*‖x-y‖ := by
  have hx' : 0<‖x‖ := by linarith
  have hy' : 0<‖y‖ := by linarith
  have hyu : ‖renUnit y‖=1 := renUnit_norm (norm_ne_zero_iff.mp hy'.ne')
  have hyv : ‖y‖ • renUnit y=y := by
    unfold renUnit
    rw [smul_smul,mul_inv_cancel₀ hy'.ne',one_smul]
  have he : x-‖x‖ • renUnit y = (x-y)+(‖y‖-‖x‖) • renUnit y := by
    rw [sub_smul,hyv]
    abel
  have hb : ‖x-‖x‖ • renUnit y‖≤2*‖x-y‖ := by
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,hyu,mul_one,abs_sub_comm]
    linarith [abs_norm_sub_norm_le x y]
  rw [show renUnit x-renUnit y = ‖x‖⁻¹ • (x-‖x‖ • renUnit y) by
    rw [renUnit,smul_sub,smul_smul,inv_mul_cancel₀ hx'.ne',one_smul],
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx')]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hx'.le)).trans
    (by simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hx) (by positivity : 0≤2*‖x-y‖))

namespace RenGraphNetTube

theorem physical_raw_axis_norm_ge_one (b : OrthonormalBasis (Fin d) ℝ E)
    (δ : ℝ) (T : RenGraphNetTube d) :
    1≤‖renGraphLift b (T.sl δ)‖ := by
  have h := abs_real_inner_le_norm (b T.chart) (renGraphLift b (T.sl δ))
  rw [b.norm_eq_one,one_mul,←b.repr_apply_apply,renGraphLift_coord] at h
  simpa [sl] using h

theorem coarseTag_axis_bound (b : OrthonormalBasis (Fin d) ℝ E)
    {δ Δ : ℝ} (hΔ : 0<Δ) (T : RenGraphNetTube d) :
    ‖(T.coarseTag δ Δ).physicalAxis b Δ-T.physicalAxis b δ‖≤2*(d:ℝ)*Δ := by
  let U := T.coarseTag δ Δ
  have h := renUnit_sub_bound_one (renGraphLift b (U.sl Δ)) (renGraphLift b (T.sl δ))
    (physical_raw_axis_norm_ge_one b Δ U) (physical_raw_axis_norm_ge_one b δ T)
  have hraw := renGraphLift_coord_bound b (U.sl Δ-T.sl δ) hΔ.le
    (fun i => coarseTag_sl_error (δ:=δ) hΔ T i)
  rw [renGraphLift_sub] at hraw
  exact h.trans (by linarith)

theorem coarseTag_anchor_bound (b : OrthonormalBasis (Fin d) ℝ E)
    {δ Δ : ℝ} (hΔ : 0<Δ) (T : RenGraphNetTube d) :
    ‖(T.coarseTag δ Δ).physicalAnchor b Δ-T.physicalAnchor b δ‖≤(d:ℝ)*Δ := by
  change ‖renGraphLift b ((T.coarseTag δ Δ).it Δ)-renGraphLift b (T.it δ)‖≤_
  rw [←renGraphLift_sub]
  exact renGraphLift_coord_bound b _ hΔ.le (fun i => coarseTag_it_error (δ:=δ) hΔ T i)

/-- Every actual incident fine graph tag has a uniformly bounded
physical intercept from the original point box. -/
theorem anchor_norm_from_hit (b : OrthonormalBasis (Fin d) ℝ E)
    {δ B C : ℝ} (hδ : 0<δ) (hB : 0≤B) (hC : 0≤C)
    (T : RenGraphNetTube d) (x : Fin d → ℝ)
    (hx : ∀ i, |x i|≤B) (hs : ∀ i, |T.sl δ i|≤2) (hhit : T.hit δ (C*δ) x) :
    ‖T.physicalAnchor b δ‖≤(d:ℝ)*(3*B+C*δ) := by
  apply renGraphLift_coord_bound b _ (by positivity)
  intro i
  have heq : T.it δ i = x i-T.sl δ i*x T.chart-(x i-(T.sl δ i*x T.chart+T.it δ i)) := by ring
  rw [heq]
  have h1 := abs_sub (x i-T.sl δ i*x T.chart) (x i-(T.sl δ i*x T.chart+T.it δ i))
  have h2 := abs_sub (x i) (T.sl δ i*x T.chart)
  have h3 : |T.sl δ i*x T.chart|≤2*B := by
    rw [abs_mul]
    exact mul_le_mul (hs i) (hx T.chart) (abs_nonneg _) (by norm_num)
  linarith [hhit i,hx i]

end RenGraphNetTube

/-- Perturbing the physical line's axis and intercept perturbs the
perpendicular anchor by a uniform quantitative amount. -/
theorem renPerpendicular_two_parameter_bound (v w a b : E)
    (hv : ‖v‖=1) (hw : ‖w‖=1) :
    ‖renPerpendicular v a-renPerpendicular w b‖≤2*‖a-b‖+2*‖b‖*‖v-w‖ := by
  have h1 : ‖renPerpendicular v a-renPerpendicular v b‖≤2*‖a-b‖ := by
    rw [renPerpendicular_sub]
    exact renPerpendicular_norm v _ hv.le
  have he : renPerpendicular v b-renPerpendicular w b =
      ⟪b,w⟫_ℝ • (w-v)+⟪b,w-v⟫_ℝ • v := by
    unfold renPerpendicular
    rw [inner_sub_right,smul_sub,sub_smul]
    abel
  have h2 : ‖renPerpendicular v b-renPerpendicular w b‖≤2*‖b‖*‖v-w‖ := by
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hv,mul_one,norm_sub_rev w v]
    have hA := abs_real_inner_le_norm b w
    rw [hw,mul_one] at hA
    have hB := abs_real_inner_le_norm b (w-v)
    rw [norm_sub_rev w v] at hB
    nlinarith [mul_le_mul_of_nonneg_right hA (norm_nonneg (v-w))]
  have h := norm_sub_le (renPerpendicular v a-renPerpendicular v b) (-(renPerpendicular v b-renPerpendicular w b))
  rw [norm_neg,sub_neg_eq_add,sub_add_sub_cancel] at h
  exact h.trans (by linarith)

namespace RenGraphNetTube

theorem coarseTag_perp_anchor_bound (b : OrthonormalBasis (Fin d) ℝ E)
    {δ Δ B : ℝ} (hΔ : 0<Δ) (T : RenGraphNetTube d)
    (hB : ‖T.physicalAnchor b δ‖≤B) :
    ‖(T.coarseTag δ Δ).physicalPerpAnchor b Δ-T.physicalPerpAnchor b δ‖
      ≤(2*(d:ℝ)+4*B*d)*Δ := by
  let U := T.coarseTag δ Δ
  have h := renPerpendicular_two_parameter_bound (U.physicalAxis b Δ) (T.physicalAxis b δ)
      (U.physicalAnchor b Δ) (T.physicalAnchor b δ)
      (U.physicalAxis_unit b Δ) (T.physicalAxis_unit b δ)
  have h1 := coarseTag_anchor_bound b (δ:=δ) hΔ T
  have h2 := coarseTag_axis_bound b (δ:=δ) hΔ T
  have hB0 := (norm_nonneg _).trans hB
  have h3 := mul_le_mul hB h2 (norm_nonneg _) hB0
  exact h.trans (by linarith)

/-- Actual coarse affine plate containment pulls back to an enlarged
fine plate test under the same exact original parameter label. The
fine axis segment is shadowed by the coarse axis segment with the same
real longitudinal parameter. -/
theorem coarseTag_plate_pullback (b : OrthonormalBasis (Fin d) ℝ E)
    {δ Δ B ef ec r : ℝ} (hΔ : 0<Δ) (hec : 0≤ec) (T : RenGraphNetTube d)
    (hB : ‖T.physicalAnchor b δ‖≤B)
    (c : E) (W : Submodule ℝ E)
    (hc : renPlateTubeInside ((T.coarseTag δ Δ).physicalPerpAnchor b Δ)
      ((T.coarseTag δ Δ).physicalAxis b Δ) ec Wᗮ.orthogonalProjection c r) :
    renPlateTubeInside (T.physicalPerpAnchor b δ) (T.physicalAxis b δ) ef
      Wᗮ.orthogonalProjection c (r+ef+(4*(d:ℝ)+4*B*d)*Δ) := by
  let U := T.coarseTag δ Δ
  let v := T.physicalAxis b δ
  let w := U.physicalAxis b Δ
  let a := T.physicalPerpAnchor b δ
  let a' := U.physicalPerpAnchor b Δ
  let L := Wᗮ.orthogonalProjection
  have h1 := coarseTag_perp_anchor_bound b (δ:=δ) hΔ T hB
  have h2 := coarseTag_axis_bound b (δ:=δ) hΔ T
  intro y hy
  obtain ⟨s,hs,hnear⟩ := hy
  let z := a'+s • w
  have hz : ‖L (z-c)‖≤r := hc z ⟨s,hs,by change ‖z-z‖≤ec; simpa using hec⟩
  have heq : (a+s • v)-z=(a-a')+s • (v-w) := by simp only [z,smul_sub]; abel
  have hnear' : ‖(a+s • v)-z‖≤(4*(d:ℝ)+4*B*d)*Δ := by
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,norm_sub_rev a a',norm_sub_rev v w]
    have hh := mul_le_mul hs h2 (norm_nonneg _) (by norm_num)
    linarith
  have hyz : ‖y-z‖≤ef+(4*(d:ℝ)+4*B*d)*Δ := by
    exact (norm_sub_le_norm_sub_add_norm_sub y (a+s • v) z).trans (add_le_add hnear hnear')
  change ‖L (y-c)‖≤_
  have hh : ‖L (y-z)‖≤‖y-z‖ := (L.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_right Wᗮ.orthogonalProjection_norm_le (norm_nonneg (y-z)))
  rw [show y-c=(y-z)+(z-c) by abel,map_add]
  exact (norm_add_le _ _).trans (by linarith)

end RenGraphNetTube
end
end Falconer
