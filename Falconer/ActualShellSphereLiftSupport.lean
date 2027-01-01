import Falconer.ActualShellSpherePhysical
import Falconer.ActualShellGlobalChartJets
import Falconer.AngularFootprintBounds

open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- On its actual positive hemisphere, the axial inverse is also a
right inverse of the unit gnomonic chart. -/
theorem shellAxialInverse_right (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0)
    (L : (ℝ×V)≃L[ℝ] E) (hL : ∀ t z, L (t,z)=t • e+T z)
    (w : E) (hw : ‖w‖=1) (ht : 0<(L.symm w).1) :
    gnomonicChart e T (shellAxialInverse L w)=w := by
  let t := (L.symm w).1
  let v := (L.symm w).2
  have htw : t • e+T v=w := by
    rw [← hL t v]
    exact L.apply_symm_apply w
  have heq : e+T (shellAxialInverse L w)=t⁻¹ • w := by
    calc
      e+T (shellAxialInverse L w) = e+t⁻¹ • T v := by
        change e+T (t⁻¹ • v) = _
        rw [T.map_smul]
      _ = t⁻¹ • (t • e+T v) := by
        rw [smul_add,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
      _ = t⁻¹ • w := by rw [htw]
  have hnorm : ‖e+T (shellAxialInverse L w)‖=Real.sqrt (1+‖shellAxialInverse L w‖^2) := by
    rw [←show ‖e+T (shellAxialInverse L w)‖^2=1+‖shellAxialInverse L w‖^2 by rw [norm_add_sq_real,he,ho,T.norm_map]; ring,
      Real.sqrt_sq (norm_nonneg _)]
  rw [gnomonicChart,←hnorm,heq]
  change radialNormalize (t⁻¹ • w)=w
  rw [radialNormalize_pos_smul_eq (inv_pos.mpr ht),radialNormalize,hw,inv_one,one_smul]

private theorem shell_directionalWord_eqOn_zero {I : Type} (axis : I→V) (word : List I)
    (f : V→ℂ) {U : Set V} (hU : IsOpen U) (hf : ∀ x∈U, f x=0) :
    ∀ x∈U, directionalWord (fun i _ => axis i) word f x=0 := by
  induction word with
  | nil => exact hf
  | cons i word ih =>
    intro x hx
    have H : directionalWord (fun i _ => axis i) word f =ᶠ[𝓝 x] fun _ => 0 :=
      by filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    simp [directionalWord,H.fderiv_eq,fderiv_const]

/-- Nonzero lifted derivatives force the very same closed angular
support test as the undifferentiated original symbol. In particular,
passing from (A) to (B) does not invent an angular witness or lose
any retained test. -/
theorem shellActualSphereLift_support
    [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace V] [BorelSpace V]
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0) (hL : ∀ t z, L (t,z)=t • e+T z)
    (hη : tsupport η⊆{w | 0<(L.symm w).1})
    (word : List (Fin (Module.finrank ℝ V))) (a : E×E→ℂ) (W : ℝ) (x w : E) (hw : ‖w‖=1)
    (hn : shellActualSphereLift η L e T word a W (x,w)≠0) :
    w∈tsupport (fun w => a (x,w)) := by
  have hηw : η w≠0 := by
    intro h
    apply hn
    simp [shellActualSphereLift,h]
  have ht := hη (subset_closure hηw)
  let y := shellAxialInverse L w
  have heq : gnomonicChart e T y=w := shellAxialInverse_right e T he ho L hL w hw ht
  by_contra hbad
  let U : Set E := (tsupport (fun w => a (x,w)))ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  let V₀ : Set V := (gnomonicChart e T) ⁻¹' U
  have hV₀ : IsOpen V₀ := hU.preimage (gnomonicChart_contDiff e T).continuous
  have hy : y∈V₀ := by
    change gnomonicChart e T y∈U
    rw [heq]
    exact hbad
  have hzero : ∀ v∈V₀, a (x,gnomonicChart e T v)=0 := by
    intro v hv
    by_contra h
    exact hv (subset_closure h)
  have H := shell_directionalWord_eqOn_zero (fun k => stdOrthonormalBasis ℝ V k) word _ hV₀ hzero y hy
  apply hn
  change η w • (directionalWord (fun k _ => stdOrthonormalBasis ℝ V k) word
    (fun v => a (x,gnomonicChart e T v)) y / ((W^word.length:ℝ):ℂ))=0
  rw [H,zero_div,smul_zero]

end
end Falconer
