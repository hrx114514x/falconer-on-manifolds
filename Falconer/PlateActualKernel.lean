import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone
import Mathlib.Tactic

/-! Kernel and quotient estimates for the actual invertible logarithmic
derivative, using the orthogonal nearest-point property. -/
open Set Filter
open scoped InnerProductSpace Topology

namespace Falconer
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def plateActualNormal (H : Submodule ℝ E) (T : E ≃L[ℝ] E) : E →L[ℝ] Hᗮ :=
  Hᗮ.orthogonalProjection.comp T.toContinuousLinearMap

def plateActualTangent (H : Submodule ℝ E) (T : E ≃L[ℝ] E) : Submodule ℝ E :=
  LinearMap.ker (plateActualNormal H T).toLinearMap

theorem plateActualNormal_mem_kernel (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (v : E) : v ∈ plateActualTangent H T ↔ T v ∈ H := by
  change Hᗮ.orthogonalProjection (T v) = 0 ↔ T v ∈ H
  rw [Submodule.orthogonalProjection_eq_zero_iff, H.orthogonal_orthogonal]

theorem plateActualTangent_eq_image (H : Submodule ℝ E) (T : E ≃L[ℝ] E) :
    plateActualTangent H T = H.map T.symm.toLinearEquiv.toLinearMap := by
  ext v
  rw [plateActualNormal_mem_kernel, Submodule.mem_map]
  constructor
  · intro hv
    exact ⟨T v,hv,T.symm_apply_apply v⟩
  · rintro ⟨w,hw,rfl⟩
    change T (T.symm w) ∈ H
    rwa [T.apply_symm_apply]

theorem plateActualNormal_right_inverse (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (w : Hᗮ) : plateActualNormal H T (T.symm (w : E)) = w := by
  simp [plateActualNormal]

theorem plateActualNormal_correction (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (v : E) : v - T.symm (plateActualNormal H T v : E) ∈ plateActualTangent H T := by
  change plateActualNormal H T (v - T.symm (plateActualNormal H T v : E)) = 0
  rw [map_sub,plateActualNormal_right_inverse,sub_self]

theorem plateActualNormal_quotient (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (v : E) :
    ‖v - ((plateActualTangent H T).orthogonalProjection v : E)‖ ≤
      ‖T.symm.toContinuousLinearMap‖ * ‖plateActualNormal H T v‖ := by
  let V := plateActualTangent H T
  let w : V := ⟨v - T.symm (plateActualNormal H T v : E),
    plateActualNormal_correction H T v⟩
  rw [Submodule.orthogonalProjection_minimal]
  refine (ciInf_le ?_ w).trans ?_
  · exact ⟨0,by rintro _ ⟨x,rfl⟩; positivity⟩
  · change ‖v - (v - T.symm (plateActualNormal H T v : E))‖ ≤ _
    rw [show v - (v - T.symm (plateActualNormal H T v : E)) =
      T.symm (plateActualNormal H T v : E) by abel]
    exact T.symm.toContinuousLinearMap.le_opNorm _

/-- The lower transverse bound uses only the norm of the actual inverse
and not a separately chosen singular value. -/
theorem plateActualNormal_transverse (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (v : E) (hv : v ∈ (plateActualTangent H T)ᗮ) {M : ℝ}
    (hM : 0 < M) (hInv : ‖T.symm.toContinuousLinearMap‖ ≤ M) :
    M⁻¹ * ‖v‖ ≤ ‖plateActualNormal H T v‖ := by
  have h := plateActualNormal_quotient H T v
  have hp := Submodule.orthogonalProjection_eq_zero_iff.mpr hv
  rw [hp] at h
  simp only [Submodule.coe_zero, sub_zero] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hM).mpr (by simpa [mul_comm] using h')

/-- Reverse radial motion has its true normal component controlled by
the logarithmic band error. -/
theorem plateActualNormal_reverse_bound (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (v z : E) {ρ ρ₀ M C r : ℝ} (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hrad : T v = (-ρ⁻¹) • z) (hInv : ‖T.symm.toContinuousLinearMap‖ ≤ M)
    (hM : 0 ≤ M) (hband : ‖Hᗮ.orthogonalProjection z‖ ≤ C*r) :
    ‖v - ((plateActualTangent H T).orthogonalProjection v : E)‖ ≤
      M*C*r/ρ₀ := by
  have h := plateActualNormal_quotient H T v
  have hD : ‖plateActualNormal H T v‖ ≤ C*r/ρ₀ := by
    simp only [plateActualNormal,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,hrad,map_smul,norm_smul,Real.norm_eq_abs,
      abs_neg,abs_of_nonneg (inv_nonneg.mpr (hρ₀.le.trans hρ))]
    calc
      _ ≤ ρ⁻¹*(C*r) := mul_le_mul_of_nonneg_left hband (inv_nonneg.mpr (hρ₀.le.trans hρ))
      _ = C*r/ρ := by ring
      _ ≤ C*r/ρ₀ := div_le_div_of_nonneg_left ((norm_nonneg _).trans hband) hρ₀ hρ
  calc
    _ ≤ M * ‖plateActualNormal H T v‖ :=
      h.trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
    _ ≤ M*(C*r/ρ₀) := mul_le_mul_of_nonneg_left hD hM
    _ = _ := by ring

/-- The same representative kernel controls a shifted direction,
without switching plane after the pin shift. -/
theorem plateActualNormal_shifted_bound (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (v w z : E) {ρ ρ₀ M C r A : ℝ} (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hrad : T v = (-ρ⁻¹) • z) (hInv : ‖T.symm.toContinuousLinearMap‖ ≤ M)
    (hM : 0 ≤ M) (hband : ‖Hᗮ.orthogonalProjection z‖ ≤ C*r)
    (hshift : ‖w-v‖ ≤ A*r) :
    Metric.infDist w (plateActualTangent H T : Set E) ≤ (A+M*C/ρ₀)*r := by
  let p := (plateActualTangent H T).orthogonalProjection v
  have h := plateActualNormal_reverse_bound H T v z hρ₀ hρ hrad hInv hM hband
  apply (Metric.infDist_le_dist_of_mem p.property).trans
  rw [dist_eq_norm,show w-(p:E) = (w-v)+(v-(p:E)) by abel]
  calc
    _ ≤ ‖w-v‖ + ‖v-(p:E)‖ := norm_add_le _ _
    _ ≤ A*r + M*C*r/ρ₀ := add_le_add hshift h
    _ = _ := by ring

/-- Turn the two actual collar derivative identities into a continuous
linear equivalence whose inverse is exactly the exponential derivative. -/
def plateActualDerivativeEquiv (Dlog Dexp : E →L[ℝ] E)
    (hleft : Dexp.comp Dlog = ContinuousLinearMap.id ℝ E)
    (hright : Dlog.comp Dexp = ContinuousLinearMap.id ℝ E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofUnit ⟨Dlog,Dexp,hright,hleft⟩

theorem plateActualDerivativeEquiv_apply (Dlog Dexp : E →L[ℝ] E)
    (hleft : Dexp.comp Dlog = ContinuousLinearMap.id ℝ E)
    (hright : Dlog.comp Dexp = ContinuousLinearMap.id ℝ E) :
    (plateActualDerivativeEquiv Dlog Dexp hleft hright).toContinuousLinearMap = Dlog ∧
    (plateActualDerivativeEquiv Dlog Dexp hleft hright).symm.toContinuousLinearMap = Dexp := by
  constructor <;> ext x <;> rfl


/-- The actual reversed direction is read from the very same inverse ray. -/
theorem plateActualNormal_ray_bound (H : Submodule ℝ E) (T : E ≃L[ℝ] E)
    (Exp Log : E → E) (γ : ℝ → E) (S : Set E) (v w u : E)
    {ρ ρ₀ M C r : ℝ}
    (hγ : HasDerivAt γ w 1) (hLog : HasFDerivAt Log T.toContinuousLinearMap (γ 1))
    (hscale : ∀ t ∈ Icc (0:ℝ) 1, γ t = Exp (t • v))
    (hS : ∀ t ∈ Icc (0:ℝ) 1, t • v ∈ S)
    (hinv : LeftInvOn Log Exp S)
    (hu : u = (-ρ⁻¹) • w)
    (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hInv : ‖T.symm.toContinuousLinearMap‖ ≤ M) (hM : 0 ≤ M)
    (hband : ‖Hᗮ.orthogonalProjection (Log (γ 1))‖ ≤ C*r) :
    ‖u - ((plateActualTangent H T).orthogonalProjection u : E)‖ ≤ M*C*r/ρ₀ := by
  have hray (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Log (γ t) = t • v := by
    rw [hscale t ht,hinv (hS t ht)]
  have h1 := (hLog.comp_hasDerivAt 1 hγ).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have h2 : HasDerivWithinAt (fun t : ℝ => Log (γ t)) v (Icc 0 1) 1 := by
    have h := ((hasDerivAt_id (1:ℝ)).smul_const v).hasDerivWithinAt (s := Icc (0:ℝ) 1)
    exact (by simpa only [one_smul,id_eq] using h.congr_of_mem hray (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩))
  have huniq := uniqueDiffOn_Icc_zero_one 1 ⟨zero_le_one,le_rfl⟩
  have hd : T w = v := (h1.derivWithin huniq).symm.trans (h2.derivWithin huniq)
  have hrad : T u = (-ρ⁻¹) • Log (γ 1) := by
    rw [hu,map_smul,hd,hray 1 ⟨zero_le_one,le_rfl⟩,one_smul]
  exact plateActualNormal_reverse_bound H T u _ hρ₀ hρ hrad hInv hM hband

/-- Instantiate the derivative equivalence on the genuine common chart.
The two identities are precisely those returned by metricLog_fiber_inverse;
the resulting quantitative statement contains no arbitrary replacement
of either derivative. -/
theorem plateActual_shared_collar_quotient
    (H : Submodule ℝ E) (Exp Log : E × E → E) (x y v : E)
    (hA : (fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))).comp
      (fderiv ℝ (fun q : E => Log (x,q)) y) = ContinuousLinearMap.id ℝ E)
    (hB : (fderiv ℝ (fun q : E => Log (x,q)) y).comp
      (fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))) = ContinuousLinearMap.id ℝ E) :
    let DL := fderiv ℝ (fun q : E => Log (x,q)) y
    let DE := fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))
    let A := Hᗮ.orthogonalProjection.comp DL
    let V := LinearMap.ker A.toLinearMap
    V = H.map DE.toLinearMap ∧
    ‖v - (V.orthogonalProjection v : E)‖ ≤ ‖DE‖ * ‖A v‖ := by
  dsimp only
  let DL := fderiv ℝ (fun q : E => Log (x,q)) y
  let DE := fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))
  let T := plateActualDerivativeEquiv DL DE hA hB
  have hT := plateActualDerivativeEquiv_apply DL DE hA hB
  have hnormal : plateActualNormal H T = Hᗮ.orthogonalProjection.comp DL := by
    unfold plateActualNormal
    rw [hT.1]
  have hmap : T.symm.toLinearEquiv.toLinearMap = DE.toLinearMap := by
    exact congrArg ContinuousLinearMap.toLinearMap hT.2
  have himage := plateActualTangent_eq_image H T
  unfold plateActualTangent at himage
  rw [hnormal,hmap] at himage
  refine ⟨himage,?_⟩
  have h := plateActualNormal_quotient H T v
  unfold plateActualTangent at h
  rw [hT.2,hnormal] at h
  exact h


/-- Genuine common-collar backward derivative estimate in the kernel
of the actual projected spatial logarithmic derivative. -/
theorem plateActual_shared_collar_reverse
    (H : Submodule ℝ E) (Exp Log : E × E → E) (x y : E)
    (γ : ℝ → E) (S : Set E) (v w u : E)
    {ρ ρ₀ M C r : ℝ}
    (hA : (fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))).comp
      (fderiv ℝ (fun q : E => Log (x,q)) y) = ContinuousLinearMap.id ℝ E)
    (hB : (fderiv ℝ (fun q : E => Log (x,q)) y).comp
      (fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))) = ContinuousLinearMap.id ℝ E)
    (hend : γ 1 = y) (hγ : HasDerivAt γ w 1)
    (hLog : DifferentiableAt ℝ (fun q : E => Log (x,q)) y)
    (hscale : ∀ t ∈ Icc (0:ℝ) 1, γ t = Exp (x,t • v))
    (hS : ∀ t ∈ Icc (0:ℝ) 1, t • v ∈ S)
    (hinv : LeftInvOn (fun q : E => Log (x,q)) (fun q : E => Exp (x,q)) S)
    (hu : u = (-ρ⁻¹) • w) (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hInv : ‖fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))‖ ≤ M)
    (hM : 0 ≤ M) (hband : ‖Hᗮ.orthogonalProjection (Log (x,y))‖ ≤ C*r) :
    let A := Hᗮ.orthogonalProjection.comp (fderiv ℝ (fun q : E => Log (x,q)) y)
    let V := LinearMap.ker A.toLinearMap
    ‖u - (V.orthogonalProjection u : E)‖ ≤ M*C*r/ρ₀ := by
  dsimp only
  let DL := fderiv ℝ (fun q : E => Log (x,q)) y
  let DE := fderiv ℝ (fun q : E => Exp (x,q)) (Log (x,y))
  let T := plateActualDerivativeEquiv DL DE hA hB
  have hT := plateActualDerivativeEquiv_apply DL DE hA hB
  have hnormal : plateActualNormal H T = Hᗮ.orthogonalProjection.comp DL := by
    unfold plateActualNormal
    rw [hT.1]
  have hD : HasFDerivAt (fun q : E => Log (x,q)) T.toContinuousLinearMap (γ 1) := by
    rw [hend,hT.1]
    exact hLog.hasFDerivAt
  have hh : ‖T.symm.toContinuousLinearMap‖ ≤ M := by rw [hT.2]; exact hInv
  have hband' : ‖Hᗮ.orthogonalProjection ((fun q : E => Log (x,q)) (γ 1))‖ ≤ C*r := by
    rw [hend]
    exact hband
  have h := plateActualNormal_ray_bound H T (fun q : E => Exp (x,q))
    (fun q : E => Log (x,q)) γ S v w u hγ hD hscale hS hinv hu hρ₀ hρ hh hM hband'
  unfold plateActualTangent at h
  rw [hnormal] at h
  exact h


end
end Falconer
