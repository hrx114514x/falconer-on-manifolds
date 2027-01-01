import Falconer.ActualProjectionSphereNormalize
import Falconer.ActualIntrinsicSphereShellA

open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual rescaled phase's physical covector represented as a
Euclidean vector, with no independent choice of its direction. -/
def actualScaledCovectorVector (Ψ : ℝ×(E×E)→ℝ) (p : ℝ×(E×E)) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z => Ψ (p.1,(p.2.1,z))) p.2.2)

theorem actualScaledCovectorVector_smooth
    (Ψ : ℝ×(E×E)→ℝ) (A : Set (ℝ×(E×E))) (hA : IsOpen A)
    (hΨ : ContDiffOn ℝ ∞ Ψ A) : ContDiffOn ℝ ∞ (actualScaledCovectorVector Ψ) A := by
  have hpartial : ContDiffOn ℝ ∞ (fun p : ℝ×(E×E) =>
      fderiv ℝ (fun z => Ψ (p.1,(p.2.1,z))) p.2.2) A := by
    intro p hp
    have hmap : ContDiffAt ℝ ∞ (fun a : (ℝ×(E×E))×E => (a.1.1,(a.1.2.1,a.2))) (p,p.2.2) :=
      (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)).contDiffAt
    have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun p : ℝ×(E×E) => fun z : E =>
        Ψ (p.1,(p.2.1,z)))) (p,p.2.2) :=
      (hΨ.contDiffAt (hA.mem_nhds hp)).comp (p,p.2.2) hmap
    exact (hc.fderiv contDiffAt_snd.snd (by simp)).contDiffWithinAt
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hpartial

theorem actualScaledCovectorVector_flat
    (Ψ : ℝ×(E×E)→ℝ) (O U : Set E) (hU : IsOpen U)
    (hunit : ∀ w:E, ‖w‖=1 → w∈O)
    (hflat : ∀ w∈O, ∀ z∈U, Ψ (0,(w,z))=⟪z,radialNormalize w⟫_ℝ)
    (w z : E) (hw : ‖w‖=1) (hz : z∈U) :
    actualScaledCovectorVector Ψ (0,(w,z))=w := by
  have he : (fun y:E => Ψ (0,(w,y))) =ᶠ[𝓝 z] (fun y:E => (innerSL ℝ w) y) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [hflat w (hunit w hw) y hy]
    simp [radialNormalize,hw,real_inner_comm]
  unfold actualScaledCovectorVector
  rw [he.fderiv_eq,(innerSL ℝ w).hasFDerivAt.fderiv]
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
  ext y
  simp [InnerProductSpace.toDual_apply]

/-- The actual common normalized intrinsic phase itself supplies
uniform length and inverse-Lipschitz direction of its covector. -/
theorem actualScaledCovectorVector_uniform_direction
    (Ψ : ℝ×(E×E)→ℝ) (O U Z : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hZ : IsCompact Z) (hZU : Z⊆U)
    (hunit : ∀ w:E, ‖w‖=1 → w∈O)
    (ε : ℝ) (hε : 0<ε)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢU)))
    (hflat : ∀ w∈O, ∀ z∈U, Ψ (0,(w,z))=⟪z,radialNormalize w⟫_ℝ) :
    ∃ δ>0, δ≤ε ∧ ∀ a∈Icc (-(δ/2)) (δ/2), ∀ z∈Z,
      (∀ w:E, ‖w‖=1 → 1/2≤‖actualScaledCovectorVector Ψ (a,(w,z))‖ ∧
        ‖actualScaledCovectorVector Ψ (a,(w,z))‖≤3/2) ∧
      (∀ w v:E, ‖w‖=1 → ‖v‖=1 →
        dist w v≤2*dist (radialNormalize (actualScaledCovectorVector Ψ (a,(w,z))))
          (radialNormalize (actualScaledCovectorVector Ψ (a,(v,z))))) := by
  have hA : IsOpen (Ioo (-ε) ε×ˢ(O×ˢU)) := isOpen_Ioo.prod (hO.prod hU)
  have hKA : Icc (-(ε/2)) (ε/2)×ˢ(sphere (0:E) 1×ˢZ)⊆Ioo (-ε) ε×ˢ(O×ˢU) :=
    Set.prod_mono (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      (Set.prod_mono (fun w hw => hunit w (mem_sphere_zero_iff_norm.mp hw)) hZU)
  exact actual_covector_sphere_normalize (actualScaledCovectorVector Ψ) _ hA Z hZ ε hε hKA
    (actualScaledCovectorVector_smooth Ψ _ hA hΨ)
    (fun w hw z hz => actualScaledCovectorVector_flat Ψ O U hU hunit hflat w z hw (hZU hz))

/-- The spatial derivative of the original physical phase agrees
exactly with the rescaled phase covector, since the scale prefactor
and inverse coordinate scale cancel. -/
theorem actualScaledCovectorVector_physical
    (Ψ : ℝ×(E×E)→ℝ) (Φ : E×E→ℝ) (O U V : Set E)
    (hO : IsOpen O) (hU : IsOpen U) (hV : IsOpen V)
    (a : ℝ) (ha : 0<a) (ε : ℝ) (haε : a<ε)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-ε) ε×ˢ(O×ˢU)))
    (hΦ : ∀ w∈O, ∀ x∈V, Φ (w,x)=a*Ψ (a,(w,a⁻¹ • x)))
    (w x : E) (hw : w∈O) (hx : x∈V) (hz : a⁻¹ • x∈U) :
    fderiv ℝ (fun y => Φ (w,y)) x =
      innerSL ℝ (actualScaledCovectorVector Ψ (a,(w,a⁻¹ • x))) := by
  let z := a⁻¹ • x
  let ψ := fun z:E => Ψ (a,(w,z))
  have hp : (a,(w,z))∈Ioo (-ε) ε×ˢ(O×ˢU) := ⟨⟨by linarith,haε⟩,hw,hz⟩
  have hψ : ContDiffAt ℝ ∞ ψ z :=
    (hΨ.contDiffAt ((isOpen_Ioo.prod (hO.prod hU)).mem_nhds hp)).comp z
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt
  let B := fderiv ℝ ψ z
  have hlin := (hasFDerivAt_id (𝕜:=ℝ) x).const_smul a⁻¹
  have hder := ((hψ.differentiableAt (by simp)).hasFDerivAt.comp x hlin).const_smul a
  have he : (fun y:E => Φ (w,y)) =ᶠ[𝓝 x] (fun y => a • ψ (a⁻¹ • y)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hΦ w hw y hy
  have hd' : HasFDerivAt (fun y:E => a • ψ (a⁻¹ • y))
      (a • B.comp (a⁻¹ • ContinuousLinearMap.id ℝ E)) x := hder
  rw [he.fderiv_eq,hd'.fderiv]
  have HR : innerSL ℝ (actualScaledCovectorVector Ψ (a,(w,z)))=B := by
    unfold actualScaledCovectorVector
    exact (InnerProductSpace.toDual ℝ E).apply_symm_apply B
  rw [HR]
  ext v
  change a * B (a⁻¹ • v)=B v
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

end
end Falconer
