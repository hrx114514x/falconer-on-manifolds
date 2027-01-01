import Falconer.FlowPathEquation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NormNum
open Set Filter
open scoped ContDiff Topology
namespace Falconer
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem smooth_collar_from_inverse (e : PartialHomeomorph X X) {z : X}
    (hz : z ∈ e.source) (L : X ≃L[ℝ] X) {O : Set X} (hO : IsOpen O) (hzO : z ∈ O)
    (hL : HasFDerivAt e (L : X →L[ℝ] X) z)
    (hG : ∀ x ∈ O, ContDiffAt ℝ ∞ e x) :
    ∃ B : Set X, IsOpen B ∧ z ∈ B ∧ B ⊆ e.source ∩ O ∧
      ∀ x ∈ e.target ∩ e.symm ⁻¹' B, ContDiffAt ℝ ∞ e.symm x := by
  have hG2 : ContDiffAt ℝ 2 e z := (hG z hzO).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨D, hDer, hD⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hG2
  have hDerEv : ∀ᶠ x in 𝓝 z, HasFDerivAt e (D x) x := by
    obtain ⟨U,hU,hUd⟩ := hDer
    exact Filter.mem_of_superset hU hUd
  have hzD : HasFDerivAt e (D z) z := hDerEv.self_of_nhds
  have hDz : D z = (L : X →L[ℝ] X) := (hzD.fderiv).symm.trans hL.fderiv
  have hu : IsUnit (D z) := hDz ▸ L.toUnit.isUnit
  have hevu : ∀ᶠ x in 𝓝 z, IsUnit (D x) :=
    hD.continuousAt (Units.isOpen.mem_nhds hu)
  have hevs : ∀ᶠ x in 𝓝 z, x ∈ e.source ∩ O :=
    (e.open_source.inter hO).mem_nhds ⟨hz,hzO⟩
  have hB : {x | (HasFDerivAt e (D x) x ∧ IsUnit (D x)) ∧ x ∈ e.source ∩ O} ∈ 𝓝 z :=
    (hDerEv.and hevu).and hevs
  obtain ⟨B, hsub, hBo, hzB⟩ := mem_nhds_iff.mp hB
  refine ⟨B,hBo,hzB,fun x hx ↦ (hsub hx).2,?_⟩
  intro x hx
  obtain ⟨⟨hdx, u, hu'⟩, hxs⟩ := hsub hx.2
  exact e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.ofUnit u) hx.1 (by change HasFDerivAt (↑e : X → X) (↑u : X →L[ℝ] X) (e.symm x); rwa [hu']) (hG _ hxs.2)

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem fixed_collar_slice
    (e : PartialHomeomorph (P × Y) (P × Y)) (F : P × Y → Y)
    (p₀ : P) (y₀ : Y) {B : Set (P × Y)} {O : Set Y}
    (hz : (p₀,y₀) ∈ B) (hB : IsOpen B) (hsub : B ⊆ e.source ∩ Prod.snd ⁻¹' O)
    (he : (↑e : P × Y → P × Y) = fun z => (z.1, F z))
    (hf₀ : F (p₀,y₀) = 0)
    (hsm : ∀ x ∈ e.target ∩ e.symm ⁻¹' B, ContDiffAt ℝ ∞ e.symm x) :
    ∃ A : Set P, ∃ U : Set Y, IsOpen A ∧ IsOpen U ∧ p₀ ∈ A ∧ y₀ ∈ U ∧ U ⊆ O ∧
      ∃ γ : P → Y, ContDiffOn ℝ ∞ γ A ∧ γ p₀ = y₀ ∧
        ∀ p ∈ A, γ p ∈ U ∧ F (p,γ p) = 0 ∧
          ∀ y ∈ U, F (p,y) = 0 → y = γ p := by
  obtain ⟨A₀,U,hA₀,hpa,hU,hyu,hprod⟩ := mem_nhds_prod_iff'.mp (hB.mem_nhds hz)
  let S := e.target ∩ e.symm ⁻¹' (A₀ ×ˢ U)
  let j : P → P × Y := fun p => (p,0)
  let A := A₀ ∩ j ⁻¹' S
  let γ : P → Y := fun p => (e.symm (j p)).2
  have hsrc := (hsub hz).1
  have he₀ : e (p₀,y₀) = j p₀ := by
    rw [he]; simp [hf₀,j]
  have ht₀ : j p₀ ∈ e.target := he₀ ▸ e.map_source hsrc
  have hi₀ : e.symm (j p₀) = (p₀,y₀) := he₀ ▸ e.left_inv hsrc
  refine ⟨A,U,hA₀.inter ((e.isOpen_inter_preimage_symm (hA₀.prod hU)).preimage
    (continuous_id.prodMk continuous_const)),hU,⟨hpa,ht₀,(show e.symm (j p₀) ∈ A₀ ×ˢ U from hi₀.symm ▸ ⟨hpa,hyu⟩)⟩,hyu,
    (fun y hy => (hsub (hprod (show (p₀,y) ∈ A₀ ×ˢ U from ⟨hpa,hy⟩))).2),γ,?_,congrArg Prod.snd hi₀,?_⟩
  · intro p hp
    exact ((hsm (j p) ⟨hp.2.1,hprod hp.2.2⟩).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).snd.contDiffWithinAt
  · intro p hp
    have hR := e.right_inv hp.2.1
    rw [he] at hR
    have hpar : (e.symm (j p)).1 = p := congrArg Prod.fst hR
    have hval : F (p,γ p) = 0 := by
      have hval' := congrArg Prod.snd hR
      change F (e.symm (j p)) = 0 at hval'
      have hpair : e.symm (j p) = (p, γ p) := Prod.ext hpar rfl
      rwa [hpair] at hval'
    refine ⟨hp.2.2.2,hval,fun y hy hzero => ?_⟩
    have hysrc := (hsub (hprod (show (p,y) ∈ A₀ ×ˢ U from ⟨hp.1,hy⟩))).1
    have hey : e (p,y) = j p := by rw [he]; simp [hzero,j]
    exact congrArg Prod.snd (hey ▸ (e.left_inv hysrc).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_smooth_flowPath_fixedPoint_on
    {N : C(FlowInterval,E) → C(FlowInterval,E)} (x₀ : E)
    {O : Set C(FlowInterval,E)} (hO : IsOpen O) (hy₀ : flowConstPath x₀ ∈ O)
    (hN : ContDiffOn ℝ ∞ N O) :
    ∃ A : Set (ℝ × E), ∃ U : Set C(FlowInterval,E),
      IsOpen A ∧ IsOpen U ∧ (0,x₀) ∈ A ∧ flowConstPath x₀ ∈ U ∧ U ⊆ O ∧
      ∃ γ : ℝ × E → C(FlowInterval,E),
        ContDiffOn ℝ ∞ γ A ∧ γ (0,x₀) = flowConstPath x₀ ∧
        ∀ p ∈ A, γ p ∈ U ∧ flowPathResidual N (p,γ p) = 0 ∧
          ∀ y ∈ U, flowPathResidual N (p,y) = 0 → y = γ p := by
  let P := ℝ × E
  let Y := C(FlowInterval,E)
  let p₀ : P := (0,x₀)
  let y₀ : Y := flowConstPath x₀
  let F := flowPathResidual N
  let G : P × Y → P × Y := fun z => (z.1,F z)
  have hF : ContDiffAt ℝ ∞ F (p₀,y₀) := contDiffAt_flowPathResidual
    ((hN _ hy₀).contDiffAt (hO.mem_nhds hy₀))
  have hD := (hF.differentiableAt (by simp)).hasFDerivAt
  have hL (u : Y) : fderiv ℝ F (p₀,y₀) (0,u) = (ContinuousLinearEquiv.refl ℝ Y) u := by
    have hinc : HasFDerivAt (fun v : Y ↦ (p₀,v)) (ContinuousLinearMap.inr ℝ P Y) y₀ := by
      simpa only [ContinuousLinearMap.inr] using
        (hasFDerivAt_const p₀ y₀).prodMk (hasFDerivAt_id y₀)
    have hD' := hD.comp y₀ hinc
    have he := congrArg (fun H : Y →L[ℝ] Y ↦ H u)
      (hD'.fderiv.symm.trans (hasFDerivAt_flowPathResidual_zero_scale N x₀ y₀).fderiv)
    exact he
  let T := (ContinuousLinearEquiv.refl ℝ P).skewProd (ContinuousLinearEquiv.refl ℝ Y)
    ((fderiv ℝ F (p₀,y₀)).comp (ContinuousLinearMap.inl ℝ P Y))
  have hT : (T : (P × Y) →L[ℝ] P × Y) =
      (ContinuousLinearMap.fst ℝ P Y).prod (fderiv ℝ F (p₀,y₀)) := by
    apply ContinuousLinearMap.ext
    intro z
    change T z = (z.1, fderiv ℝ F (p₀,y₀) z)
    rw [ContinuousLinearEquiv.skewProd_apply]
    change (z.1, (ContinuousLinearEquiv.refl ℝ Y) z.2 +
      fderiv ℝ F (p₀,y₀) (z.1,0)) = (z.1, fderiv ℝ F (p₀,y₀) z)
    rw [← hL, ← map_add]
    rcases z with ⟨p,y⟩
    simp; rfl
  have hDT : HasFDerivAt G (T : (P × Y) →L[ℝ] P × Y) (p₀,y₀) := by
    rw [hT]
    exact hasFDerivAt_fst.prodMk hD
  obtain ⟨e,hs,_,he,_,_⟩ := exists_joint_local_inverse_preserving_parameter G (p₀,y₀) T
    (by simp) (contDiffAt_fst.prodMk hF) hDT (fun _ => rfl)
  have heD : HasFDerivAt (↑e : P × Y → P × Y) (T : (P × Y) →L[ℝ] P × Y) (p₀,y₀) :=
    he.symm ▸ hDT
  have hGe (q : P × Y) (hq : q ∈ Prod.snd ⁻¹' O) : ContDiffAt ℝ ∞ e q := by
    rw [he]
    exact contDiffAt_fst.prodMk (contDiffAt_flowPathResidual ((hN _ hq).contDiffAt (hO.mem_nhds hq)))
  obtain ⟨B,hB,hz,hsub,hsm⟩ := smooth_collar_from_inverse e hs T
    (hO.preimage continuous_snd) hy₀ heD hGe
  exact fixed_collar_slice e F p₀ y₀ hz hB hsub he (by simp [F,p₀,y₀,flowPathResidual]) hsm
end Falconer
