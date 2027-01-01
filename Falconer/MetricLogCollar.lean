import Falconer.MetricLocalExp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! A joint coordinate logarithm for the actual smooth metric exponential.
This gives neither intrinsic minimality nor a global cut-locus result. -/
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace
namespace Falconer
set_option linter.unusedSectionVars false
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The two first jets determine the full derivative at the zero section. -/
theorem metricExp_zero_fderiv (Exp : E × E → E) (W : Set (E × E))
    (hW : IsOpen W) (hExp : ContDiffOn ℝ ∞ Exp W)
    (hjet : ∀ x : E, (x,0) ∈ W → Exp (x,0) = x ∧
      ∀ v : E, HasDerivAt (fun s : ℝ ↦ Exp (x,s • v)) v 0)
    (x : E) (hx : (x,0) ∈ W) :
    HasFDerivAt Exp (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) (x,0) := by
  let D := fderiv ℝ Exp (x,0)
  have hd := ((hExp (x,0) hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hD : HasFDerivAt Exp D (x,0) := hd.hasFDerivAt
  have hv (v : E) : D (0,v) = v := by
    have hc : HasDerivAt (fun t : ℝ => (x,t • v)) (0,v) 0 :=
      (hasDerivAt_const (0:ℝ) x).prodMk (by simpa using (hasDerivAt_id (0:ℝ)).smul_const v)
    have hhD : HasFDerivAt Exp D (x,(0:ℝ) • v) := by simpa using hD
    have hc' : HasDerivAt (fun t : ℝ => Exp (x,t • v)) (D (0,v)) 0 := by
      simpa [Function.comp_def] using hhD.comp_hasDerivAt 0 hc
    exact hc'.unique ((hjet x hx).2 v)
  have hh (v : E) : D (v,0) = v := by
    have hc : HasDerivAt (fun t : ℝ => (x+t • v,(0:E))) (v,0) 0 :=
      (by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x :
        HasDerivAt (fun t : ℝ => x+t • v) v 0).prodMk (hasDerivAt_const 0 (0:E))
    have hhD : HasFDerivAt Exp D (x+(0:ℝ) • v,0) := by simpa using hD
    have hc' : HasDerivAt (fun t : ℝ => Exp (x+t • v,0)) (D (v,0)) 0 := by
      simpa [Function.comp_def] using hhD.comp_hasDerivAt 0 hc
    have he : ∀ᶠ t : ℝ in 𝓝 0, Exp (x+t • v,0) = x+t • v := by
      have hcont : Continuous (fun t : ℝ => (x+t • v,(0:E))) := by fun_prop
      have hn : ∀ᶠ t : ℝ in 𝓝 0, (x+t • v,(0:E)) ∈ W :=
        hcont.continuousAt.eventually_mem (hW.mem_nhds (by simpa using hx))
      exact hn.mono fun t ht => (hjet _ ht).1
    exact hc'.unique (by simpa using ((((hasDerivAt_id (0:ℝ)).smul_const v).const_add x).congr_of_eventuallyEq he))
  have he : D = ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E := by
    apply ContinuousLinearMap.ext
    rintro ⟨v,w⟩
    rw [show (v,w) = (v,0)+(0,w) by simp, map_add, hh,hv]
    simp
  rwa [he] at hD

/-- Joint endpoint chart fixes the first coordinate. -/
def metricEndpointMap (Exp : E × E → E) (z : E × E) : E × E :=
  (z.1,Exp z)

def metricEndpointJet : (E × E) ≃L[ℝ] (E × E) :=
  (ContinuousLinearEquiv.refl ℝ E).skewProd (ContinuousLinearEquiv.refl ℝ E)
    (ContinuousLinearMap.id ℝ E)

theorem metricEndpointJet_apply (z : E × E) :
    metricEndpointJet z = (z.1,z.1+z.2) := by
  simp [metricEndpointJet, ContinuousLinearEquiv.skewProd_apply,add_comm]

theorem metricEndpoint_zero_fderiv (Exp : E × E → E) (W : Set (E × E))
    (hW : IsOpen W) (hExp : ContDiffOn ℝ ∞ Exp W)
    (hjet : ∀ x : E, (x,0) ∈ W → Exp (x,0) = x ∧
      ∀ v : E, HasDerivAt (fun s : ℝ ↦ Exp (x,s • v)) v 0)
    (x : E) (hx : (x,0) ∈ W) :
    HasFDerivAt (metricEndpointMap Exp) (metricEndpointJet (E := E) : (E × E) →L[ℝ] (E × E)) (x,0) := by
  have hf := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,0))).prodMk (metricExp_zero_fderiv Exp W hW hExp hjet x hx)
  have he : (metricEndpointJet (E := E) : (E × E) →L[ℝ] (E × E)) =
      (fst ℝ E E).prod (fst ℝ E E + snd ℝ E E) := by
    apply ContinuousLinearMap.ext
    intro z
    change metricEndpointJet z = (z.1,z.1+z.2)
    exact metricEndpointJet_apply z
  rw [he]
  exact hf

/-- Obtain open source and target with one joint inverse. Derivatives of
the actual endpoint chart are units throughout the shrunken source,
rather than being assumed to be so. -/
theorem metricEndpoint_inverse_collar
    (Exp : E × E → E) (W : Set (E × E))
    (hW : IsOpen W) (hExp : ContDiffOn ℝ ∞ Exp W)
    (hjet : ∀ x : E, (x,0) ∈ W → Exp (x,0) = x ∧
      ∀ v : E, HasDerivAt (fun s : ℝ ↦ Exp (x,s • v)) v 0)
    (x : E) (hx : (x,0) ∈ W) :
    ∃ S T : Set (E × E), IsOpen S ∧ IsOpen T ∧ (x,0) ∈ S ∧ (x,x) ∈ T ∧ S ⊆ W ∧
      ∃ Log : E × E → E,
        ContDiffOn ℝ ∞ Log T ∧
        (∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2) ∧
        (∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2) := by
  let F := metricEndpointMap Exp
  have hf : ContDiffOn ℝ ∞ F W := contDiff_fst.contDiffOn.prodMk hExp
  have hd := metricEndpoint_zero_fderiv Exp W hW hExp hjet x hx
  have hfc := (hf (x,0) hx).contDiffAt (hW.mem_nhds hx)
  let e := hfc.toPartialHomeomorph F hd (by simp)
  have hs : (x,0) ∈ e.source := hfc.mem_toPartialHomeomorph_source hd (by simp)
  have ht : (x,x) ∈ e.target := by
    have hh := e.map_source hs
    simpa [e,F,metricEndpointMap,(hjet x hx).1] using hh
  let S := e.source ∩ (W ∩ {z | IsUnit (fderiv ℝ F z)})
  have hS : IsOpen S := e.open_source.inter
    ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW Units.isOpen)
  have hS0 : (x,0) ∈ S := by
    refine ⟨hs,hx,?_⟩
    change IsUnit (fderiv ℝ F (x,0))
    rw [show fderiv ℝ F (x,0) = (metricEndpointJet (E := E) : (E × E) →L[ℝ] (E × E)) from hd.fderiv]
    exact (ContinuousLinearEquiv.unitsEquiv ℝ (E × E)).symm (metricEndpointJet (E := E)) |>.isUnit
  let T := e.target ∩ e.symm ⁻¹' S
  have hT : IsOpen T := e.symm.isOpen_inter_preimage hS
  have hT0 : (x,x) ∈ T := by
    refine ⟨ht,?_⟩
    have he : e (x,0) = (x,x) := by simp [e,F,metricEndpointMap,(hjet x hx).1]
    change e.symm (x,x) ∈ S
    rw [← he,e.left_inv hs]
    exact hS0
  have hparam (p : E × E) (hp : p ∈ T) : (e.symm p).1 = p.1 :=
    by
      have h := e.right_inv hp.1
      change F (e.symm p) = p at h
      change (F (e.symm p)).1 = p.1
      exact congrArg Prod.fst h
  refine ⟨S,T,hS,hT,hS0,hT0,fun _ h => h.2.1,fun p => (e.symm p).2,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,hu⟩ := hp.2.2.2
    let L := ContinuousLinearEquiv.ofUnit u
    have hL : HasFDerivAt (⇑e) (L : (E × E) →L[ℝ] (E × E)) (e.symm p) := by
      change HasFDerivAt F (↑u : (E × E) →L[ℝ] (E × E)) (e.symm p)
      rw [hu]
      exact (((hf _ hp.2.2.1).contDiffAt (hW.mem_nhds hp.2.2.1)).differentiableAt (by simp)).hasFDerivAt
    have hcd : ContDiffAt ℝ ∞ e.symm p :=
      e.contDiffAt_symm (f₀' := L) hp.1 hL ((hf _ hp.2.2.1).contDiffAt (hW.mem_nhds hp.2.2.1))
    exact hcd.snd.contDiffWithinAt
  · intro p hp
    have he : (p.1,(e.symm p).2) = e.symm p := by ext <;> simp [hparam p hp]
    rw [he]
    exact ⟨hp.2,congrArg Prod.snd (e.right_inv hp.1)⟩
  · intro z hz
    have he : e z = (z.1,Exp z) := rfl
    have hleft := e.left_inv hz.1
    rw [← he]
    refine ⟨⟨e.map_source hz.1,?_⟩,congrArg Prod.snd hleft⟩
    change e.symm (e z) ∈ S
    rwa [hleft]

/-- On the true joint inverse collar, the fiber derivatives are two-sided
inverses. No assertion of invertibility of the logarithm is assumed. -/
theorem metricLog_fiber_inverse
    (Exp Log : E × E → E) (S T : Set (E × E))
    (hS : IsOpen S) (hT : IsOpen T)
    (hE : ContDiffOn ℝ ∞ Exp S) (hL : ContDiffOn ℝ ∞ Log T)
    (hright : ∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2)
    (hleft : ∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2)
    (x y : E) (hy : (x,y) ∈ T) :
    let A := fderiv ℝ (fun v : E => Exp (x,v)) (Log (x,y))
    let B := fderiv ℝ (fun q : E => Log (x,q)) y
    A.comp B = ContinuousLinearMap.id ℝ E ∧ B.comp A = ContinuousLinearMap.id ℝ E := by
  let v := Log (x,y)
  let f : E → E := fun z => Exp (x,z)
  let g : E → E := fun z => Log (x,z)
  have hxy := hright (x,y) hy
  have hs : (x,v) ∈ S := hxy.1
  have hfv : f v = y := hxy.2
  have hgy : g y = v := rfl
  have hpin (z : E) : ContDiffAt ℝ ∞ (fun w : E => (x,w)) z :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hf : DifferentiableAt ℝ f v :=
    (((hE _ hs).contDiffAt (hS.mem_nhds hs)).comp v (hpin v)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g y :=
    (((hL _ hy).contDiffAt (hT.mem_nhds hy)).comp y (hpin y)).differentiableAt (by simp)
  have e1 : ∀ᶠ z in 𝓝 y, f (g z) = z := by
    have hcont : Continuous (fun z : E => (x,z)) := continuous_const.prodMk continuous_id
    exact (hcont.continuousAt.eventually_mem (hT.mem_nhds hy)).mono
      fun z hz => (hright (x,z) hz).2
  have e2 : ∀ᶠ z in 𝓝 v, g (f z) = z := by
    have hcont : Continuous (fun z : E => (x,z)) := continuous_const.prodMk continuous_id
    exact (hcont.continuousAt.eventually_mem (hS.mem_nhds hs)).mono
      fun z hz => (hleft (x,z) hz).2
  have hfg : HasFDerivAt (f ∘ g)
      ((fderiv ℝ f v).comp (fderiv ℝ g y)) y :=
    (show HasFDerivAt f (fderiv ℝ f v) (g y) from hgy ▸ hf.hasFDerivAt).comp y hg.hasFDerivAt
  have hgf : HasFDerivAt (g ∘ f)
      ((fderiv ℝ g y).comp (fderiv ℝ f v)) v :=
    (show HasFDerivAt g (fderiv ℝ g y) (f v) from hfv ▸ hg.hasFDerivAt).comp v hf.hasFDerivAt
  exact ⟨(hfg.congr_of_eventuallyEq (e1.mono fun _ h => h.symm)).unique (hasFDerivAt_id y),
    (hgf.congr_of_eventuallyEq (e2.mono fun _ h => h.symm)).unique (hasFDerivAt_id v)⟩

/-- The actual smooth metric exponential has a joint smooth coordinate
logarithm on a nonempty diagonal collar. Derivative inverses and the
signed spray are inherited from the one local metric flow. -/
theorem exists_metricLog_collar {G : E → E →L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x ∈ U, ∀ v ≠ 0, 0 < ⟪G x v,v⟫_ℝ) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ S T : Set (E × E), IsOpen S ∧ IsOpen T ∧ (x₀,0) ∈ S ∧ (x₀,x₀) ∈ T ∧
      ∃ Exp Log : E × E → E,
        ContDiffOn ℝ ∞ Exp S ∧ ContDiffOn ℝ ∞ Log T ∧
        (∀ p ∈ T, (p.1,Log p) ∈ S ∧ Exp (p.1,Log p) = p.2) ∧
        (∀ z ∈ S, (z.1,Exp z) ∈ T ∧ Log (z.1,Exp z) = z.2) ∧
        (∀ x y : E, (x,y) ∈ T →
          let A := fderiv ℝ (fun v : E => Exp (x,v)) (Log (x,y))
          let B := fderiv ℝ (fun q : E => Log (x,q)) y
          A.comp B = ContinuousLinearMap.id ℝ E ∧ B.comp A = ContinuousLinearMap.id ℝ E) ∧
        ∃ Ray : ℝ × (E × E) → E × E,
          ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S) ∧
          (∀ z ∈ S, Ray (0,z) = z ∧ (Ray (1,z)).1 = Exp z ∧
            ∀ t ∈ Ioo (-2:ℝ) 2, (Ray (t,z)).1 ∈ U ∧
              HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).1) (Ray (t,z)).2 t ∧
              HasDerivAt (fun s : ℝ ↦ (Ray (s,z)).2)
                (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) := by
  obtain ⟨W,hW,hW0,E₀,Ray,hE,hR,hjet,hgeo⟩ :=
    exists_smooth_metricLocalExp_signed hU hG hp hx
  obtain ⟨S,T,hS,hT,hS0,hT0,hSW,Log,hL,hr,hl⟩ :=
    metricEndpoint_inverse_collar E₀ W hW hE hjet x₀ hW0
  refine ⟨S,T,hS,hT,hS0,hT0,E₀,Log,hE.mono hSW,hL,hr,hl,
    fun x y hy => metricLog_fiber_inverse E₀ Log S T hS hT (hE.mono hSW) hL hr hl x y hy,
    Ray,hR.mono (fun z hz => ⟨hz.1,hSW hz.2⟩),?_⟩
  intro z hz
  obtain ⟨hzero,hscale,hflow⟩ := hgeo z (hSW hz)
  exact ⟨hzero,by simpa [scaleSprayVelocity] using (hscale 1 (by norm_num)).2,hflow⟩


end
end Falconer
