import Falconer.StationaryBranch
import Falconer.FlowJointEquation
import Falconer.CommonPhase
import Falconer.ZoomGnomonicHessian

open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace Falconer

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

/-- A genuinely smooth critical branch on a common OPEN parameter collar,
not just pointwise smoothness at the base. The specified open convex cap can
be larger than the inverse neighborhood: on it the gradient is injective. -/
theorem exists_smooth_stationary_branch_on_convex_cap
    {F : P × V → ℝ} {A : Set P} {U : Set V} {p : P} {u : V}
    (hA : IsOpen A) (hU : IsOpen U) (hUc : Convex ℝ U) (hp : p ∈ A) (hu : u ∈ U)
    (hF : ContDiffOn ℝ ∞ F (A ×ˢ U))
    (hz : fderiv ℝ (fun v => F (p,v)) u = 0)
    {ε : ℝ} (hε : ε < 1)
    (hclose : ∀ q ∈ A, ∀ v ∈ U,
      ‖fderiv ℝ (fun w => stationaryFiberGradient F (q,w)) v +
        ContinuousLinearMap.id ℝ V‖ ≤ ε) :
    ∃ B ⊆ A, IsOpen B ∧ p ∈ B ∧ ∃ b : P → V,
      b p = u ∧ ContDiffOn ℝ ∞ b B ∧
      ContDiffOn ℝ ∞ (fun q => F (q,b q)) B ∧
      ∀ q ∈ B, b q ∈ U ∧ ∀ v ∈ U,
        fderiv ℝ (fun w => F (q,w)) v = 0 ↔ v = b q := by
  let f := stationaryFiberGradient F
  let O := A ×ˢ U
  have hO : IsOpen O := hA.prod hU
  have hbase : (p,u) ∈ O := ⟨hp,hu⟩
  have hG (z : P × V) (hz : z ∈ O) : ContDiffAt ℝ ∞ f z :=
    contDiffAt_stationaryFiberGradient (hF.contDiffAt (hO.mem_nhds hz)) (by simp)
  have hd := ((hG _ hbase).differentiableAt (by simp)).hasFDerivAt
  let D := fderiv ℝ f (p,u)
  let D' := D.comp (ContinuousLinearMap.inr ℝ P V)
  have hpartial : fderiv ℝ (fun w => f (p,w)) u = D' :=
    (hd.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) p u)).fderiv
  have hinj : Function.Injective D'.toLinearMap :=
    stationaryDerivative_injective_of_near_neg_id _ (by
      rw [← hpartial]
      exact (hclose p hp u hu).trans_lt hε)
  let L := (LinearMap.linearEquivOfInjective D'.toLinearMap hinj
    (rfl : Module.finrank ℝ V = Module.finrank ℝ V)).toContinuousLinearEquiv
  let T := (ContinuousLinearEquiv.refl ℝ P).skewProd L
    (D.comp (ContinuousLinearMap.inl ℝ P V))
  have hT : (T : (P × V) →L[ℝ] P × V) =
      (ContinuousLinearMap.fst ℝ P V).prod D := by
    apply ContinuousLinearMap.ext
    intro z
    change T z = (z.1, D z)
    rw [ContinuousLinearEquiv.skewProd_apply]
    change (z.1, D (0,z.2) + D (z.1,0)) = (z.1,D z)
    rw [← map_add]
    rcases z with ⟨a,v⟩
    simp
  have hDT : HasFDerivAt (fun z => (z.1,f z)) (T : (P × V) →L[ℝ] P × V) (p,u) := by
    rw [hT]
    exact hasFDerivAt_fst.prodMk hd
  obtain ⟨e,hs,_,he,_,_⟩ := exists_joint_local_inverse_preserving_parameter
    (fun z => (z.1,f z)) (p,u) T (by simp) (contDiffAt_fst.prodMk (hG _ hbase))
      hDT (fun _ => rfl)
  obtain ⟨W,hW,hw,hsub,hsm⟩ := smooth_collar_from_inverse e hs T hO hbase
    (he.symm ▸ hDT) (fun z hz => by rw [he]; exact contDiffAt_fst.prodMk (hG _ hz))
  obtain ⟨B,Z,hB,hZ,hpB,huZ,hZU,b,hb,hbu,hcrit⟩ :=
    fixed_collar_slice e f p u hw hW (fun z hz => ⟨(hsub hz).1,(hsub hz).2.2⟩)
      he (by simp [f,stationaryFiberGradient,hz]) hsm
  refine ⟨B ∩ A,inter_subset_right,hB.inter hA,⟨hpB,hp⟩,b,hbu,hb.mono inter_subset_left,?_,?_⟩
  · exact hF.comp ((contDiffOn_id.prodMk (hb.mono inter_subset_left)))
      (fun q hq => ⟨hq.2,hZU (hcrit q hq.1).1⟩)
  · intro q hq
    have hbU := hZU (hcrit q hq.1).1
    have hi : InjOn (fun w => f (q,w)) U := by
      apply injOn_of_derivative_perturbation hUc (-ContinuousLinearMap.id ℝ V) hε
        (DF := fun v => fderiv ℝ (fun w => f (q,w)) v)
      · intro w hw
        exact (((hG (q,w) ⟨hq.2,hw⟩).differentiableAt (by simp)).hasFDerivAt.comp w
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) q w)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
      · intro w hw
        simpa only [sub_neg_eq_add] using hclose q hq.2 w hw
      · intro w
        simp only [one_mul, ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply, norm_neg, le_rfl]
    refine ⟨hbU,fun v hv => ⟨fun hzv => hi hv hbU ?_,fun heq => ?_⟩⟩
    · change f (q,v) = f (q,b q)
      rw [(hcrit q hq.1).2.1]
      simp [f,stationaryFiberGradient,hzv]
    · subst v
      apply (InnerProductSpace.toDual ℝ V).symm.injective
      exact (hcrit q hq.1).2.1.trans (map_zero _).symm


/-- Apply the common branch construction directly to the normalized zoom
phase in gnomonic coordinates. The convex cap Hessian budget is the one
supplied by `exists_zoomGnomonic_hessian_cap_of_tolerance`. -/
theorem exists_zoomGnomonic_stationary_branch_on
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    {A : Set (ℝ × GnomonicZoomParams E V)} {U : Set V}
    {p : ℝ × GnomonicZoomParams E V} {u : V}
    (hA : IsOpen A) (hU : IsOpen U) (hcU : Convex ℝ U) (hp : p ∈ A) (hu : u ∈ U)
    (hdom : MapsTo (fun z : (ℝ × GnomonicZoomParams E V) × V => zoomGnomonicInput (z.1.1,z.1.2,z.2))
      (A ×ˢ U) (Ioo (-δ) δ ×ˢ angularSegmentDomain O R))
    (hz : fderiv ℝ (fun v => zoomSegmentPhase Ψ (zoomGnomonicInput (p.1,p.2,v))) u = 0)
    {ε : ℝ} (hε : ε < 1)
    (hh : ∀ q ∈ A, ∀ v ∈ U,
      ‖fderiv ℝ (zoomGnomonicGradient Ψ q.1 q.2) v + ContinuousLinearMap.id ℝ V‖ ≤ ε) :
    ∃ B ⊆ A, IsOpen B ∧ p ∈ B ∧ ∃ b : (ℝ × GnomonicZoomParams E V) → V,
      b p = u ∧ ContDiffOn ℝ ∞ b B ∧
      ContDiffOn ℝ ∞ (fun q => zoomSegmentPhase Ψ (zoomGnomonicInput (q.1,q.2,b q))) B ∧
      ∀ q ∈ B, b q ∈ U ∧ ∀ v ∈ U,
        fderiv ℝ (fun w => zoomSegmentPhase Ψ (zoomGnomonicInput (q.1,q.2,w))) v = 0 ↔
          v = b q := by
  let F : (ℝ × GnomonicZoomParams E V) × V → ℝ :=
    fun z => zoomSegmentPhase Ψ (zoomGnomonicInput (z.1.1,z.1.2,z.2))
  have hinput : ContDiff ℝ ∞ (fun z : (ℝ × GnomonicZoomParams E V) × V =>
      zoomGnomonicInput (z.1.1,z.1.2,z.2)) :=
    contDiff_zoomGnomonicInput.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  obtain ⟨_,hs,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  exact exists_smooth_stationary_branch_on_convex_cap hA hU hcU hp hu
    (F := F) (hs.comp hinput.contDiffOn hdom) hz hε hh

end Falconer
