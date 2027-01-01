import Falconer.ActualRetainedMixed
import Falconer.ActualMorseCoefficient
import Falconer.SignedGraphRejection
import Falconer.ActualRemoteJetBudget

/-! Center-to-box slope transfer on the actual paired phase. Taking the
spatial difference before the angular mean-value bound retains the
parent-cell scale. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {P X F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_spatial_difference_le {f : P × X → F} {U : Set (P × X)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {W : Set P} {S : Set X} (hW : IsCompact W) (hS : IsCompact S)
    (hcS : Convex ℝ S) (hdom : W ×ˢ S ⊆ U) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ W, ∀ x ∈ S, ∀ y ∈ S,
      ‖f (p,x)-f (p,y)‖ ≤ C*‖x-y‖ := by
  have hd : ContinuousOn (fun z => fderiv ℝ (fun x => f (z.1,x)) z.2) U :=
    (contDiffOn_actualMorse_fiberDeriv hU hf).continuousOn
  obtain ⟨C,hC⟩ := (hW.prod hS).exists_bound_of_continuousOn (hd.mono hdom)
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro p hp x hx y hy
  have hdiff : ∀ z ∈ S, DifferentiableAt ℝ (fun z => f (p,z)) z := by
    intro z hz
    exact (((hf.contDiffAt (hU.mem_nhds (hdom ⟨hp,hz⟩))).differentiableAt
        (by simp)).hasFDerivAt.comp z
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) p z)).differentiableAt
  have hbound : ∀ z ∈ S, ‖fderiv ℝ (fun z => f (p,z)) z‖ ≤ max 0 C := by
    intro z hz
    exact (hC (p,z) ⟨hp,hz⟩).trans (le_max_right _ _)
  exact hcS.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hy hx

variable {A E : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chart derivative of the physical phase, with the chart fixed
and the physical scale outside the derivative. -/
noncomputable def rejectedChartSlope (ψ : ℝ × (E × E) → ℝ)
    (g : A → E) (e : ℝ) (x : E) (a : A) : A →L[ℝ] ℝ :=
  e • fderiv ℝ (fun w => ψ (e,(g w,x))) a

theorem actualRejectedChartSlope_drift {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} {W : Set A} {S : Set E}
    (hI : IsCompact I) (hW : IsCompact W) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcW : Convex ℝ W) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ C ≥ (0 : ℝ), ∀ e ∈ I, ∀ a ∈ W, ∀ a₀ ∈ W,
      ∀ x ∈ S, ∀ y ∈ S, ∀ x₀ ∈ S, ∀ y₀ ∈ S,
      ‖(rejectedChartSlope ψ g e x a-rejectedChartSlope ψ g e y a) -
        (rejectedChartSlope ψ g e x₀ a₀-rejectedChartSlope ψ g e y₀ a₀)‖ ≤
        C*(‖e • x-e • x₀‖+‖e • y-e • y₀‖+
          ‖e • x₀-e • y₀‖*‖a-a₀‖) := by
  let M : (ℝ × E) × A → ℝ × (E × E) := fun p => (p.1.1,(g p.2,p.1.2))
  have hM : ContDiff ℝ ∞ M := (contDiff_fst.comp contDiff_fst).prodMk
    ((hg.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst))
  let T : (ℝ × A) × E → (ℝ × E) × A := fun p => ((p.1.1,p.2),p.1.2)
  have hT : ContDiff ℝ ∞ T := ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_fst)
  let G : (ℝ × A) × E → A →L[ℝ] ℝ := fun p =>
    fderiv ℝ (fun w => ψ (p.1.1,(g w,p.2))) p.1.2
  let O := T ⁻¹' (M ⁻¹' U)
  have hO : IsOpen O := (hU.preimage hM.continuous).preimage hT.continuous
  have hG : ContDiffOn ℝ ∞ G O :=
    (contDiffOn_actualMorse_fiberDeriv (hU.preimage hM.continuous)
      (hψ.comp hM.contDiffOn (fun _ h => h))).comp hT.contDiffOn (fun _ h => h)
  have hsub : (I ×ˢ W) ×ˢ S ⊆ O := fun p hp =>
    hdom p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2
  obtain ⟨C,hC,HC⟩ := compact_spatial_difference_le hO hG (hI.prod hW) hS hcS hsub
  obtain ⟨D,hD,HD⟩ := compact_mixed_difference_le hO hG (hI.prod hW) hS
    (hcI.prod hcW) hcS hsub
  let B := max C D
  have hB : 0 ≤ B := hC.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro e he a ha a₀ ha₀ x hx y hy x₀ hx₀ y₀ hy₀
  let L := fun p : E => G ((e,a),p)
  let L₀ := fun p : E => G ((e,a₀),p)
  have h1 := HC (e,a) ⟨he,ha⟩ x hx x₀ hx₀
  have h2 := HC (e,a) ⟨he,ha⟩ y hy y₀ hy₀
  have h3 := HD (e,a) ⟨he,ha⟩ (e,a₀) ⟨he,ha₀⟩ x₀ hx₀ y₀ hy₀
  change ‖(L x₀-L y₀)-(L₀ x₀-L₀ y₀)‖ ≤ _ at h3
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h3
  have heq : (L x-L y)-(L₀ x₀-L₀ y₀) =
      ((L x-L x₀)-(L y-L y₀))+((L x₀-L y₀)-(L₀ x₀-L₀ y₀)) := by abel
  have hdist : ‖(L x-L y)-(L₀ x₀-L₀ y₀)‖ ≤
      B*(‖x-x₀‖+‖y-y₀‖+‖x₀-y₀‖*‖a-a₀‖) := by
    rw [heq]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    exact (add_le_add (add_le_add h1 h2) h3).trans (by
      dsimp [B]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg (x-x₀)),
        mul_le_mul_of_nonneg_right (le_max_left C D) (norm_nonneg (y-y₀)),
        mul_le_mul_of_nonneg_right (le_max_right C D) (mul_nonneg (norm_nonneg (x₀-y₀)) (norm_nonneg (a-a₀)))])
  change ‖(e • L x-e • L y)-(e • L₀ x₀-e • L₀ y₀)‖ ≤ _
  simp only [← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans_eq (by ring)

/-- A center covector rejection selects one fixed signed unit basis axis;
the margin holds everywhere on the enlarged angular/spatial box. -/
theorem rejected_axis_uniform_floor {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ A) (L₀ : A →L[ℝ] ℝ) (τ : ℝ) (hτ : 0 < τ)
    (hfail : τ < ‖L₀‖) :
    ∃ i sign : _, (sign = (1:ℝ) ∨ sign = -1) ∧
      ∀ L : A →L[ℝ] ℝ, ‖L-L₀‖ ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
        τ/(2*((Fintype.card ι:ℝ)+1)) ≤ sign * L (b i) := by
  obtain ⟨i,sg,hsg,hc⟩ := exists_graph_signed_axis b L₀ hτ hfail
  refine ⟨i,sg,hsg,?_⟩
  intro L hL
  have hd := (L-L₀).le_opNorm (b i)
  rw [ContinuousLinearMap.sub_apply, b.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs] at hd
  have hh := hd.trans hL
  have hr : τ / ((Fintype.card ι:ℝ)+1) =
      2*(τ/(2*((Fintype.card ι:ℝ)+1))) := by
    field_simp [show (Fintype.card ι:ℝ)+1 ≠ 0 by positivity]
    <;> ring
  rw [hr] at hc
  rcases hsg with rfl | rfl <;> simp only [one_mul,neg_one_mul] at * <;>
    linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]


/-- Every scalar slice derivative of a paired phase retains one
spatial diameter, by applying spatial MVT to the joint scalar jet. -/
theorem compact_paired_scalar_jet_bound
    {f : (P × X) × ℝ → ℝ} {U : Set ((P × X) × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {K : Set (P × ℝ)} {S : Set X} (hK : IsCompact K) (hS : IsCompact S)
    (hcS : Convex ℝ S) (hdom : ∀ z ∈ K, ∀ x ∈ S, ((z.1,x),z.2) ∈ U) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
      ∀ j z, z ∈ K → ∀ x ∈ S, ∀ y ∈ S, ∀ s : ℝ,
      ‖iteratedDeriv j (fun t => s*(f ((z.1,x),t)-f ((z.1,y),t))) z.2‖ ≤
        B j*‖s • x-s • y‖ := by
  let M : (P × ℝ) × X → (P × X) × ℝ := fun q => ((q.1.1,q.2),q.1.2)
  have hM : ContDiff ℝ ∞ M := ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
    (contDiff_snd.comp contDiff_fst)
  let V := M ⁻¹' U
  have hV : IsOpen V := hU.preimage hM.continuous
  have hsub : K ×ˢ S ⊆ V := fun q hq => hdom q.1 hq.1 q.2 hq.2
  have hb : ∀ j : ℕ, ∃ B ≥ (0:ℝ), ∀ z ∈ K, ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedDeriv j (fun t => f ((z.1,x),t)) z.2 -
        iteratedDeriv j (fun t => f ((z.1,y),t)) z.2‖ ≤ B*‖x-y‖ := by
    intro j
    exact compact_spatial_difference_le hV
      ((contDiffOn_iteratedDeriv_fiber hU hf j).comp hM.contDiffOn (fun _ h => h))
      hK hS hcS hsub
  choose B hB HB using hb
  refine ⟨B,hB,?_⟩
  intro j z hz x hx y hy s
  have hfx : ContDiffAt ℝ ∞ (fun t => f ((z.1,x),t)) z.2 :=
    (hf.contDiffAt (hU.mem_nhds (hdom z hz x hx))).comp z.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hfy : ContDiffAt ℝ ∞ (fun t => f ((z.1,y),t)) z.2 :=
    (hf.contDiffAt (hU.mem_nhds (hdom z hz y hy))).comp z.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hfx' : ContDiffAt ℝ j (fun t => f ((z.1,x),t)) z.2 := hfx.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfy' : ContDiffAt ℝ j (fun t => f ((z.1,y),t)) z.2 := hfy.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_const_mul (hfx'.sub hfy') s]
  change ‖s * iteratedDeriv j ((fun t => f ((z.1,x),t)) - (fun t => f ((z.1,y),t))) z.2‖ ≤ _
  rw [iteratedDeriv_sub hfx' hfy',norm_mul,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left (HB j z hz x hx y hy) (norm_nonneg s)).trans_eq (by ring)

/-- Genuine scalar gnomonic slice of the phase with all spatial and
angular coordinates fixed except the slice variable, including zero
physical scale. The positive derivatives of the slope inherit the
same-parent gain. -/
theorem actualRejected_scalar_slope_jets {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {K : Set ((ℝ × A × A) × ℝ)} {S : Set E}
    (hK : IsCompact K) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ z ∈ K, ∀ x ∈ S, (z.1.1,(g (z.1.2.1+z.2 • z.1.2.2),x)) ∈ U) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
      ∀ j z, z ∈ K → ∀ x ∈ S, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ j (deriv (fun t =>
        z.1.1*(ψ (z.1.1,(g (z.1.2.1+t • z.1.2.2),x))-
          ψ (z.1.1,(g (z.1.2.1+t • z.1.2.2),y))))) z.2‖ ≤
        B (j+1)*‖z.1.1 • x-z.1.1 • y‖ := by
  let M : ((ℝ × A × A) × E) × ℝ → ℝ × (E × E) := fun p =>
    (p.1.1.1,(g (p.1.1.2.1+p.2 • p.1.1.2.2),p.1.2))
  have hM : ContDiff ℝ ∞ M := by unfold M; fun_prop
  obtain ⟨B,hB,HB⟩ := compact_paired_scalar_jet_bound (hU.preimage hM.continuous)
    (hψ.comp hM.contDiffOn (fun _ h => h)) hK hS hcS hdom
  refine ⟨B,hB,?_⟩
  intro j z hz x hx y hy
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,← iteratedDeriv_succ']
  exact HB (j+1) z hz x hx y hy z.1.1

/-- The scalar derivative of the actual paired phase along its fixed
slice axis is the physical difference covector evaluated on that axis. -/
theorem actualRejected_slice_hasDerivAt {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    (e : ℝ) (x y : E) (z v : A) (t : ℝ)
    (hx : (e,(g (z+t • v),x)) ∈ U) (hy : (e,(g (z+t • v),y)) ∈ U) :
    HasDerivAt (fun s => e*(ψ (e,(g (z+s • v),x))-ψ (e,(g (z+s • v),y))))
      ((rejectedChartSlope ψ g e x (z+t • v)-rejectedChartSlope ψ g e y (z+t • v)) v) t := by
  have hfun (u : E) : ContDiff ℝ ∞ (fun a => (e,(g a,u))) :=
    contDiff_const.prodMk (hg.prodMk contDiff_const)
  have hxD := ((hψ.contDiffAt (hU.mem_nhds hx)).comp
    (z+t • v) (hfun x).contDiffAt).differentiableAt (by simp)
  have hyD := ((hψ.contDiffAt (hU.mem_nhds hy)).comp
    (z+t • v) (hfun y).contDiffAt).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => z+s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add z)
  have hd := ((hxD.hasFDerivAt.comp_hasDerivAt t hline).sub
    (hyD.hasFDerivAt.comp_hasDerivAt t hline)).const_mul e
  convert hd using 1
  simp [rejectedChartSlope,ContinuousLinearMap.sub_apply,smul_eq_mul,mul_sub,Function.comp_def]

/-- Actual center failure yields a single signed slice axis across the
whole enlarged box under a combined center and cap perturbation budget. -/
theorem actualRejected_chart_axis_floor {ι : Type*} [Fintype ι]
    {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g) (b : OrthonormalBasis ι ℝ A)
    {I : Set ℝ} {W : Set A} {S : Set E}
    (hI : IsCompact I) (hW : IsCompact W) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcW : Convex ℝ W) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ C ≥ (0:ℝ), ∀ e ∈ I, ∀ a₀ ∈ W, ∀ x₀ ∈ S, ∀ y₀ ∈ S, ∀ τ > (0:ℝ),
      τ < ‖rejectedChartSlope ψ g e x₀ a₀-rejectedChartSlope ψ g e y₀ a₀‖ →
      ∀ s R δ : ℝ, 0 ≤ s → 0 ≤ R → 0 ≤ δ →
      ‖e • x₀-e • y₀‖ ≤ R → C*(2*s+R*δ) ≤ τ/(2*((Fintype.card ι:ℝ)+1)) →
      ∃ i sign : _, (sign = (1:ℝ) ∨ sign = -1) ∧
      ∀ a ∈ W, ‖a-a₀‖ ≤ δ → ∀ x ∈ S, ∀ y ∈ S,
        ‖e • x-e • x₀‖ ≤ s → ‖e • y-e • y₀‖ ≤ s →
        τ/(2*((Fintype.card ι:ℝ)+1)) ≤ sign*
          ((rejectedChartSlope ψ g e x a-rejectedChartSlope ψ g e y a) (b i)) := by
  obtain ⟨C,hC,H⟩ := actualRejectedChartSlope_drift hU hψ g hg hI hW hS hcI hcW hcS hdom
  refine ⟨C,hC,?_⟩
  intro e he a₀ ha₀ x₀ hx₀ y₀ hy₀ τ hτ hfail s R δ hs hR hδ hd hb
  obtain ⟨i,sg,hsg,hfloor⟩ := rejected_axis_uniform_floor b
    (rejectedChartSlope ψ g e x₀ a₀-rejectedChartSlope ψ g e y₀ a₀) τ hτ hfail
  refine ⟨i,sg,hsg,?_⟩
  intro a ha haδ x hx y hy hxs hys
  apply hfloor
  refine (H e he a ha a₀ ha₀ x hx y hy x₀ hx₀ y₀ hy₀).trans ?_
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_left _ hC
  have hh := mul_le_mul hd haδ (norm_nonneg _) hR
  linarith


/-- The positive slope jets of the actual one-coordinate rejection fit
the reciprocal IBP budget on a parent cell once its diameter divided
by the rejected threshold fits the chosen derivative scale. -/
theorem actualRejected_scalar_IBP_jet_budget {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {K : Set ((ℝ × A × A) × ℝ)} {S : Set E}
    (hK : IsCompact K) (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ z ∈ K, ∀ x ∈ S, (z.1.1,(g (z.1.2.1+z.2 • z.1.2.2),x)) ∈ U) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
      ∀ j > 0, ∀ z ∈ K, ∀ x ∈ S, ∀ y ∈ S,
        ∀ τ > (0:ℝ), ∀ W ≥ (1:ℝ), ‖z.1.1 • x-z.1.1 • y‖/τ ≤ W →
        ‖iteratedFDeriv ℝ j (deriv (fun t =>
          z.1.1*(ψ (z.1.1,(g (z.1.2.1+t • z.1.2.2),x))-
            ψ (z.1.1,(g (z.1.2.1+t • z.1.2.2),y))))) z.2‖ ≤ τ*(B j*W^j) := by
  obtain ⟨B,hB,HB⟩ := actualRejected_scalar_slope_jets hU hψ g hg hK hS hcS hdom
  refine ⟨fun j => B (j+1),fun j => hB _,?_⟩
  intro j hj z hz x hx y hy τ hτ W hW hd
  exact graph_positive_jet_budget (HB j z hz x hx y hy) (hB _) hτ hW hd hj

end Falconer
