import Falconer.ActualRetainedSphereMask
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
noncomputable def rejectedNormedChartSlope (ψ : ℝ × (E × E) → ℝ)
    (g : A → E) (e : ℝ) (x : E) (a : A) : A →L[ℝ] ℝ :=
  e • fderiv ℝ (fun w => ψ (e,(g w,x))) a

theorem actualRejectedNormedChartSlope_drift_nonconvex {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} {W : Set A} {S : Set E}
    (hI : IsCompact I) (hW : IsCompact W) (hS : IsCompact S)
    (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ C ≥ (0 : ℝ), ∀ e ∈ I, ∀ a ∈ W, ∀ a₀ ∈ W,
      ∀ x ∈ S, ∀ y ∈ S, ∀ x₀ ∈ S, ∀ y₀ ∈ S,
      ‖(rejectedNormedChartSlope ψ g e x a-rejectedNormedChartSlope ψ g e y a) -
        (rejectedNormedChartSlope ψ g e x₀ a₀-rejectedNormedChartSlope ψ g e y₀ a₀)‖ ≤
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
  obtain ⟨D,hD,HD⟩ := compact_mixed_difference_nonconvex hO hG (hI.prod hW) hS hcS hsub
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


theorem actualRejectedNormed_scalar_slope_jets {ψ : ℝ × (E × E) → ℝ}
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
theorem actualRejectedNormed_slice_hasDerivAt {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    (e : ℝ) (x y : E) (z v : A) (t : ℝ)
    (hx : (e,(g (z+t • v),x)) ∈ U) (hy : (e,(g (z+t • v),y)) ∈ U) :
    HasDerivAt (fun s => e*(ψ (e,(g (z+s • v),x))-ψ (e,(g (z+s • v),y))))
      ((rejectedNormedChartSlope ψ g e x (z+t • v)-rejectedNormedChartSlope ψ g e y (z+t • v)) v) t := by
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
  simp [rejectedNormedChartSlope,ContinuousLinearMap.sub_apply,smul_eq_mul,mul_sub,Function.comp_def]

theorem actualRejectedNormed_scalar_IBP_jet_budget {ψ : ℝ × (E × E) → ℝ}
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
  obtain ⟨B,hB,HB⟩ := actualRejectedNormed_scalar_slope_jets hU hψ g hg hK hS hcS hdom
  refine ⟨fun j => B (j+1),fun j => hB _,?_⟩
  intro j hj z hz x hx y hy τ hτ W hW hd
  exact graph_positive_jet_budget (HB j z hz x hx y hy) (hB _) hτ hW hd hj


end Falconer
