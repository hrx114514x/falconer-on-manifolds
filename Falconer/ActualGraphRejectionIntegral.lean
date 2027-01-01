import Falconer.RejectedRadial
import Falconer.SignedGraphRejection
import Falconer.ActualRemoteAxisProduct

/-! Rejection of an entire graph label before any integration by parts.
All held variables remain in their original finite product measures.
In the angular branch the radial frequency may vary over the shell,
but the selected signed angular direction and branch are fixed. -/
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
namespace Falconer
noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The actual radial cutoff is the only differentiated factor. The
four spatial points and two angles remain in the transverse measure,
with bounded measurable complex amplitudes independent of radial t. -/
theorem rejectedGraph_radial_integral
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {a b R τ S₀ C B : ℝ} (hab : a ≤ b) (hR : 0 < R) (hτ : 0 < τ)
    (hfail : τ < |S₀|) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (S : X → ℝ) (A : X → ℂ)
    (g : ℕ → ℝ → ℂ) (hc : ∀ n, ContinuousOn (g n) [[a,b]])
    (hd : ∀ n, ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (g n) (g (n+1) x) x)
    (hz : ∀ n, g n a = 0 ∧ g n b = 0) (J : ℕ)
    (hjet : (∫ x in a..b, ‖g J x‖) ≤ C)
    (hP : ∀ᵐ z ∂μ.restrict s, |S z-S₀| ≤ τ/2 ∧ ‖A z‖ ≤ B)
    (hI : IntegrableOn (fun p : X × ℝ =>
      Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))*g 0 p.2*A p.1)
      (s ×ˢ Ioc a b) (μ.prod volume)) :
    ‖∫ p in s ×ˢ Ioc a b, Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))*
      g 0 p.2*A p.1 ∂(μ.prod volume)‖ ≤
      μ.real s * (B*C/(R*(τ/2))^J) := by
  apply norm_setIntegral_prod_le_of_uniform_section_bound hs hI
  filter_upwards [hP] with z h
  rw [← intervalIntegral.integral_of_le hab,intervalIntegral.integral_mul_const,norm_mul]
  have he := rejected_radial_slice_decay hab hR hτ hfail h.1 g hc hd hz J
  calc
    _ ≤ ((∫ x in a..b, ‖g J x‖)/(R*(τ/2))^J)*B := by
      exact mul_le_mul he h.2 (norm_nonneg _) (div_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)) (by positivity))
    _ ≤ (C/(R*(τ/2))^J)*B :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hjet (by positivity)) hB
    _ = _ := by ring

/-- For angular rejection the radial frequency is still a held
variable. Absorb its bounded shell ratio into the signed phase
and the derivative budget, rather than differentiating frequency
or choosing a new axis at each point. -/
theorem rejectedGraph_angular_variable_frequency
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    {c : ℝ} (hc : 0 < c) (A Q : ℕ → ℝ)
    (hA : ∀ i, 0 ≤ A i) (hQ : ∀ i, 0 ≤ Q i) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {a b V τ W sign : ℝ}, a ≤ b → 0 < V → 0 < τ → 0 ≤ W →
      (sign = 1 ∨ sign = -1) →
      ∀ (r : X → ℝ) (P g : X → ℝ → ℝ) (f : X → ℝ → ℂ),
      IntegrableOn (fun p : X × ℝ => Complex.exp (((r p.1:ℂ)*Complex.I)*(P p.1 p.2:ℂ))*f p.1 p.2)
        (s ×ˢ Ioc a b) (μ.prod volume) →
      (∀ᵐ z ∂μ.restrict s,
        V/2 ≤ r z ∧ r z ≤ 2*V ∧
        ContinuousOn (P z) [[a,b]] ∧ ContDiff ℝ ∞ (g z) ∧ ContDiff ℝ ∞ (f z) ∧
        (∀ x ∈ Ioo (min a b) (max a b), HasDerivAt (P z) (sign*g z x) x) ∧
        (∀ x ∈ [[a,b]], c*τ ≤ g z x) ∧ f z =ᶠ[𝓝 a] (0:ℝ→ℂ) ∧
        f z =ᶠ[𝓝 b] (0:ℝ→ℂ) ∧
        (∀ x ∈ [[a,b]], ∀ i ≤ J, ‖iteratedDeriv i (f z) x‖ ≤ A i*W^i) ∧
        (∀ x ∈ [[a,b]], ∀ i, 0 < i → i ≤ J → ‖iteratedFDeriv ℝ i (g z) x‖ ≤ τ*(Q i*W^i))) →
      ‖∫ p in s ×ˢ Ioc a b, Complex.exp (((r p.1:ℂ)*Complex.I)*(P p.1 p.2:ℂ))*f p.1 p.2
        ∂(μ.prod volume)‖ ≤ μ.real s*(|b-a| * C*(W/(V*τ))^J) := by
  obtain ⟨C,hC,HC⟩ := signedGraphBox_decay μ hs (show 0 < c/2 by positivity) A
    (fun i => 2*Q i) hA (fun i => mul_nonneg (by norm_num) (hQ i)) J
  refine ⟨C,hC,?_⟩
  intro a b V τ W sign hab hV hτ hW hsign r P g f hI hAll
  let P' : X → ℝ → ℝ := fun z t => (r z/V)*P z t
  let g' : X → ℝ → ℝ := fun z t => (r z/V)*g z t
  have heq : (fun p : X × ℝ => Complex.exp (((V:ℂ)*Complex.I)*(P' p.1 p.2:ℂ))*f p.1 p.2) =
      (fun p : X × ℝ => Complex.exp (((r p.1:ℂ)*Complex.I)*(P p.1 p.2:ℂ))*f p.1 p.2) := by
    funext p
    congr 1
    congr 1
    dsimp [P']
    push_cast
    field_simp [show (V:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hV.ne']
    <;> ring
  have H := HC hab hV.ne' hτ hW hsign P' g' f (heq.symm ▸ hI) ?_
  · simpa [heq,abs_of_pos hV] using H
  · filter_upwards [hAll] with z hz
    rcases hz with ⟨hr₁,hr₂,hP,hg,hf,hd,hgpos,ha,hb,hAj,hQj⟩
    have hlo : 1/2 ≤ r z/V := (le_div_iff₀ hV).mpr (by linarith)
    have hhi : r z/V ≤ 2 := (div_le_iff₀ hV).mpr hr₂
    have h0 : 0 ≤ r z/V := le_trans (by norm_num) hlo
    refine ⟨continuousOn_const.mul hP,contDiff_const.mul hg,hf,?_,?_,ha,hb,hAj,?_⟩
    · intro t ht
      convert (hd t ht).const_mul (r z/V) using 1 <;> dsimp [P',g'] <;> ring
    · intro t ht
      change c/2*τ ≤ (r z/V)*g z t
      have hp := hgpos t ht
      calc
        _ = (1/2:ℝ)*(c*τ) := by ring
        _ ≤ (r z/V)*g z t := mul_le_mul hlo hp (by positivity) h0
    · intro t ht i hi hiJ
      change ‖iteratedFDeriv ℝ i (fun x => (r z/V)*g z x) t‖ ≤ _
      change ‖iteratedFDeriv ℝ i ((r z/V) • g z) t‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      calc
        _ ≤ ‖r z/V‖*‖iteratedFDeriv ℝ i (g z) t‖ := norm_smul_le _ _
        _ ≤ 2*(τ*(Q i*W^i)) := by
          rw [Real.norm_eq_abs,abs_of_nonneg h0]
          exact mul_le_mul hhi (hQj t ht i hi hiJ) (norm_nonneg _) (by norm_num)
        _ = _ := by ring

/-- A fixed, genuine smooth radial shell cutoff. It is one on the
target shell and vanishes on neighborhoods of both integration ends,
so all of its radial derivatives vanish there. -/
def graphShellBump : ContDiffBump (5/4:ℝ) := ⟨3/4,7/8,by norm_num,by norm_num⟩

theorem graphShellBump_properties :
    ContDiff ℝ ∞ (graphShellBump : ℝ → ℝ) ∧
    (∀ t, 0 ≤ graphShellBump t ∧ graphShellBump t ≤ 1) ∧
    (∀ t ∈ Icc (1/2:ℝ) 2, graphShellBump t = 1) ∧
    tsupport (graphShellBump : ℝ → ℝ) ⊆ Ioo (1/4:ℝ) 4 := by
  refine ⟨graphShellBump.contDiff,fun t => ⟨graphShellBump.nonneg,graphShellBump.le_one⟩,?_,?_⟩
  · intro t ht
    apply graphShellBump.one_of_mem_closedBall
    change dist t (5/4:ℝ) ≤ 3/4
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  · rw [graphShellBump.tsupport_eq]
    intro t ht
    change dist t (5/4:ℝ) ≤ 7/8 at ht
    rw [Real.dist_eq,abs_le] at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem graphShellBump_deriv_zero (t : ℝ) (ht : t = 1/4 ∨ t = 4) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ => (graphShellBump t:ℂ)) t = 0 := by
  have htn : t ∉ tsupport (graphShellBump : ℝ → ℝ) := by
    intro hs
    have hh := graphShellBump_properties.2.2.2 hs
    rcases ht with rfl | rfl
    · exact (lt_irrefl _ hh.1)
    · exact (lt_irrefl _ hh.2)
  have he : (fun x : ℝ => (graphShellBump x:ℂ)) =ᶠ[𝓝 t] (0 : ℝ → ℂ) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds htn] with x hx
    have hz : graphShellBump x = 0 := by
      by_contra hn
      exact hx (subset_closure hn)
    simp [hz]
  rw [he.iteratedDeriv_eq]
  have H (n : ℕ) : iteratedDeriv n (0:ℝ→ℂ) = 0 := by
    induction n with
    | zero => rw [iteratedDeriv_zero]
    | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext (fun x => deriv_const x 0)
  rw [H]
  rfl

/-- Radial rejection for the fixed shell cutoff, without assuming a
derivative sequence, a remainder bound, or joint integrability.
Only measurable bounded endpoint factors and the failed center-sum
margin are needed. -/
theorem rejectedGraph_actual_radial_cutoff
    (μ : Measure X) [SFinite μ] {s : Set X} (hs : μ s < ⊤)
    (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {R τ S₀ B : ℝ}, 0 < R → 0 < τ → 0 ≤ B → τ < |S₀| →
      ∀ (S : X → ℝ) (A : X → ℂ), Measurable S → Measurable A →
      (∀ z, ‖A z‖ ≤ B) → (∀ᵐ z ∂μ.restrict s, |S z-S₀| ≤ τ/2) →
      ‖∫ p in s ×ˢ Ioc (1/4:ℝ) 4,
        Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ)) *
          (graphShellBump p.2:ℂ)*A p.1 ∂(μ.prod volume)‖ ≤
        μ.real s * (B*C/(R*(τ/2))^J) := by
  let f : ℝ → ℂ := fun t => (graphShellBump t:ℂ)
  let g := fun j => iteratedDeriv j f
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp graphShellBump.contDiff
  let C := ∫ t in (1/4:ℝ)..4, ‖g J t‖
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  refine ⟨C,hC,?_⟩
  intro R τ S₀ B hR hτ hB hfail S A hS hA hAb hP
  have hc (n : ℕ) : ContinuousOn (g n) [[(1/4:ℝ),4]] :=
    (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).continuousOn
  have hd (n : ℕ) (x : ℝ) (_ : x ∈ Ioo (min (1/4:ℝ) 4) (max (1/4:ℝ) 4)) :
      HasDerivAt (g n) (g (n+1) x) x := by
    dsimp [g]
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv n (by exact_mod_cast (show (n:ℕ∞) < ⊤ from ENat.coe_lt_top n))) x).hasDerivAt
  have hz (n : ℕ) : g n (1/4) = 0 ∧ g n 4 = 0 :=
    ⟨graphShellBump_deriv_zero _ (Or.inl rfl) n,graphShellBump_deriv_zero _ (Or.inr rfl) n⟩
  have hI : IntegrableOn (fun p : X × ℝ =>
      Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))*g 0 p.2*A p.1)
      (s ×ˢ Ioc (1/4:ℝ) 4) (μ.prod volume) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
    letI : IsFiniteMeasure (volume.restrict (Ioc (1/4:ℝ) 4)) :=
      ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
    have hmeas : Measurable (fun p : X × ℝ =>
      Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))*g 0 p.2*A p.1) := by
      have hm : Measurable (fun p : X × ℝ => (((R*S p.1:ℝ):ℂ)*Complex.I)) :=
        (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hS.comp measurable_fst))).mul measurable_const
      exact ((Complex.continuous_exp.measurable.comp (hm.mul (Complex.continuous_ofReal.measurable.comp measurable_snd))).mul
        ((hf.continuous_iteratedDeriv 0 (by simp)).measurable.comp measurable_snd)).mul (hA.comp measurable_fst)
    apply (integrable_const B).mono' hmeas.aestronglyMeasurable
    filter_upwards [] with p
    rw [norm_mul,norm_mul]
    have hn : ‖Complex.exp ((((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ))‖ = 1 := by
      rw [show (((R*S p.1:ℝ):ℂ)*Complex.I)*(p.2:ℂ) = ((R*S p.1*p.2:ℝ):ℂ)*Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hn,one_mul]
    have hnorm : ‖g 0 p.2‖ ≤ 1 := by
      simp only [g,iteratedDeriv_zero,f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg graphShellBump.nonneg]
      exact graphShellBump.le_one
    exact (mul_le_mul hnorm (hAb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  have H := rejectedGraph_radial_integral μ hs (by norm_num : (1/4:ℝ) ≤ 4) hR hτ hfail hC hB
    S A g hc hd hz J (le_rfl : (∫ t in (1/4:ℝ)..4, ‖g J t‖) ≤ C)
    (hP.mono (fun z hz => ⟨hz,hAb z⟩)) hI
  simpa [g,f] using H

end
end Falconer
