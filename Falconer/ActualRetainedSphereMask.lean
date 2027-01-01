import Falconer.ActualRejectedAngularDrift
import Falconer.SameLawMaskFamily
import Falconer.ActualRetainedParallel
import Mathlib.Topology.MetricSpace.Thickening

/-! Actual compact angular pair drift without a convex direction set.
The unit sphere is not convex and a convex hull would force the phase
through the singular zero direction; local closed-ball paths in a
genuine open collar avoid that invalid assumption. -/
open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology ENNReal
namespace Falconer
noncomputable section

variable {A X F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (A × X)]

/-- Uniform mixed estimate for compact, not necessarily convex, angular
sets. Nearby angular pairs are joined inside the true open collar;
far pairs use a separate uniform spatial Lipschitz bound. -/
theorem compact_mixed_difference_nonconvex {f : A × X → F} {U : Set (A × X)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {W : Set A} {S : Set X} (hW : IsCompact W) (hS : IsCompact S)
    (hcS : Convex ℝ S) (hdom : W ×ˢ S ⊆ U) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ W, ∀ a₀ ∈ W, ∀ x ∈ S, ∀ y ∈ S,
      ‖(f (a,x)-f (a,y)) - (f (a₀,x)-f (a₀,y))‖ ≤ C * ‖x-y‖ * ‖a-a₀‖ := by
  let K₀ := W ×ˢ S
  have hK₀ : IsCompact K₀ := hW.prod hS
  obtain ⟨δ,hδ,hδsub⟩ := hK₀.exists_cthickening_subset_open hU hdom
  have hKδ : IsCompact (cthickening δ K₀) := hK₀.cthickening
  let J := ContinuousLinearMap.inl ℝ A X
  let K := ContinuousLinearMap.inr ℝ A X
  let L := (ContinuousLinearMap.compL ℝ A (A × X) F).flip J
  let G : A × X → A →L[ℝ] F := fun p => L (fderiv ℝ f p)
  have hG : ContDiffOn ℝ ∞ G U := L.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU (by simp))
  let D := (ContinuousLinearMap.compL ℝ X (A × X) (A →L[ℝ] F)).flip K
  have hD : ContinuousOn (fun p => D (fderiv ℝ G p)) U :=
    D.continuous.comp_continuousOn (hG.continuousOn_fderiv_of_isOpen hU (by simp))
  obtain ⟨M,hM⟩ := hKδ.exists_bound_of_continuousOn (hD.mono hδsub)
  obtain ⟨C₀,hC₀,hsp⟩ := compact_spatial_difference_le hU hf hW hS hcS hdom
  let C := max (max 0 M) (2*C₀/δ)
  have hC : 0 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hGslice (a : A) (x : X) (h : (a,x) ∈ U) :
      HasFDerivAt (fun v => f (v,x)) (G (a,x)) a := by
    have hi : HasFDerivAt (fun v : A => (v,x)) J a := hasFDerivAt_prodMk_left (𝕜 := ℝ) a x
    exact ((hf.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp a hi
  have hDslice (a : A) (x : X) (h : (a,x) ∈ U) :
      HasFDerivAt (fun v => G (a,v)) (D (fderiv ℝ G (a,x))) x := by
    have hi : HasFDerivAt (fun v : X => (a,v)) K x := hasFDerivAt_prodMk_right (𝕜 := ℝ) a x
    exact ((hG.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp x hi
  refine ⟨C,hC,?_⟩
  intro a ha a₀ ha₀ x hx y hy
  by_cases hnear : ‖a-a₀‖ ≤ δ
  · have hball : ∀ b∈closedBall a₀ δ, ∀ z∈S, (b,z) ∈ cthickening δ K₀ := by
      intro b hb z hz
      apply closedBall_subset_cthickening (show (a₀,z)∈K₀ from ⟨ha₀,hz⟩) δ
      change dist (b,z) (a₀,z) ≤ δ
      simpa [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist b a₀)] using hb
    have hballU (b : A) (hb : b∈closedBall a₀ δ) (z : X) (hz : z∈S) :
        (b,z)∈U := hδsub (hball b hb z hz)
    apply (convex_closedBall a₀ δ).norm_image_sub_le_of_norm_fderiv_le
      (fun b hb => ((hGslice b x (hballU b hb x hx)).sub
        (hGslice b y (hballU b hb y hy))).differentiableAt) ?_
        (mem_closedBall_self hδ.le) (by simpa [mem_closedBall,dist_eq_norm] using hnear)
    intro b hb
    rw [((hGslice b x (hballU b hb x hx)).sub (hGslice b y (hballU b hb y hy))).fderiv]
    apply hcS.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hDslice b z (hballU b hb z hz)).differentiableAt) ?_ hy hx
    intro z hz
    rw [(hDslice b z (hballU b hb z hz)).fderiv]
    exact (hM (b,z) (hball b hb z hz)).trans ((le_max_right _ _).trans (le_max_left _ _))
  · have h₁ := hsp a ha x hx y hy
    have h₂ := hsp a₀ ha₀ x hx y hy
    have hc' : 2*C₀/δ ≤ C := le_max_right _ _
    have hδ' : δ ≤ ‖a-a₀‖ := (lt_of_not_ge hnear).le
    have hcoeff : 2*C₀ ≤ C*‖a-a₀‖ := by
      calc
        _ = (2*C₀/δ)*δ := by field_simp
        _ ≤ C*δ := mul_le_mul_of_nonneg_right hc' hδ.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hδ' hC
    calc
      _ ≤ ‖f (a,x)-f (a,y)‖ + ‖f (a₀,x)-f (a₀,y)‖ := norm_sub_le _ _
      _ ≤ C₀*‖x-y‖+C₀*‖x-y‖ := add_le_add h₁ h₂
      _ = (2*C₀)*‖x-y‖ := by ring
      _ ≤ (C*‖a-a₀‖)*‖x-y‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = _ := by ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Physical angular covectors have compact-uniform mixed drift on the
actual full sphere (or any compact direction subset), with no fictitious
convex hull phase domain. The zoom parameter is also compact uniform. -/
theorem actualRetained_mixed_physical_nonconvex {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {Q S : Set E} (hI : IsCompact I) (hQ : IsCompact Q)
    (hS : IsCompact S) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ Q, ∀ x ∈ S, (e,(a,x)) ∈ U) :
    ∃ C ≥ (0 : ℝ), ∀ e ∈ I, ∀ a ∈ Q, ∀ a₀ ∈ Q, ∀ x ∈ S, ∀ y ∈ S,
      ‖(e • retainedAngular ψ (e,(a,x)) - e • retainedAngular ψ (e,(a,y))) -
        (e • retainedAngular ψ (e,(a₀,x)) - e • retainedAngular ψ (e,(a₀,y)))‖ ≤
          C*‖e • x-e • y‖*‖a-a₀‖ := by
  let M : (ℝ × E) × E → ℝ × (E × E) := fun p => (p.1.1,(p.1.2,p.2))
  have hM : ContDiff ℝ ∞ M := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hB : ContDiffOn ℝ ∞ (retainedAngular ψ) U :=
    contDiff_snd.comp_contDiffOn (contDiffOn_actualRetainedPair hU hψ)
  obtain ⟨C,hC,H⟩ := compact_mixed_difference_nonconvex (hU.preimage hM.continuous)
    (hB.comp hM.contDiffOn (fun _ h => h)) (hI.prod hQ) hS hcS
    (fun p hp => hdom p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2)
  refine ⟨C,hC,fun e he a ha a₀ ha₀ x hx y hy => ?_⟩
  have h := H (e,a) ⟨he,ha⟩ (e,a₀) ⟨he,ha₀⟩ x hx y hy
  change ‖(retainedAngular ψ (e,(a,x))-retainedAngular ψ (e,(a,y))) -
    (retainedAngular ψ (e,(a₀,x))-retainedAngular ψ (e,(a₀,y)))‖ ≤ _ at h
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h
  simp only [← smul_sub,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |e| * (C*‖x-y‖*‖a-a₀‖) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

end
end Falconer


/-! Nonzero smooth full-anchor masks now certify the actual physical
parallel count of the fixed occupied grid. Good tests are symmetrized
explicitly, so neither oddness of an arbitrary phase extension nor a
reached/restricted law is silently assumed. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def retainedPhysicalB {L : Type*}
    (ψ : ℝ × (E × E) → ℝ) (e : ℝ) (point : L → E)
    (u : DirectionSphere E) (b : L) : E :=
  e • retainedAngular ψ (e,((u:E),point b))

def retainedPhysicalParallelLocal {L : Type*}
    (s : Finset L) (e : ℝ) (point : L → E) (a : L) (r : ℝ) : Finset L := by
  classical
  exact s.filter (fun b => dist (e • point b) (e • point a) ≤ r)

def retainedPhysicalParallelCount {L : Type*}
    (s : Finset L) (ψ : ℝ × (E × E) → ℝ) (e : ℝ)
    (point : L → E) (a : L) (r width : ℝ) (u : DirectionSphere E) : ℝ≥0∞ :=
  parallelTestCount (retainedPhysicalParallelLocal s e point a r)
    (fun b => {v | ‖retainedPhysicalB ψ e point v b-retainedPhysicalB ψ e point v a‖ ≤ width}) u

theorem retainedPhysicalParallelCount_eq {L : Type*}
    (s : Finset L) (ψ : ℝ × (E × E) → ℝ) (e : ℝ)
    (point : L → E) (a : L) (r width : ℝ) (u : DirectionSphere E) :
    retainedPhysicalParallelCount s ψ e point a r width u =
      ((@Finset.filter L (fun b => dist (e • point b) (e • point a) ≤ r ∧
        ‖retainedPhysicalB ψ e point u b-retainedPhysicalB ψ e point u a‖ ≤ width)
        (Classical.decPred _) s).card : ℝ≥0∞) := by
  classical
  unfold retainedPhysicalParallelCount
  rw [parallelTestCount_eq]
  congr 2
  ext b
  simp [retainedPhysicalParallelLocal,and_assoc]

/-- The actual full-sphere angular drift gives the buffer for the true
local occupied-centre count, with the same frozen grid family. -/
theorem actualRetained_parallel_count_buffer {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U) :
    ∃ M ≥ (0:ℝ), ∀ e∈I, ∀ {L : Type*} (s : Finset L) (point : L→E) (a : L),
      (∀ b∈s, point b∈S) → point a∈S →
      ∀ (B : ℝ), 0 ≤ B → ∀ {R σ J c i : ℝ},
      0 < R → 0 < J → 0 < c →
      4*c*(M*B)*R^(50*σ) ≤ R^(500*σ)/J →
      ∀ (g l : ℕ) (T₀ : ℝ≥0∞) (u v : DirectionSphere E),
      retainedPhysicalParallelCount s ψ e point a (B*(2:ℝ)^(-(g:ℝ)))
        (directionTestWidth R σ J i (g+l)) u ≤ T₀ →
      dist v u < 4*c/directionTestScale R σ l →
      retainedPhysicalParallelCount s ψ e point a (B*(2:ℝ)^(-(g:ℝ)))
        (directionTestWidth R σ J (i+1) (g+l)) v ≤ T₀ := by
  obtain ⟨M,hM,Hmix⟩ := actualRetained_mixed_physical_nonconvex hU hψ hI
    (isCompact_sphere (0:E) 1) hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro e he L s point a hs ha B hB R σ J c i hR hJ hc hsmall g l T₀ u v hu huv
  unfold retainedPhysicalParallelCount at hu ⊢
  apply le_trans _ hu
  let r := B*(2:ℝ)^(-(g:ℝ))
  have hgap := directionTest_drift_margin hR hc.le (mul_nonneg hM hB) hJ hsmall g l i
  apply directionTest_parallelCount_le (retainedPhysicalParallelLocal s e point a r)
    (fun w b => retainedPhysicalB ψ e point w b-retainedPhysicalB ψ e point w a)
    (ε := (M*B)*(2:ℝ)^(-(g:ℝ))*(4*c/directionTestScale R σ l)) hgap
  intro b hb
  obtain ⟨hbs,hbr⟩ := Finset.mem_filter.mp hb
  have hm := Hmix e he (u:E) u.property (v:E) v.property (point b) (hs b hbs) (point a) ha
  change ‖(retainedPhysicalB ψ e point u b-retainedPhysicalB ψ e point u a) -
    (retainedPhysicalB ψ e point v b-retainedPhysicalB ψ e point v a)‖ ≤ _ at hm
  have hd : ‖e • point b-e • point a‖ ≤ B*(2:ℝ)^(-(g:ℝ)) := by
    simpa [dist_eq_norm,r] using hbr
  have huv' : ‖(u:E)-(v:E)‖ ≤ 4*c/directionTestScale R σ l := by
    rw [← dist_eq_norm,dist_comm]
    exact huv.le
  calc
    _ ≤ M*‖e • point b-e • point a‖*‖(u:E)-(v:E)‖ := hm
    _ ≤ (M*(B*(2:ℝ)^(-(g:ℝ))))*(4*c/directionTestScale R σ l) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd hM) huv' (norm_nonneg _)
        (by positivity)
    _ = _ := by ring

/-- Explicitly antipodal full-anchor good sets of the actual phase.
No phase-parity law is imported; both signed tests are retained. -/
def retainedPhysicalParallelGood {L : Type*}
    (s : Finset L) (ψ : ℝ × (E × E) → ℝ) (e : ℝ) (point : L → E)
    (a : L) (r width : ℝ) (T₀ : ℝ≥0∞) : Set (DirectionSphere E) :=
  {u | retainedPhysicalParallelCount s ψ e point a r width u ≤ T₀ ∧
    retainedPhysicalParallelCount s ψ e point a r width (-u) ≤ T₀}

/-- Construction of the already-defined full-anchor family from the
actual physical covectors. All descriptors use their original local
spatial family; only the level's threshold width changes. -/
theorem actualRetained_fullParallelTests {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    {I : Set ℝ} {S : Set E} (hI : IsCompact I) (hS : IsCompact S)
    (hcS : Convex ℝ S)
    (hdom : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U) :
    ∃ M ≥ (0:ℝ), ∀ e∈I, ∀ {L D : Type*} (s : Finset L) (point : L→E)
      (anchor : D→L) (g l : D→ℕ) (T₀ : D→ℝ≥0∞),
      (∀ b∈s, point b∈S) → (∀ d, point (anchor d)∈S) →
      ∀ (B : ℝ), 0 ≤ B → ∀ {R σ J c : ℝ},
      0 < R → 0 < J → 0 < c →
      4*c*(M*B)*R^(50*σ) ≤ R^(500*σ)/J →
      ∃ F : FullAnchorTests D E,
        (∀ n d, F.good n d = retainedPhysicalParallelGood s ψ e point (anchor d)
          (B*(2:ℝ)^(-(g d:ℝ))) (directionTestWidth R σ J n (g d+l d)) (T₀ d)) ∧
        (∀ d, F.radius d = c/directionTestScale R σ (l d)) := by
  obtain ⟨M,hM,HM⟩ := actualRetained_parallel_count_buffer hU hψ hI hS hcS hdom
  refine ⟨M,hM,?_⟩
  intro e he L D s point anchor g l T₀ hs ha B hB R σ J c hR hJ hc hsmall
  let good : ℕ → D → Set (DirectionSphere E) := fun n d =>
    retainedPhysicalParallelGood s ψ e point (anchor d) (B*(2:ℝ)^(-(g d:ℝ)))
      (directionTestWidth R σ J n (g d+l d)) (T₀ d)
  let radius := fun d => c/directionTestScale R σ (l d)
  let F : FullAnchorTests D E :=
    { good := good
      radius := radius
      radius_pos := fun d => div_pos hc (directionTestScale_pos R σ (l d))
      antipodal := by
        intro n d w
        simp [good,retainedPhysicalParallelGood,and_comm]
      buffer := by
        intro n d w v hv hd
        obtain ⟨hv₁,hv₂⟩ := hv
        have hd' : dist w v < 4*c/directionTestScale R σ (l d) := by
          simpa [radius,mul_div_assoc] using hd
        have hdn : dist (-w : DirectionSphere E) (-v) < 4*c/directionTestScale R σ (l d) := by
          change dist (-(w:E)) (-(v:E)) < _
          rw [dist_neg_neg]
          exact hd'
        have h₁ := HM e he s point (anchor d) hs (ha d) B hB hR hJ hc hsmall (g d) (l d)
          (T₀ d) v w hv₁ hd'
        have h₂ := HM e he s point (anchor d) hs (ha d) B hB hR hJ hc hsmall (g d) (l d)
          (T₀ d) (-v) (-w) hv₂ hdn
        change retainedPhysicalParallelCount s ψ e point (anchor d) (B*(2:ℝ)^(-(g d:ℝ)))
            (directionTestWidth R σ J ((n+1:ℕ):ℝ) (g d+l d)) w ≤ T₀ d ∧
          retainedPhysicalParallelCount s ψ e point (anchor d) (B*(2:ℝ)^(-(g d:ℝ)))
            (directionTestWidth R σ J ((n+1:ℕ):ℝ) (g d+l d)) (-w) ≤ T₀ d
        push_cast
        exact ⟨h₁,h₂⟩ }
  exact ⟨F,fun n d=>rfl,fun d=>rfl⟩

end
end Falconer


/-! Actual positive cell-cap symbol incidence supplies a witnessed full
original parallel test after smoothing, with exact parent geometry.
The mask is an explicit factor in the symbol, not an assumed certificate. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def retainedMaskedSymbol {L X : Type*} [DecidableEq L]
    (F : FullAnchorTests L E) (n : ℕ) (w₀ : DirectionSphere E)
    (b : L → DirectionSphere E → X → ℂ)
    (a : L) (v : DirectionSphere E) (x : X) : ℂ :=
  (F.mask n a w₀ v : ℂ)*b a v x

/-- Actual pointwise test at positive weighted masked mass. The input
good set is its exact full original count, and the true grid yields
the same-parent inclusion; no independent hmask or allowed-set premise. -/
theorem actualRetained_count_from_fullMask
    {L X : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace X] {d : ℕ}
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) {h : ℝ} (hh : 0 < h)
    (grid : L → Fin d → ℤ) (point : L → E)
    (level : ℕ) {e : ℝ} (ψ : ℝ × (E × E) → ℝ)
    (hcent : ∀ a, e • point a = retainedGridCenter basis o h (grid a))
    (μ : Measure (DirectionSphere E)) (ν : L → Measure X)
    (w : DirectionSphere E → ℝ) (b : L → DirectionSphere E → X → ℂ)
    (F : FullAnchorTests L E) (n : ℕ) (w₀ : DirectionSphere E)
    (cap : Set (DirectionSphere E)) {δ R W : ℝ} {H : ℕ}
    (hR : Real.sqrt d*(h*(2:ℝ)^level) ≤ R)
    (hgood : ∀ a, F.good (n+1) a =
      retainedPhysicalParallelGood Finset.univ ψ e point a R W (H:ℝ≥0∞))
    (hcap : ∀ a, ∀ᵐ z ∂μ.prod (ν a), 0 < w z.1 →
      z.1∈cap ∧ dist z.1 w₀ ≤ δ) :
    ∀ a, 0 < incidenceMass (μ := μ) (ν := ν a) w (retainedMaskedSymbol F n w₀ b a) →
      ∃ v∈cap, dist v w₀ ≤ δ ∧ ∃ allowed : Finset L, allowed.card ≤ H ∧
      (∀ l, (fun i => grid l i / (2:ℤ)^level) = (fun i => grid a i / (2:ℤ)^level) →
        ‖retainedPhysicalB ψ e point v l-retainedPhysicalB ψ e point v a‖ ≤ W →
        l ∈ allowed) := by
  classical
  intro a ha
  obtain ⟨⟨v,x⟩,hv,hw,hb⟩ := has_witness_in_of_incidenceMass_pos w
    (retainedMaskedSymbol F n w₀ b a)
    {z | 0 < w z.1 → z.1∈cap ∧ dist z.1 w₀ ≤ δ} (hcap a) ha
  have hc := hv hw
  have hnz : F.mask n a w₀ v ≠ 0 := by
    intro hz
    apply hb
    simp [retainedMaskedSymbol,hz]
  have hg := F.value_support n a w₀ v hnz
  rw [hgood a] at hg
  have htest : retainedPhysicalParallelCount Finset.univ ψ e point a R W v ≤ (H:ℝ≥0∞) := hg.1
  rw [retainedPhysicalParallelCount_eq] at htest
  let allowed := (@Finset.filter L (fun l => dist (e • point l) (e • point a) ≤ R ∧
        ‖retainedPhysicalB ψ e point v l-retainedPhysicalB ψ e point v a‖ ≤ W)
        (Classical.decPred _) Finset.univ)
  have hcard : allowed.card ≤ H := by exact_mod_cast htest
  refine ⟨v,hc.1,hc.2,allowed,hcard,?_⟩
  intro l hl hd
  apply (@Finset.mem_filter L _ (Classical.decPred _) Finset.univ l).mpr
  refine ⟨Finset.mem_univ _,?_,hd⟩
  rw [hcent l,hcent a]
  exact retainedGrid_same_parent_radius basis o hh level _ _ hl hR

end
end Falconer


/-! Both physical grids are now actual translated lattices, the right
phase inverse follows from the genuine flat limit, and left activity is
the positive full masked symbol incidence above. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actualRetained_grid_degree_from_fullMask
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p)∈U → ψ (0,p)=⟪p.2,radialNormalize p.1⟫_ℝ)
    {I : Set ℝ} {S T : Set E} (hI : IsCompact I)
    (hS : IsCompact S) (hT : IsCompact T) (hcS : Convex ℝ S) (hcT : Convex ℝ T)
    (hdom : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    {r : ℝ} (hr : 0 < r) (hcollar : Icc (-r) r ×ˢ (sphere (0:E) 1 ×ˢ T) ⊆ U) :
    ∃ M ≥ (0:ℝ), ∃ ε > (0:ℝ), ∀ e∈I, 0 < e → |e| < ε →
      ∀ {L D X : Type*} [Fintype L] [DecidableEq L] [DecidableEq D] [MeasurableSpace X]
        {d₁ d₂ : ℕ} (basis₁ : OrthonormalBasis (Fin d₁) ℝ E)
        (basis₂ : OrthonormalBasis (Fin d₂) ℝ E) (o₁ o₂ : E)
        (h₁ h₂ : ℝ), 0 < h₁ → 0 < h₂ →
      ∀ (point₁ : L→E) (point₂ : D→E) (grid₁ : L→Fin d₁→ℤ) (grid₂ : D→Fin d₂→ℤ),
      (∀ a, point₁ a∈S) → (∀ b, point₂ b∈T) →
      (∀ a, e • point₁ a = retainedGridCenter basis₁ o₁ h₁ (grid₁ a)) →
      (∀ b, e • point₂ b = retainedGridCenter basis₂ o₂ h₂ (grid₂ b)) →
      Function.Injective (fun b => e • point₂ b) →
      ∀ (level : ℕ) (cols : Finset (L×D)) (u : L×D) (active₂ : D→Prop)
        (w₀ q : DirectionSphere E) (F : FullAnchorTests L E) (n : ℕ)
        (μ : Measure (DirectionSphere E)) (ν : L→Measure X)
        (w : DirectionSphere E→ℝ) (b : L→DirectionSphere E→X→ℂ)
        (δ R W τ : ℝ) (H k : ℕ),
      0 ≤ δ → 0 ≤ R → Real.sqrt d₁*(h₁*(2:ℝ)^level) ≤ R →
      τ+τ+M*R*δ ≤ W → h₂⁻¹*(4*(2*τ)) ≤ (k:ℝ) →
      (∀ a, F.good (n+1) a =
        retainedPhysicalParallelGood Finset.univ ψ e point₁ a R W (H:ℝ≥0∞)) →
      (∀ a, ∀ᵐ z ∂μ.prod (ν a), 0 < w z.1 → dist z.1 w₀ ≤ δ) →
      let parent := fun a i => grid₁ a i/(2:ℤ)^level
      let parents := (Finset.univ : Finset L).image parent
      let active₁ := fun a => 0 < incidenceMass (μ:=μ) (ν:=ν a) w (retainedMaskedSymbol F n w₀ b a)
      let φ₁ := fun a => e*ψ (e,((w₀:E),point₁ a))
      let φ₂ := fun b => e*ψ (e,((q:E),point₂ b))
      letI := Classical.propDecidable
      (cols.filter (RetainedAdj active₁ active₂ φ₁ φ₂
        (retainedPhysicalB ψ e point₁ w₀) (retainedPhysicalB ψ e point₂ q) τ u)).card ≤
        (parents.card*H)*(2*k+1)^d₂ := by
  classical
  obtain ⟨M,hM,Hmix⟩ := actualRetained_mixed_physical_nonconvex hU hψ hI
    (isCompact_sphere (0:E) 1) hS hcS hdom
  obtain ⟨ε,hε,Hinv⟩ := actualRetainedPair_inverse_on_parent hU hψ hflat
    (isCompact_sphere (0:E) 1) hT hcT
    (fun q hq => by simpa [mem_sphere,dist_zero_right] using hq) hr hcollar
  refine ⟨M,hM,ε,hε,?_⟩
  intro e he hep heε L D X iL iLEq iDEq iX d₁ d₂ basis₁ basis₂ o₁ o₂ h₁ h₂ hh₁ hh₂
    point₁ point₂ grid₁ grid₂ hs ht hcent₁ hcent₂ hinj₂ level cols u active₂ w₀ q F n μ ν w b δ R W τ H k
    hδ hR hdiam hwidth hsize hgood hcap
  let parent : L→Fin d₁→ℤ := fun a i => grid₁ a i/(2:ℤ)^level
  let parents := (Finset.univ : Finset L).image parent
  let active₁ : L→Prop := fun a => 0 < incidenceMass (μ:=μ) (ν:=ν a) w (retainedMaskedSymbol F n w₀ b a)
  let φ₁ : L→ℝ := fun a => e*ψ (e,((w₀:E),point₁ a))
  let φ₂ : E→ℝ := fun z => e*ψ (e,((q:E),e⁻¹ • z))
  let B₂ : E→E := fun z => e • retainedAngular ψ (e,((q:E),e⁻¹ • z))
  have hcancel (z : E) : e⁻¹ • (e • z) = z := by rw [smul_smul,inv_mul_cancel₀ hep.ne',one_smul]
  have hInv (a b : D) : dist (e • point₂ a) (e • point₂ b) ≤
      4*dist (φ₂ (e • point₂ a),B₂ (e • point₂ a)) (φ₂ (e • point₂ b),B₂ (e • point₂ b)) := by
    have hh := actualRetainedPair_physical_inverse (Hinv e heε (q:E) q.property
      (point₂ a) (ht a) (point₂ b) (ht b))
    simpa only [φ₂,B₂,hcancel,actualRetainedPair,Prod.smul_mk,smul_eq_mul] using hh
  obtain ⟨hInj,hGrid⟩ := retainedGridCenter_witness basis₂ o₂ hh₂ (fun b => e • point₂ b)
    grid₂ hinj₂ hcent₂
  have hcap' : ∀ a : L, ∀ᵐ z ∂μ.prod (ν a), 0 < w z.1 →
      z.1∈(univ:Set (DirectionSphere E)) ∧ dist z.1 w₀≤δ := by
    intro a
    filter_upwards [hcap a] with z hz hwp
    exact ⟨mem_univ _,hz hwp⟩
  have hcount := actualRetained_count_from_fullMask basis₁ o₁ hh₁ grid₁ point₁ level ψ hcent₁
    μ ν w b F n w₀ univ hdiam hgood hcap'
  have htransfer : ∀ a, active₁ a → ∃ v : DirectionSphere E, ∃ allowed : Finset L,
      allowed.card≤H ∧ (∀ l, parent l=parent a →
        ‖(retainedPhysicalB ψ e point₁ v l-retainedPhysicalB ψ e point₁ v a)-
          (retainedPhysicalB ψ e point₁ w₀ l-retainedPhysicalB ψ e point₁ w₀ a)‖ ≤ M*R*δ) ∧
      (∀ l, parent l=parent a →
        ‖retainedPhysicalB ψ e point₁ v l-retainedPhysicalB ψ e point₁ v a‖ ≤ W → l∈allowed) := by
    intro a ha
    obtain ⟨v,_,hdist,allowed,hcard,hallowed⟩ := hcount a ha
    refine ⟨v,allowed,hcard,?_,hallowed⟩
    intro l hl
    have hm := Hmix e he (v:E) v.property (w₀:E) w₀.property
      (point₁ l) (hs l) (point₁ a) (hs a)
    have hd : ‖e • point₁ l-e • point₁ a‖≤R := by
      rw [← dist_eq_norm,hcent₁ l,hcent₁ a]
      exact retainedGrid_same_parent_radius basis₁ o₁ hh₁ level _ _ hl hdiam
    have hdist' : ‖(v:E)-(w₀:E)‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact hdist
    exact hm.trans (mul_le_mul (mul_le_mul_of_nonneg_left hd hM) hdist'
      (norm_nonneg _) (mul_nonneg hM hR))
  have H' := retainedAdj_degree_le cols u active₁ active₂ φ₁ φ₂
    (retainedPhysicalB ψ e point₁) w₀ B₂ (fun b => e • point₂ b)
    parent parents H k grid₂ (by norm_num : (0:ℝ)≤4) (inv_nonneg.mpr hh₂.le)
    hwidth hsize (fun v _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
    htransfer hInj hInv hGrid
  have hφ : φ₂ ∘ (fun b => e • point₂ b) = (fun b => e*ψ (e,((q:E),point₂ b))) := by
    funext b
    change e*ψ (e,((q:E),e⁻¹ • (e • point₂ b))) = _
    rw [hcancel]
  have hB : B₂ ∘ (fun b => e • point₂ b) = retainedPhysicalB ψ e point₂ q := by
    funext b
    change e • retainedAngular ψ (e,((q:E),e⁻¹ • (e • point₂ b))) = _
    rw [hcancel]
    rfl
  dsimp only at H' ⊢
  refine le_trans ?_ H'
  apply Finset.card_le_card
  intro v hv
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1,by rw [hφ,hB]; exact hv.2⟩

end
end Falconer


/-! Two genuine endpoint grids with their original masks and laws.
The retained graph is counted from either endpoint and the actual
minimum is available, rather than a product or a cap-count loss. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure ActualRetainedMaskedGrid
    (ψ : ℝ × (E × E) → ℝ) (e : ℝ) (S : Set E)
    (L X : Type*) [Fintype L] [DecidableEq L] [MeasurableSpace X] (d : ℕ) where
  basis : OrthonormalBasis (Fin d) ℝ E
  origin : E
  spacing : ℝ
  spacing_pos : 0 < spacing
  point : L→E
  grid : L→Fin d→ℤ
  point_mem : ∀ a, point a∈S
  physical_center : ∀ a, e • point a = retainedGridCenter basis origin spacing (grid a)
  physical_injective : Function.Injective (fun a => e • point a)
  parentLevel : ℕ
  F : FullAnchorTests L E
  n : ℕ
  capCenter : DirectionSphere E
  μ : Measure (DirectionSphere E)
  ν : L→Measure X
  weight : DirectionSphere E→ℝ
  symbol : L→DirectionSphere E→X→ℂ
  capRadius : ℝ
  spatialRadius : ℝ
  width : ℝ
  threshold : ℕ
  capRadius_nonneg : 0 ≤ capRadius
  spatialRadius_nonneg : 0 ≤ spatialRadius
  parent_diameter : Real.sqrt d*(spacing*(2:ℝ)^parentLevel) ≤ spatialRadius
  exact_good : ∀ a, F.good (n+1) a =
    retainedPhysicalParallelGood Finset.univ ψ e point a spatialRadius width (threshold:ℝ≥0∞)
  cap_support : ∀ a, ∀ᵐ z ∂μ.prod (ν a), 0 < weight z.1 → dist z.1 capCenter ≤ capRadius

namespace ActualRetainedMaskedGrid
variable {ψ : ℝ × (E × E) → ℝ} {e : ℝ} {S : Set E}
  {L X : Type*} [Fintype L] [DecidableEq L] [MeasurableSpace X] {d : ℕ}

def active (A : ActualRetainedMaskedGrid ψ e S L X d) (a : L) : Prop :=
  0 < incidenceMass (μ:=A.μ) (ν:=A.ν a) A.weight (retainedMaskedSymbol A.F A.n A.capCenter A.symbol a)

def scalar (A : ActualRetainedMaskedGrid ψ e S L X d) (a : L) : ℝ :=
  e*ψ (e,((A.capCenter:E),A.point a))

def angular (A : ActualRetainedMaskedGrid ψ e S L X d) : L→E :=
  retainedPhysicalB ψ e A.point A.capCenter

def parents (A : ActualRetainedMaskedGrid ψ e S L X d) : Finset (Fin d→ℤ) :=
  (Finset.univ : Finset L).image (fun a i => A.grid a i/(2:ℤ)^A.parentLevel)

end ActualRetainedMaskedGrid

theorem actualRetained_twoMaskedGrid_degree_min
    {ψ : ℝ × (E × E) → ℝ} {U : Set (ℝ × (E × E))}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p)∈U → ψ (0,p)=⟪p.2,radialNormalize p.1⟫_ℝ)
    {I : Set ℝ} {S T : Set E} (hI : IsCompact I)
    (hS : IsCompact S) (hT : IsCompact T) (hcS : Convex ℝ S) (hcT : Convex ℝ T)
    (hdomS : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈S, (e,(a,x))∈U)
    (hdomT : ∀ e∈I, ∀ a∈sphere (0:E) 1, ∀ x∈T, (e,(a,x))∈U)
    {r : ℝ} (hr : 0 < r)
    (hcollarS : Icc (-r) r ×ˢ (sphere (0:E) 1 ×ˢ S) ⊆ U)
    (hcollarT : Icc (-r) r ×ˢ (sphere (0:E) 1 ×ˢ T) ⊆ U) :
    ∃ M ≥ (0:ℝ), ∃ ε > (0:ℝ), ∀ e∈I, 0 < e → |e| < ε →
      ∀ {L D X Y : Type*} [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
        [MeasurableSpace X] [MeasurableSpace Y] {d₁ d₂ : ℕ}
        (A : ActualRetainedMaskedGrid ψ e S L X d₁)
        (B : ActualRetainedMaskedGrid ψ e T D Y d₂)
        (cols : Finset (L×D)) (u : L×D) (τ : ℝ) (k₁ k₂ : ℕ),
      τ+τ+M*A.spatialRadius*A.capRadius≤A.width →
      τ+τ+M*B.spatialRadius*B.capRadius≤B.width →
      A.spacing⁻¹*(4*(2*τ))≤(k₁:ℝ) →
      B.spacing⁻¹*(4*(2*τ))≤(k₂:ℝ) →
      (@Finset.filter (L×D) (RetainedAdj A.active B.active A.scalar B.scalar
        A.angular B.angular τ u) (Classical.decPred _) cols).card ≤
        min ((A.parents.card*A.threshold)*(2*k₂+1)^d₂)
            ((B.parents.card*B.threshold)*(2*k₁+1)^d₁) := by
  classical
  obtain ⟨M₁,hM₁,ε₁,hε₁,H₁⟩ := actualRetained_grid_degree_from_fullMask hU hψ hflat
    hI hS hT hcS hcT hdomS hr hcollarT
  obtain ⟨M₂,hM₂,ε₂,hε₂,H₂⟩ := actualRetained_grid_degree_from_fullMask hU hψ hflat
    hI hT hS hcT hcS hdomT hr hcollarS
  refine ⟨max M₁ M₂,hM₁.trans (le_max_left _ _),min ε₁ ε₂,lt_min hε₁ hε₂,?_⟩
  intro e he hep heε L D X Y iL iLEq iD iDEq iX iY d₁ d₂ A B cols u τ k₁ k₂
    hwidthA hwidthB hsizeA hsizeB
  have hwidthA' : τ+τ+M₁*A.spatialRadius*A.capRadius≤A.width :=
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) A.spatialRadius_nonneg)
      A.capRadius_nonneg) _).trans hwidthA
  have hwidthB' : τ+τ+M₂*B.spatialRadius*B.capRadius≤B.width :=
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) B.spatialRadius_nonneg)
      B.capRadius_nonneg) _).trans hwidthB
  have hleft := H₁ e he hep (heε.trans_le (min_le_left _ _))
    A.basis B.basis A.origin B.origin A.spacing B.spacing A.spacing_pos B.spacing_pos
    A.point B.point A.grid B.grid A.point_mem B.point_mem A.physical_center B.physical_center
    B.physical_injective A.parentLevel cols u B.active A.capCenter B.capCenter A.F A.n
    A.μ A.ν A.weight A.symbol A.capRadius A.spatialRadius A.width τ A.threshold k₂
    A.capRadius_nonneg A.spatialRadius_nonneg A.parent_diameter hwidthA' hsizeB A.exact_good A.cap_support
  have hright := H₂ e he hep (heε.trans_le (min_le_right _ _))
    B.basis A.basis B.origin A.origin B.spacing A.spacing B.spacing_pos A.spacing_pos
    B.point A.point B.grid A.grid B.point_mem A.point_mem B.physical_center A.physical_center
    A.physical_injective B.parentLevel ((cols.map (Equiv.prodComm L D).toEmbedding)) u.swap A.active
    B.capCenter A.capCenter B.F B.n B.μ B.ν B.weight B.symbol B.capRadius B.spatialRadius B.width τ B.threshold k₁
    B.capRadius_nonneg B.spatialRadius_nonneg B.parent_diameter hwidthB' hsizeA B.exact_good B.cap_support
  exact retainedAdj_card_le_min cols A.active B.active A.scalar B.scalar A.angular B.angular τ u hleft hright

end
end Falconer


/-! Actual odd phase extension makes its angular Riesz derivative even.
This verifies that explicit symmetrization costs nothing for the true
signed phase when its supplied oddness holds on the open phase chart. -/
open Set Metric Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem fderiv_even_of_eventual_odd {f : E→ℝ} {q : E}
    (hq : DifferentiableAt ℝ f q) (hnq : DifferentiableAt ℝ f (-q))
    (hodd : (fun v => f (-v)) =ᶠ[𝓝 q] (fun v => -f v)) :
    fderiv ℝ f (-q) = fderiv ℝ f q := by
  have h₁ := (hnq.hasFDerivAt.comp q (hasFDerivAt_id (𝕜:=ℝ) q).neg).fderiv
  have h₂ := hq.hasFDerivAt.neg.fderiv
  have h := hodd.fderiv_eq (𝕜:=ℝ)
  change fderiv ℝ (f ∘ Neg.neg) q = fderiv ℝ (fun v => -f v) q at h
  rw [h₁,h₂] at h
  ext z
  have hz := congrArg (fun L : E→L[ℝ] ℝ => L z) h
  simpa [ContinuousLinearMap.comp_apply] using hz

theorem actualRetained_angular_antipodal {ψ : ℝ × (E × E) → ℝ}
    {O : Set E} (hO : IsOpen O) {e : ℝ} {x q : E}
    (hq : q∈O) (hnq : -q∈O)
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hdom : ∀ w∈O, (e,(w,x))∈U)
    (hodd : ∀ w∈O, -w∈O → ψ (e,(-w,x)) = -ψ (e,(w,x))) :
    retainedAngular ψ (e,(-q,x)) = retainedAngular ψ (e,(q,x)) := by
  let f : E→ℝ := fun v => ψ (e,(v,x))
  have hM : Differentiable ℝ (fun v : E => (e,(v,x))) :=
    (differentiable_const e).prodMk (differentiable_id.prodMk (differentiable_const x))
  have hqD := (hψ.contDiffAt (hU.mem_nhds (hdom q hq))).differentiableAt (by simp)
  have hnqD := (hψ.contDiffAt (hU.mem_nhds (hdom (-q) hnq))).differentiableAt (by simp)
  have hqf : DifferentiableAt ℝ f q := hqD.comp q (hM _)
  have hnqf : DifferentiableAt ℝ f (-q) := hnqD.comp (-q) (hM _)
  have heven : (fun v => f (-v)) =ᶠ[𝓝 q] (fun v => -f v) := by
    filter_upwards [hO.mem_nhds hq,(continuous_neg.continuousAt : ContinuousAt (fun v : E => -v) q).eventually_mem
      (hO.mem_nhds hnq)] with v hv hvn
    exact hodd v hv hvn
  rw [retainedAngular_eq_slice hnqD,retainedAngular_eq_slice hqD]
  congr 1
  exact fderiv_even_of_eventual_odd hqf hnqf heven

theorem retainedPhysicalParallelGood_of_even {L : Type*}
    (s : Finset L) (ψ : ℝ × (E × E) → ℝ) (e : ℝ) (point : L→E)
    (a : L) (r width : ℝ) (T₀ : ℝ≥0∞)
    (heven : ∀ u : DirectionSphere E, ∀ b, retainedPhysicalB ψ e point (-u) b =
      retainedPhysicalB ψ e point u b) :
    retainedPhysicalParallelGood s ψ e point a r width T₀ =
      {u | retainedPhysicalParallelCount s ψ e point a r width u ≤ T₀} := by
  ext u
  have he : retainedPhysicalParallelCount s ψ e point a r width (-u) =
      retainedPhysicalParallelCount s ψ e point a r width u := by
    rw [retainedPhysicalParallelCount_eq,retainedPhysicalParallelCount_eq]
    apply congrArg (fun C : Finset L => (C.card:ℝ≥0∞))
    ext b
    simp only [Finset.mem_filter,heven]
  simp [retainedPhysicalParallelGood,he]

end
end Falconer


/-! Transfer the actual ambient two-cap incidence mean to the exact
sphere-valued full-anchor mask. With the signed phase's verified
parity, symmetrizing the good set introduces no additional loss. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal BigOperators
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem actualRetained_parallelGood_raw {ψ : ℝ × (E × E) → ℝ}
    {O S : Set E} (hO : IsOpen O) {e : ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hsphere : ∀ w : E, ‖w‖=1 → w∈O)
    (hdom : ∀ w∈O, ∀ x∈S, (e,(w,x))∈U)
    (hodd : ∀ w∈O, -w∈O → ∀ x∈S, ψ (e,(-w,x)) = -ψ (e,(w,x)))
    {L : Type*} (s : Finset L) (point : L→E) (hpoint : ∀ b, point b∈S)
    (a : L) (r width : ℝ) (T₀ : ℝ≥0∞) :
    retainedPhysicalParallelGood s ψ e point a r width T₀ =
      {u | retainedPhysicalParallelCount s ψ e point a r width u ≤ T₀} := by
  apply retainedPhysicalParallelGood_of_even
  intro u b
  have hu : ‖(u:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
  have hup : (u:E)∈O := hsphere u hu
  have hun : -(u:E)∈O := hsphere _ (by simpa using hu)
  unfold retainedPhysicalB
  change e • retainedAngular ψ (e,(-(u:E),point b)) =
    e • retainedAngular ψ (e,((u:E),point b))
  rw [actualRetained_angular_antipodal hO hup hun hU hψ
    (fun v hv => hdom v hv (point b) (hpoint b))
    (fun v hv hvn => hodd v hv hvn (point b) (hpoint b))]

/-- The original ambient direction indicator and the subtype direction
mask count exactly the same original occupied centers. -/
theorem retainedPhysicalParallelCount_ambient_eq {L : Type*}
    (s : Finset L) (ψ : ℝ × (E × E) → ℝ) (e : ℝ) (point : L→E)
    (a : L) (r width : ℝ) (u : DirectionSphere E) :
    retainedPhysicalParallelCount s ψ e point a r width u =
      parallelTestCount (retainedPhysicalParallelLocal s e point a r)
        (fun b => parallelDirectionEvent (fun v b => e • retainedAngular ψ (e,(v,point b))) a b width)
        (u:E) := by
  unfold retainedPhysicalParallelCount parallelTestCount
  apply Finset.sum_congr rfl
  intro b hb
  have hu : ‖(u:E)‖=1 := by simpa [mem_sphere,dist_zero_right] using u.property
  simp [Set.indicator,parallelDirectionEvent,retainedPhysicalB,hu]

/-- A measurable pushforward of the original sphere law makes the proved
ambient incidence mean pay the mask's actual complement. There is no
change of endpoint law or recount in the transfer. -/
theorem retainedPhysicalParallelGood_bad_mass_from_ambient
    {ψ : ℝ × (E × E) → ℝ} {O S : Set E} (hO : IsOpen O) {e : ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hsphere : ∀ w : E, ‖w‖=1 → w∈O)
    (hdom : ∀ w∈O, ∀ x∈S, (e,(w,x))∈U)
    (hodd : ∀ w∈O, -w∈O → ∀ x∈S, ψ (e,(-w,x)) = -ψ (e,(w,x)))
    {L : Type*} (s : Finset L) (point : L→E) (hpoint : ∀ b, point b∈S)
    (a : L) (r width : ℝ) (T₀ B : ℝ≥0∞)
    (ν : Measure (DirectionSphere E))
    (hbound : T₀*(ν.map (fun u : DirectionSphere E => (u:E)))
      {v | T₀ ≤ parallelTestCount (retainedPhysicalParallelLocal s e point a r)
        (fun b => parallelDirectionEvent (fun v b => e • retainedAngular ψ (e,(v,point b))) a b width) v} ≤ B) :
    T₀*ν ((retainedPhysicalParallelGood s ψ e point a r width T₀)ᶜ) ≤ B := by
  let Bfun := fun (v : E) (b : L) => e • retainedAngular ψ (e,(v,point b))
  let A := {v : E | T₀ ≤ parallelTestCount (retainedPhysicalParallelLocal s e point a r)
    (fun b => parallelDirectionEvent Bfun a b width) v}
  have hm : ∀ b, ContinuousOn (fun v => Bfun v b) {v : E | ‖v‖=1} :=
    fun b => retainedAngular_continuousOn_sphere hU hψ e (point b)
      (fun v hv => hdom v (hsphere v hv) (point b) (hpoint b))
  have hmeas : Measurable (fun v : E => parallelTestCount (retainedPhysicalParallelLocal s e point a r)
      (fun b => parallelDirectionEvent Bfun a b width) v) := by
    unfold parallelTestCount
    exact Finset.measurable_sum _ (fun b _ => measurable_const.indicator
      (parallelDirectionEvent_measurable_on_sphere Bfun a b width hm))
  have hmA : MeasurableSet A := measurableSet_le measurable_const hmeas
  change T₀*(ν.map (fun u : DirectionSphere E => (u:E))) A ≤ B at hbound
  rw [Measure.map_apply measurable_subtype_coe hmA] at hbound
  apply le_trans _ hbound
  apply mul_le_mul_left'
  apply measure_mono
  rw [actualRetained_parallelGood_raw hO hU hψ hsphere hdom hodd s point hpoint a r width T₀]
  intro u hu
  change T₀ ≤ parallelTestCount (retainedPhysicalParallelLocal s e point a r)
    (fun b => parallelDirectionEvent Bfun a b width) (u:E)
  rw [← retainedPhysicalParallelCount_ambient_eq]
  change ¬retainedPhysicalParallelCount s ψ e point a r width u ≤ T₀ at hu
  exact (lt_of_not_ge hu).le

end
end Falconer


/-! Original profile mass pays the number of actual dyadic parent labels
in one current ancestor; this supplies the parent multiplicity in the
retained two-sided degree, rather than a free combinatorial exponent. -/
open Set Metric MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem retainedPhysicalParent_add {d : ℕ} (k l : ℕ) (z : Fin d→ℤ) :
    retainedPhysicalParent l (retainedPhysicalParent k z) = retainedPhysicalParent (k+l) z := by
  funext i
  unfold retainedPhysicalParent
  rw [Int.ediv_ediv_eq_ediv_mul _ (by positivity : 0≤(2:ℤ)^k),← pow_add]

/-- Actual parent-label count in a single current ancestor, paid by
its original class measure and the original profile's lower parent
masses. Negative indices obey the same integer-divided parent identity. -/
theorem retainedPhysicalParent_ancestor_mass_count {d : ℕ}
    (μ : Measure E) (basis : OrthonormalBasis (Fin d) ℝ E) (o : E)
    {h : ℝ} (hh : 0 < h) (k l : ℕ)
    (s : Finset (Fin d→ℤ)) (u : Fin d→ℤ)
    (hanc : ∀ z∈s, retainedPhysicalParent (k+l) z=u)
    {L U : ℝ} (hL : 0 < L) (hU : 0 ≤ U)
    (hlow : ∀ z∈s, ENNReal.ofReal L ≤
      μ (retainedPhysicalCell basis o (h*(2:ℝ)^k) (retainedPhysicalParent k z)))
    (hup : μ (retainedPhysicalCell basis o (h*(2:ℝ)^(k+l)) u) ≤ ENNReal.ofReal U) :
    ((s.image (retainedPhysicalParent k)).card:ℝ) ≤ U/L := by
  classical
  let P := s.image (retainedPhysicalParent k)
  let Q := retainedPhysicalCell basis o (h*(2:ℝ)^(k+l)) u
  let h' := h*(2:ℝ)^k
  have hh' : 0 < h' := by dsimp [h']; positivity
  have hmass : (P.card:ℝ≥0∞)*ENNReal.ofReal L ≤ μ Q := by
    apply occupied_count_mul_mass P (retainedPhysicalCell basis o h') Q μ (ENNReal.ofReal L)
      (fun z _ => retainedPhysicalCell_measurable basis o h' z)
      (fun z _ w _ hne => retainedPhysicalCell_disjoint basis o hh' hne)
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact hlow p hp
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      have hsub := retainedPhysicalCell_parent_subset basis o hh' l (retainedPhysicalParent k p)
      rw [retainedPhysicalParent_add,hanc p hp,show h'*(2:ℝ)^l = h*(2:ℝ)^(k+l) by
        dsimp [h']; rw [pow_add,mul_assoc]] at hsub
      exact hsub
  have h' := hmass.trans hup
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h'
  have hreal := (ENNReal.ofReal_le_ofReal_iff hU).mp h'
  exact (le_div_iff₀ hL).mpr hreal

theorem retainedPhysicalParent_ancestor_profile_count {d : ℕ}
    (μ : Measure E) (basis : OrthonormalBasis (Fin d) ℝ E) (o : E)
    (p g a : ℕ) (hag : a≤g) (hgp : g≤p)
    (s : Finset (Fin d→ℤ)) (u : Fin d→ℤ) (m : ℕ→ℝ) (err : ℝ)
    (hanc : ∀ z∈s, retainedPhysicalParent (p-a) z=u)
    (hlow : ∀ z∈s, ENNReal.ofReal ((2:ℝ)^(-m g-err)) ≤
      μ (retainedPhysicalCell basis o ((2:ℝ)^(-(g:ℝ))) (retainedPhysicalParent (p-g) z)))
    (hup : μ (retainedPhysicalCell basis o ((2:ℝ)^(-(a:ℝ))) u) ≤
      ENNReal.ofReal ((2:ℝ)^(-m a+err))) :
    ((s.image (retainedPhysicalParent (p-g))).card:ℝ) ≤
      (2:ℝ)^(m g-m a+2*err) := by
  have hk : (p-g)+(g-a)=p-a := by omega
  have h₁ := retainedPhysical_dyadic_parent_side hgp
  have h₂ := retainedPhysical_dyadic_parent_side (show a≤p by omega)
  have h := retainedPhysicalParent_ancestor_mass_count μ basis o
    (h:=(2:ℝ)^(-(p:ℝ))) (by positivity) (p-g) (g-a) s u
    (fun z hz => by simpa [hk] using hanc z hz)
    (L:=(2:ℝ)^(-m g-err)) (U:=(2:ℝ)^(-m a+err)) (by positivity) (by positivity)
    (by simpa only [h₁] using hlow) (by simpa only [hk,h₂] using hup)
  refine h.trans_eq ?_
  rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

/-- The integer phase-box radius may be chosen explicitly without a
count-dependent extra factor or an integrality assumption. -/
theorem retainedPhysical_box_budget {h τ : ℝ} (hh : 0 < h) (hτ : 0 ≤ τ) (d : ℕ) :
    let k := ⌈h⁻¹*(4*(2*τ))⌉₊
    h⁻¹*(4*(2*τ))≤(k:ℝ) ∧ ((2*k+1)^d:ℝ) ≤ (16*(1+h⁻¹*τ))^d := by
  let k := ⌈h⁻¹*(4*(2*τ))⌉₊
  have hk : (k:ℝ)<h⁻¹*(4*(2*τ))+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨Nat.le_ceil _,?_⟩
  change (2*(k:ℝ)+1)^d ≤ _
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg (inv_nonneg.mpr hh.le) hτ]) d

end
end Falconer
