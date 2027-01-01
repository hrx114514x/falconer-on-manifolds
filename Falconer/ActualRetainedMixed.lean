import Falconer.ActualRetainedGeometry
import Falconer.CapMixedDifference
import Falconer.RetainedAdjacency

/-! Compact-uniform mixed difference estimates for the actual phase
covector in a fixed angular coordinate box. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
namespace Falconer

variable {A X F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smoothness on an open collar of the compact product suffices; no global
smooth extension and no derivatives of the spatial measures are needed. -/
theorem compact_mixed_difference_le {f : A × X → F} {U : Set (A × X)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {W : Set A} {S : Set X} (hW : IsCompact W) (hS : IsCompact S)
    (hcW : Convex ℝ W) (hcS : Convex ℝ S) (hdom : W ×ˢ S ⊆ U) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ W, ∀ a₀ ∈ W, ∀ x ∈ S, ∀ y ∈ S,
      ‖(f (a,x)-f (a,y)) - (f (a₀,x)-f (a₀,y))‖ ≤ C * ‖x-y‖ * ‖a-a₀‖ := by
  let J := ContinuousLinearMap.inl ℝ A X
  let K := ContinuousLinearMap.inr ℝ A X
  let L := (ContinuousLinearMap.compL ℝ A (A × X) F).flip J
  let G : A × X → A →L[ℝ] F := fun p => L (fderiv ℝ f p)
  have hG : ContDiffOn ℝ ∞ G U := L.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU (by simp))
  let D := (ContinuousLinearMap.compL ℝ X (A × X) (A →L[ℝ] F)).flip K
  have hD : ContinuousOn (fun p => D (fderiv ℝ G p)) U :=
    D.continuous.comp_continuousOn (hG.continuousOn_fderiv_of_isOpen hU (by simp))
  obtain ⟨M,hM⟩ := (hW.prod hS).exists_bound_of_continuousOn (hD.mono hdom)
  let C := max 0 M
  have hGslice (a : A) (x : X) (h : (a,x) ∈ U) :
      HasFDerivAt (fun v => f (v,x)) (G (a,x)) a := by
    have hi : HasFDerivAt (fun v : A => (v,x)) J a := hasFDerivAt_prodMk_left (𝕜 := ℝ) a x
    exact ((hf.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp a hi
  have hDslice (a : A) (x : X) (h : (a,x) ∈ U) :
      HasFDerivAt (fun v => G (a,v)) (D (fderiv ℝ G (a,x))) x := by
    have hi : HasFDerivAt (fun v : X => (a,v)) K x := hasFDerivAt_prodMk_right (𝕜 := ℝ) a x
    exact ((hG.contDiffAt (hU.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt.comp x hi
  refine ⟨C, le_max_left _ _,fun a ha a₀ ha₀ x hx y hy => ?_⟩
  apply hcW.norm_image_sub_le_of_norm_fderiv_le
    (fun b hb => ((hGslice b x (hdom ⟨hb,hx⟩)).sub (hGslice b y (hdom ⟨hb,hy⟩))).differentiableAt) ?_ ha₀ ha
  intro b hb
  rw [((hGslice b x (hdom ⟨hb,hx⟩)).sub (hGslice b y (hdom ⟨hb,hy⟩))).fderiv]
  apply hcS.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hDslice b z (hdom ⟨hb,hz⟩)).differentiableAt) ?_ hy hx
  intro z hz
  rw [(hDslice b z (hdom ⟨hb,hz⟩)).fderiv]
  exact (hM (b,z) ⟨hb,hz⟩).trans (le_max_right _ _)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The actual angular Riesz covector of the phase, in a fixed smooth
angular chart, has mixed drift proportional to same-parent separation. -/
theorem actualRetained_mixed_cap {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (e : ℝ) (g : A → E) (hg : ContDiff ℝ ∞ g)
    {W : Set A} {S : Set E} (hW : IsCompact W) (hS : IsCompact S)
    (hcW : Convex ℝ W) (hcS : Convex ℝ S)
    (hdom : ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ C ≥ (0 : ℝ), ∀ a : A, a ∈ W → ∀ a₀ : A, a₀ ∈ W → ∀ x : E, x ∈ S → ∀ y : E, y ∈ S →
      ‖(retainedAngular ψ (e,(g a,x)) - retainedAngular ψ (e,(g a,y))) -
        (retainedAngular ψ (e,(g a₀,x)) - retainedAngular ψ (e,(g a₀,y)))‖ ≤
        C * ‖x-y‖ * ‖a-a₀‖ := by
  let M : A × E → ℝ × (E × E) := fun p => (e,(g p.1,p.2))
  have hM : ContDiff ℝ ∞ M := contDiff_const.prodMk ((hg.comp contDiff_fst).prodMk contDiff_snd)
  have hB : ContDiffOn ℝ ∞ (retainedAngular ψ) U :=
    contDiff_snd.comp_contDiffOn (contDiffOn_actualRetainedPair hU hψ)
  exact compact_mixed_difference_le (hU.preimage hM.continuous)
    (hB.comp hM.contDiffOn (fun _ h => h)) hW hS hcW hcS (fun p hp => hdom p.1 hp.1 p.2 hp.2)

/-- The constant is uniform across a compact zoom interval. Scaling back both
spatial coordinates and angular covectors preserves the same-parent bound,
with no division by the zoom parameter (even at zero zoom). -/
theorem actualRetained_mixed_cap_physical {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} {W : Set A} {S : Set E} (hI : IsCompact I) (hW : IsCompact W) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcW : Convex ℝ W) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ C ≥ (0 : ℝ), ∀ e : ℝ, e ∈ I → ∀ a : A, a ∈ W → ∀ a₀ : A, a₀ ∈ W → ∀ x : E, x ∈ S → ∀ y : E, y ∈ S →
      ‖(e • retainedAngular ψ (e,(g a,x)) - e • retainedAngular ψ (e,(g a,y))) -
        (e • retainedAngular ψ (e,(g a₀,x)) - e • retainedAngular ψ (e,(g a₀,y)))‖ ≤
        C * ‖e • x-e • y‖ * ‖a-a₀‖ := by
  let M : (ℝ × A) × E → ℝ × (E × E) := fun p => (p.1.1,(g p.1.2,p.2))
  have hM : ContDiff ℝ ∞ M := (contDiff_fst.comp contDiff_fst).prodMk
    ((hg.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
  have hB : ContDiffOn ℝ ∞ (retainedAngular ψ) U :=
    contDiff_snd.comp_contDiffOn (contDiffOn_actualRetainedPair hU hψ)
  obtain ⟨C,hC,H⟩ := compact_mixed_difference_le (hU.preimage hM.continuous)
    (hB.comp hM.contDiffOn (fun _ h => h)) (hI.prod hW) hS (hcI.prod hcW) hcS
    (fun p hp => hdom p.1.1 hp.1.1 p.1.2 hp.1.2 p.2 hp.2)
  refine ⟨C,hC,fun e he a ha a₀ ha₀ x hx y hy => ?_⟩
  have h := H (e,a) ⟨he,ha⟩ (e,a₀) ⟨he,ha₀⟩ x hx y hy
  change ‖(retainedAngular ψ (e,(g a,x)) - retainedAngular ψ (e,(g a,y))) -
    (retainedAngular ψ (e,(g a₀,x)) - retainedAngular ψ (e,(g a₀,y)))‖ ≤ _ at h
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |e| * (C * ‖x-y‖ * ‖a-a₀‖) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-- Witness drift follows from the actual smooth covector estimate and
same-parent diameter, rather than an independent transfer assumption. -/
theorem actualRetained_same_parent_transfer {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} {W : Set A} {S : Set E} (hI : IsCompact I) (hW : IsCompact W) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcW : Convex ℝ W) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ C ≥ (0 : ℝ), ∀ e ∈ I, ∀ {L P : Type*} (point : L → E) (parent : L → P)
      (hs : ∀ b, point b ∈ S) (w₀ : A) (hw₀ : w₀ ∈ W) (R δ : ℝ)
      (hR : 0 ≤ R) (hδ : 0 ≤ δ)
      (hd : ∀ a b, parent b = parent a → ‖e • point b - e • point a‖ ≤ R),
      let B := fun w b => e • retainedAngular ψ (e,(g w,point b))
      ∀ a b, parent b = parent a → ∀ w ∈ W, ‖w - w₀‖ ≤ δ →
        ‖(B w b - B w a) - (B w₀ b - B w₀ a)‖ ≤ C * R * δ := by
  obtain ⟨C,hC,H⟩ := actualRetained_mixed_cap_physical hU hψ g hg hI hW hS hcI hcW hcS hdom
  refine ⟨C,hC,fun e he L P point parent hs w₀ hw₀ R δ hR hδ hd => ?_⟩
  dsimp only
  intro a b hab w hw hdist
  exact (H e he w hw w₀ hw₀ (point b) (hs b) (point a) (hs a)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hd a b hab) hC) hdist (norm_nonneg _) (mul_nonneg hC hR))

/-- Retained graph degree with the actual physical left angular covector:
the witness hypothesis supplies only the cap and the parallel-test count.
The transfer error C R δ is now obtained from joint smoothness. -/
theorem actualRetained_degree_of_witness
    {L D P Y F : Type*} [DecidableEq L] [DecidableEq D] [DecidableEq P]
    [PseudoMetricSpace Y] [NormedAddCommGroup F] {d : ℕ}
    {ψ : ℝ × (E × E) → ℝ} {e : ℝ} (g : A → E)
    (point₁ : L → E) (point₂ : D → Y) (parent : L → P)
    (cols : Finset (L × D)) (u : L × D)
    (active₁ : L → Prop) (active₂ : D → Prop)
    (φ₂ : Y → ℝ) (B₂ : Y → F) (w₀ : A) (parents : Finset P) (H k : ℕ)
    (grid : D → Fin d → ℤ)
    {τ η W C scale : ℝ} (hC : 0 ≤ C) (hscale : 0 ≤ scale)
    (hwidth : τ + τ + η ≤ W) (hsize : scale * (C * (2 * τ)) ≤ (k : ℝ))
    (hparents : ∀ v ∈ cols, parent v.1 ∈ parents)
    {cap : Set A} {M R δ : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hη : M * R * δ ≤ η)
    (hd : ∀ a b, parent b = parent a → ‖e • point₁ b - e • point₁ a‖ ≤ R)
    (hmix : ∀ w ∈ cap, ∀ a b,
      ‖(e • retainedAngular ψ (e,(g w,point₁ b)) - e • retainedAngular ψ (e,(g w,point₁ a))) -
        (e • retainedAngular ψ (e,(g w₀,point₁ b)) - e • retainedAngular ψ (e,(g w₀,point₁ a)))‖ ≤
      M * ‖e • point₁ b - e • point₁ a‖ * ‖w - w₀‖)
    (hInj : Function.Injective grid)
    (hInv : ∀ b b', dist (point₂ b) (point₂ b') ≤ C *
      dist (φ₂ (point₂ b), B₂ (point₂ b)) (φ₂ (point₂ b'), B₂ (point₂ b')))
    (hgrid : ∀ b b' i, ((|grid b i - grid b' i| : ℤ) : ℝ) ≤
      scale * dist (point₂ b) (point₂ b'))
    (hcount : ∀ a, active₁ a → ∃ w ∈ cap, ‖w - w₀‖ ≤ δ ∧ ∃ allowed : Finset L,
      allowed.card ≤ H ∧ (∀ b, parent b = parent a →
        ‖e • retainedAngular ψ (e,(g w,point₁ b)) - e • retainedAngular ψ (e,(g w,point₁ a))‖ ≤ W →
        b ∈ allowed)) :
    let B := fun w b => e • retainedAngular ψ (e,(g w,point₁ b))
    let φ := fun b => e * ψ (e,(g w₀,point₁ b))
    letI := Classical.propDecidable
    (cols.filter (RetainedAdj active₁ active₂ φ (φ₂ ∘ point₂) (B w₀) (B₂ ∘ point₂) τ u)).card ≤
      (parents.card * H) * (2*k+1)^d := by
  classical
  dsimp only
  apply retainedAdj_degree_le cols u active₁ active₂ _ φ₂ _ w₀ B₂ point₂ parent parents H k grid
    hC hscale hwidth hsize hparents ?_ hInj hInv hgrid
  intro a ha
  obtain ⟨w,hw,hδ,allowed,hcard,htest⟩ := hcount a ha
  refine ⟨w,allowed,hcard,?_,htest⟩
  intro b hb
  exact (hmix w hw a b).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (hd a b hb) hM) hδ (norm_nonneg _) (mul_nonneg hM hR)).trans hη)

/-- The actual smooth left covector yields a uniform constant for all
retained graphs inside the compact product. The only combinatorial input
on that endpoint is a witnessed parallel-test count and parent diameter. -/
theorem actualRetained_degree_uniform {L D P Y Q : Type*}
    [DecidableEq L] [DecidableEq D] [DecidableEq P]
    [PseudoMetricSpace Y] [NormedAddCommGroup Q] {d : ℕ}
    {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} {W : Set A} {S : Set E} (hI : IsCompact I) (hW : IsCompact W) (hS : IsCompact S)
    (hcI : Convex ℝ I) (hcW : Convex ℝ W) (hcS : Convex ℝ S)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U) :
    ∃ M ≥ (0 : ℝ), ∀ e ∈ I, ∀ (point₁ : L → E) (point₂ : D → Y) (parent : L → P)
      (cols : Finset (L × D)) (u : L × D)
      (active₁ : L → Prop) (active₂ : D → Prop)
      (φ₂ : Y → ℝ) (B₂ : Y → Q) (w₀ : A) (parents : Finset P) (H k : ℕ)
      (grid : D → Fin d → ℤ)
      (τ width C scale R δ : ℝ),
      (∀ b, point₁ b ∈ S) → w₀ ∈ W → 0 ≤ C → 0 ≤ scale → 0 ≤ R →
      τ + τ + M * R * δ ≤ width → scale * (C * (2 * τ)) ≤ (k : ℝ) →
      (∀ v ∈ cols, parent v.1 ∈ parents) →
      (∀ a b, parent b = parent a → ‖e • point₁ b - e • point₁ a‖ ≤ R) →
      Function.Injective grid →
      (∀ b b', dist (point₂ b) (point₂ b') ≤ C *
        dist (φ₂ (point₂ b), B₂ (point₂ b)) (φ₂ (point₂ b'), B₂ (point₂ b'))) →
      (∀ b b' i, ((|grid b i - grid b' i| : ℤ) : ℝ) ≤ scale * dist (point₂ b) (point₂ b')) →
      (∀ a, active₁ a → ∃ w ∈ W, ‖w - w₀‖ ≤ δ ∧ ∃ allowed : Finset L,
        allowed.card ≤ H ∧ (∀ b, parent b = parent a →
          ‖e • retainedAngular ψ (e,(g w,point₁ b)) - e • retainedAngular ψ (e,(g w,point₁ a))‖ ≤ width →
          b ∈ allowed)) →
      let B := fun w b => e • retainedAngular ψ (e,(g w,point₁ b))
      let φ := fun b => e * ψ (e,(g w₀,point₁ b))
      letI := Classical.propDecidable
      (cols.filter (RetainedAdj active₁ active₂ φ (φ₂ ∘ point₂) (B w₀) (B₂ ∘ point₂) τ u)).card ≤
        (parents.card * H) * (2*k+1)^d := by
  obtain ⟨M,hM,hmix⟩ := actualRetained_mixed_cap_physical hU hψ g hg hI hW hS hcI hcW hcS hdom
  refine ⟨M,hM,?_⟩
  intro e he point₁ point₂ parent cols u active₁ active₂ φ₂ B₂ w₀ parents H k grid
    τ width C scale R δ hs hw₀ hC hscale hR hwidth hsize hparents hd hInj hInv hgrid hcount
  exact actualRetained_degree_of_witness g point₁ point₂ parent cols u active₁ active₂ φ₂ B₂
    w₀ parents H k grid hC hscale hwidth hsize hparents hM hR le_rfl hd
    (fun w hw a b => hmix e he w hw w₀ hw₀ (point₁ b) (hs b) (point₁ a) (hs a))
    hInj hInv hgrid hcount

/-- Both endpoint phase maps are actual physical scalar-angular pairs.
The right inverse bound is now derived uniformly from the flat limit. -/
theorem actualRetained_degree_both_actual {L D P : Type*}
    [DecidableEq L] [DecidableEq D] [DecidableEq P] {d : ℕ}
    {ψ : ℝ × (E × E) → ℝ}
    {U : Set (ℝ × (E × E))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hflat : ∀ p : E × E, (0,p) ∈ U → ψ (0,p) = ⟪p.2,radialNormalize p.1⟫_ℝ)
    (g : A → E) (hg : ContDiff ℝ ∞ g)
    {I : Set ℝ} {W : Set A} {S T Q : Set E} (hI : IsCompact I) (hW : IsCompact W)
    (hS : IsCompact S) (hT : IsCompact T) (hQ : IsCompact Q)
    (hcI : Convex ℝ I) (hcW : Convex ℝ W) (hcS : Convex ℝ S) (hcT : Convex ℝ T)
    (hdom : ∀ e ∈ I, ∀ a ∈ W, ∀ x ∈ S, (e,(g a,x)) ∈ U)
    (hu : ∀ q ∈ Q, ‖q‖ = 1) {r : ℝ} (hr : 0 < r)
    (hcollar : Icc (-r) r ×ˢ (Q ×ˢ T) ⊆ U) :
    ∃ M ≥ (0 : ℝ), ∃ ε > (0 : ℝ), ∀ e ∈ I, 0 < e → |e| < ε →
      ∀ q ∈ Q, ∀ (point₁ : L → E) (point₂ : D → E) (parent : L → P)
      (cols : Finset (L × D)) (u : L × D)
      (active₁ : L → Prop) (active₂ : D → Prop)
      (w₀ : A) (parents : Finset P) (H k : ℕ) (grid : D → Fin d → ℤ)
      (τ width scale R δ : ℝ),
      (∀ b, point₁ b ∈ S) → (∀ b, point₂ b ∈ T) → w₀ ∈ W → 0 ≤ scale → 0 ≤ R →
      τ + τ + M * R * δ ≤ width → scale * (4 * (2 * τ)) ≤ (k : ℝ) →
      (∀ v ∈ cols, parent v.1 ∈ parents) →
      (∀ a b, parent b = parent a → ‖e • point₁ b - e • point₁ a‖ ≤ R) →
      Function.Injective grid →
      (∀ b b' i, ((|grid b i - grid b' i| : ℤ) : ℝ) ≤ scale * dist (e • point₂ b) (e • point₂ b')) →
      (∀ a, active₁ a → ∃ w ∈ W, ‖w - w₀‖ ≤ δ ∧ ∃ allowed : Finset L,
        allowed.card ≤ H ∧ (∀ b, parent b = parent a →
          ‖e • retainedAngular ψ (e,(g w,point₁ b)) - e • retainedAngular ψ (e,(g w,point₁ a))‖ ≤ width →
          b ∈ allowed)) →
      let B := fun w b => e • retainedAngular ψ (e,(g w,point₁ b))
      let φ := fun b => e * ψ (e,(g w₀,point₁ b))
      let B₂ := fun b => e • retainedAngular ψ (e,(q,point₂ b))
      let φ₂ := fun b => e * ψ (e,(q,point₂ b))
      letI := Classical.propDecidable
      (cols.filter (RetainedAdj active₁ active₂ φ φ₂ (B w₀) B₂ τ u)).card ≤
        (parents.card * H) * (2*k+1)^d := by
  classical
  obtain ⟨M,hM,Hmix⟩ := actualRetained_degree_uniform (L := L) (D := D) (P := P) (Y := E) (Q := E)
    (d := d) hU hψ g hg hI hW hS hcI hcW hcS hdom
  obtain ⟨ε,hε,Hinv⟩ := actualRetainedPair_inverse_on_parent hU hψ hflat hQ hT hcT hu hr hcollar
  refine ⟨M,hM,ε,hε,?_⟩
  intro e he hep heε q hq point₁ point₂ parent cols u active₁ active₂ w₀ parents H k grid
    τ width scale R δ hs ht hw₀ hscale hR hwidth hsize hparents hd hInj hgrid hcount
  let φ₂ : E → ℝ := fun z => e * ψ (e,(q,e⁻¹ • z))
  let B₂ : E → E := fun z => e • retainedAngular ψ (e,(q,e⁻¹ • z))
  have hcancel (z : E) : e⁻¹ • (e • z) = z := by
    rw [smul_smul,inv_mul_cancel₀ hep.ne',one_smul]
  have hInv (b b' : D) : dist (e • point₂ b) (e • point₂ b') ≤ 4 *
      dist (φ₂ (e • point₂ b), B₂ (e • point₂ b)) (φ₂ (e • point₂ b'), B₂ (e • point₂ b')) := by
    have hh := actualRetainedPair_physical_inverse (Hinv e heε q hq (point₂ b) (ht b) (point₂ b') (ht b'))
    simpa only [φ₂,B₂,hcancel,actualRetainedPair,Prod.smul_mk,smul_eq_mul] using hh
  have H' := Hmix e he point₁ (fun b => e • point₂ b) parent cols u active₁ active₂ φ₂ B₂
    w₀ parents H k grid τ width 4 scale R δ hs hw₀ (by norm_num) hscale hR hwidth hsize
    hparents hd hInj hInv hgrid hcount
  have hφ : φ₂ ∘ (fun b => e • point₂ b) = (fun b => e * ψ (e,(q,point₂ b))) := by
    funext b
    change e * ψ (e,(q,e⁻¹ • (e • point₂ b))) = _
    rw [hcancel]
  have hB : B₂ ∘ (fun b => e • point₂ b) = (fun b => e • retainedAngular ψ (e,(q,point₂ b))) := by
    funext b
    change e • retainedAngular ψ (e,(q,e⁻¹ • (e • point₂ b))) = _
    rw [hcancel]
  dsimp only at H' ⊢
  refine le_trans ?_ H'
  apply Finset.card_le_card
  intro v hv
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, by rw [hφ,hB]; exact hv.2⟩

end Falconer
