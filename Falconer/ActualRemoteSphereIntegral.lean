import Falconer.ActualRemotePartition
import Falconer.GnomonicMeasure
import Falconer.ActualRemoteDecay

/-! Actual finite remote sphere integration, with the true gnomonic
density and strict coordinate support. No oscillation is needed for
the transport identity, so the zero-frequency case is included. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section

variable {P E V : Type} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def remoteDensity (d : ℕ) (u : E) : ℝ :=
  (Real.sqrt (1+‖u‖^2))⁻¹ ^ d

/-- Exact integration for a single remote localized piece, supported on a
small chart ball. There is no Jacobian or flat surface-measure approximation. -/
theorem actualRemoteSphere_piece_integral
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1)
    (ho : ∀ u, ⟪e,T u⟫_ℝ = 0)
    (hd : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    {r : ℝ} (g : sphere (0:V) 1 → ℂ)
    (hs : ∀ w, g w ≠ 0 → ∃ u ∈ ball (0:E) r,
      gnomonicChart e T u = (w:V)) :
    (∫ w : sphere (0:V) 1, g w ∂(volume : Measure V).toSphere) =
      ∫ u : E, remoteDensity (Module.finrank ℝ V) u •
        g (gnomonicSphereChart e T he ho u) := by
  obtain ⟨L,hL⟩ := exists_axialCoordinates e T he ho hd
  let chart := gnomonicSphereChart e T he ho
  have hzero (w : sphere (0:V) 1) (hw : w ∉ chart '' ball (0:E) r) : g w = 0 := by
    by_contra h
    obtain ⟨u,hu,heq⟩ := hs w h
    exact hw ⟨u,hu,Subtype.ext heq⟩
  have hz (u : E) (hu : u ∉ ball (0:E) r) : remoteDensity (Module.finrank ℝ V) u •
      g (chart u) = 0 := by
    suffices g (chart u) = 0 by rw [this,smul_zero]
    apply hzero
    rintro ⟨v,hv,heq⟩
    exact hu ((gnomonicChart_injective e T he ho (congrArg Subtype.val heq)) ▸ hv)
  have h := integral_gnomonicSphereChart_image e T he ho L hL
    (isOpen_ball.measurableSet : MeasurableSet (ball (0:E) r)) g
  change (∫ w in chart '' ball (0:E) r, g w ∂(volume : Measure V).toSphere) =
    ∫ u in ball (0:E) r, remoteDensity (Module.finrank ℝ V) u • g (chart u) at h
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz] at h

/-- A localized weighted symbol is supported strictly inside its own chart,
including the case when the matching parameter is outside the frame's ball. -/
theorem actualRemoteSphere_piece_support
    (β : ℕ → P × V → ℝ) (j : ℕ) (p x : P)
    (e : V) (T : E →ₗᵢ[ℝ] V) (he : ‖e‖ = 1) (ho : ∀ u, ⟪e,T u⟫_ℝ = 0)
    {r R : ℝ}
    (hs : ∀ z ∈ tsupport (offCapPartitionWeight β j), ‖z.2‖ = 1 →
      z.1 ∈ ball x R ∧ ∃ u ∈ ball (0:E) r, gnomonicChart e T u = z.2)
    (a : sphere (0:V) 1 → ℂ) :
    (∀ w : sphere (0:V) 1, (offCapPartitionWeight β j (p,(w:V)) : ℂ) * a w ≠ 0 →
      p ∈ ball x R ∧ ∃ u ∈ ball (0:E) r, gnomonicChart e T u = (w:V)) := by
  intro w hw
  have hn : offCapPartitionWeight β j (p,(w:V)) ≠ 0 := by
    intro h
    exact hw (by rw [h,Complex.ofReal_zero,zero_mul])
  exact hs _ (subset_closure hn) (by simpa only [mem_sphere,dist_zero_right] using w.2)

/-- Integral of the actual weighted remote symbol is the sum of exact chart
integrals, with the finite telescoping partition chosen independently of
the oscillation frequency. -/
theorem actualRemoteSphere_sum_integral
    {C : Set P} {p : P} (hp : p ∈ C)
    (χ : P → ℝ) (plus minus : P × V → ℝ)
    (a : sphere (0:V) 1 → ℂ) (N : ℕ)
    (β : ℕ → P × V → ℝ)
    (hβ : ∀ j, Measurable (fun w : sphere (0:V) 1 ↦ β j (p,(w:V))))
    (hβB : ∀ j z, β j z ∈ Icc 0 1)
    (hcover : ∀ z ∈ closure ((C ×ˢ sphere (0:V) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0}),
      ∃ j < N, β j z = 1)
    (R : Fin N → ℝ) (x : Fin N → P)
    (e : Fin N → V) (T : Fin N → E →ₗᵢ[ℝ] V)
    (he : ∀ j, ‖e j‖ = 1) (ho : ∀ j u, ⟪e j,T j u⟫_ℝ = 0)
    (hd : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    (hs : ∀ (j : Fin N) z, z ∈ tsupport (offCapPartitionWeight β j) → ‖z.2‖ = 1 →
      z.1 ∈ ball (x j) (R j) ∧ ∃ u ∈ ball (0:E) (R j/3), gnomonicChart (e j) (T j) u = z.2)
    (ha : Integrable (fun w : sphere (0:V) 1 =>
      ((χ p - plus (p,(w:V)) - minus (p,(w:V)) : ℝ) : ℂ) * a w)
      (volume : Measure V).toSphere) :
    let A := fun w : sphere (0:V) 1 =>
      ((χ p - plus (p,(w:V)) - minus (p,(w:V)) : ℝ) : ℂ) * a w
    let chart := fun (j : Fin N) => gnomonicSphereChart (e j) (T j) (he j) (ho j)
    (∫ w : sphere (0:V) 1, A w ∂(volume : Measure V).toSphere) =
      ∑ j : Fin N, ∫ u : E, remoteDensity (Module.finrank ℝ V) u •
        ((offCapPartitionWeight β j (p, (chart j u : V)) : ℂ) * A (chart j u)) := by
  classical
  dsimp only
  let A := fun w : sphere (0:V) 1 =>
    ((χ p - plus (p,(w:V)) - minus (p,(w:V)) : ℝ) : ℂ) * a w
  let chart := fun (j : Fin N) => gnomonicSphereChart (e j) (T j) (he j) (ho j)
  let β' := fun j (w : sphere (0:V) 1) => β j (p,(w:V))
  have hc (w : sphere (0:V) 1) (hw : A w ≠ 0) : ∃ j < N, β' j w = 1 := by
    apply hcover (p,(w:V)) (subset_closure ⟨⟨hp,w.2⟩,?_⟩)
    intro h
    change χ p - plus (p,(w:V)) - minus (p,(w:V)) = 0 at h
    apply hw
    change ((χ p - plus (p,(w:V)) - minus (p,(w:V)) : ℝ) : ℂ) * a w = 0
    rw [h,Complex.ofReal_zero,zero_mul]
  have hi (i : ℕ) (_ : i < N) :
      Integrable (fun w => (offCapPartitionWeight β' i w : ℂ) * A w)
        (volume : Measure V).toSphere := by
    have hm : Measurable (offCapPartitionWeight β' i) :=
      (hβ i).mul ((Finset.range i).measurable_prod
        (fun j _ => measurable_const.sub (hβ j)))
    apply ha.bdd_mul (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable
    refine ⟨1,fun w => ?_⟩
    have hb := offCapPartitionWeight_bounds β' i w (fun j => hβB j (p,(w:V)))
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
  have h := integral_offCapPartition_amplitude (volume : Measure V).toSphere β' A N hc hi
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  have H := actualRemoteSphere_piece_integral (e j) (T j) (he j) (ho j) hd
    (r := R j/3) (fun w => (offCapPartitionWeight β j (p,(w:V)) : ℂ) * A w)
    (fun w hw => (actualRemoteSphere_piece_support β j p (x j) (e j) (T j)
      (he j) (ho j) (hs j) A w hw).2)
  exact H

/-- Specialize the exact integral to the finite cover constructed from the
actual normalized segment's remote gradient floor. The same fixed frames
work for every admissible parameter and every integrable weighted symbol. -/
theorem actual_zoom_remote_sphere_decomposition {M : Type}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [FiniteDimensional ℝ M] [HasContDiffBump M]
    [HasContDiffBump (ZoomRemoteParameter M)]
    [MeasurableSpace M] [BorelSpace M]
    (n : ℕ) [Fact (Module.finrank ℝ M = n+1)]
    {Ψ : ℝ × (M × M) → ℝ} {O R : Set M} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : M, ‖w‖ = 1 → w ∈ O)
    {C : Set (ZoomRemoteParameter M)} (hC : IsCompact C)
    (hends : ∀ p ∈ C, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1 + p.2.2.1 • p.2.2.2 ∈ R)
    (hinv : ∀ p ∈ C, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (p.1,(q₁,x)) = Ψ (p.1,(q₂,x)))
    (χ : ZoomRemoteParameter M → ℝ) (plus minus : ZoomRemoteParameter M × M → ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (hfloor : ∀ z ∈ closure ((C ×ˢ sphere (0:M) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0}),
      γ ≤ ‖zoomRemoteGradient Ψ z‖) :
    let V := EuclideanSpace ℝ (Fin n)
    ∃ (N : ℕ) (x : Fin N → ZoomRemoteParameter M) (e : Fin N → M) (T : Fin N → V →ₗᵢ[ℝ] M)
      (u : Fin N → V) (r : Fin N → ℝ) (β : ℕ → ZoomRemoteParameter M × M → ℝ)
      (he : ∀ j, ‖e j‖ = 1) (ho : ∀ j v, ⟪e j,T j v⟫_ℝ = 0),
      (∀ j, ContDiff ℝ ∞ (β j)) ∧ (∀ j, 0 < r j ∧ ‖u j‖ = 1) ∧
      (∀ j, ∀ q ∈ closedBall (x j) (r j), ∀ v ∈ closedBall (0:V) (r j),
        γ/2 ≤ fderiv ℝ (fun t => fixedFrameZoomScalar Ψ (e j) (T j) (q.1,q.2,t)) v (u j)) ∧
      (∀ j : Fin N, ∀ z ∈ tsupport (offCapPartitionWeight β j), ‖z.2‖ = 1 →
        z.1 ∈ ball (x j) (r j) ∧
        ∃ v ∈ ball (0:V) (r j/3), gnomonicChart (e j) (T j) v = z.2) ∧
      ∀ p ∈ C, ∀ a : sphere (0:M) 1 → ℂ,
        let A := fun w : sphere (0:M) 1 =>
          ((χ p - plus (p,(w:M)) - minus (p,(w:M)) : ℝ) : ℂ) * a w
        let chart := fun (j : Fin N) => gnomonicSphereChart (e j) (T j) (he j) (ho j)
        Integrable A (volume : Measure M).toSphere →
        (∫ w : sphere (0:M) 1, A w ∂(volume : Measure M).toSphere) =
          ∑ j : Fin N, ∫ v : V, remoteDensity (Module.finrank ℝ M) v •
            ((offCapPartitionWeight β j (p,(chart j v : M)) : ℂ) * A (chart j v)) := by
  dsimp only
  obtain ⟨N,center,T,u,r,β,hβ,hβB,hcover,H⟩ := exists_actual_remote_finite_partition n
    hδ hO hR hcR hΨ hflat hSphere hC hends hinv χ plus minus hγ hfloor
  let x := fun j : Fin N => (center j).1.1
  let e := fun j : Fin N => (center j).1.2
  have he (j : Fin N) : ‖e j‖ = 1 := (H j).2.2.1
  have ho (j : Fin N) (t : EuclideanSpace ℝ (Fin n)) : ⟪e j,T j t⟫_ℝ = 0 := (H j).2.2.2.1 t
  refine ⟨N,x,e,T,u,r,β,he,ho,hβ,fun j => ⟨(H j).1,(H j).2.1⟩,
    fun j => (H j).2.2.2.2.2.1,fun j => (H j).2.2.2.2.2.2,?_⟩
  intro p hp a ha
  have hd : Module.finrank ℝ M = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 := by
    simp [Fact.out (p := Module.finrank ℝ M = n+1)]
  exact actualRemoteSphere_sum_integral hp χ plus minus a N β
    (fun j => (hβ j).continuous.measurable.comp
      (measurable_const.prodMk measurable_subtype_coe))
    hβB hcover r x e T he ho hd (fun j => (H j).2.2.2.2.2.2) ha


end
end Falconer
