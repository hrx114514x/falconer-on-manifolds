import Falconer.ActualRescaledShellCoefficient
import Falconer.ActualWordProductBudget
import Falconer.JointDistanceInverse
import Falconer.GnomonicMeasure
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The translated frozen word acts on the original fixed-frame angular
coordinate. Its coefficient, cap selector and inverse distance power
are a single smooth geometrical factor; the two endpoint symbols are
not included in the spatial Fourier transform. -/
open Set Metric MeasureTheory
open scoped ContDiff BigOperators PowerSeries InnerProductSpace
namespace Falconer
noncomputable section

section Translation
variable {I V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem directionalWord_const_translate (axis : I → V) (w : List I)
    (a : V → ℂ) (b z : V) :
    directionalWord (fun i _ => axis i) w (fun y => a (b+y)) z =
      directionalWord (fun i _ => axis i) w a (b+z) := by
  induction w generalizing z with
  | nil => rfl
  | cons i w ih =>
    have he : directionalWord (fun i _ => axis i) w (fun y => a (b+y)) =
        fun y => directionalWord (fun i _ => axis i) w a (b+y) := funext ih
    simp only [directionalWord]
    rw [he, fderiv_comp_add_left]

theorem ambientWordApply_const_translate (axis : I → V) (S : Finset (FreeMonoid I))
    (g : FreeMonoid I → ℂ) (a : V → ℂ) (b z : V) :
    ambientWordApply axis S (fun w _ => g w) (fun y => a (b+y)) (z-b) =
      ambientWordApply axis S (fun w _ => g w) a z := by
  unfold ambientWordApply
  apply Finset.sum_congr rfl
  intro w hw
  rw [directionalWord_const_translate,show b+(z-b)=z by abel]

/-- Replace the parameter-dependent support by the common finite table
of its exact compact extension. Outside the original support all
coefficients vanish; there is no change of operator. -/
theorem ambientWordApply_replace_support (axis : I → V)
    (L : FrozenWord I) (S : Finset (FreeMonoid I))
    (g : FreeMonoid I → ℂ) (hg : ∀ w, g w = L w)
    (hzero : ∀ w ∉ S, g w = 0) (a : V → ℂ) (z : V) :
    ambientWordApply axis L.support (fun w _ => L w) a z =
      ambientWordApply axis S (fun w _ => g w) a z := by
  classical
  have hsub : L.support ⊆ S := by
    intro w hw
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hw) ((hg w).symm.trans (hzero w hn))
  unfold ambientWordApply
  simp_rw [hg]
  apply Finset.sum_subset hsub
  intro w hw hws
  rw [Finsupp.not_mem_support_iff.mp hws,zero_mul]
end Translation

section Frame
variable {E V : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The exact distance-normalized inverse coefficents of the actual
frame, written on the fixed angular coordinate after shifting by
the moving centre. The finite support is uniform over the collar. -/
theorem actualFrame_fixedAngular_word_family
    (d j : ℕ) (m : PartialHomeomorph ((ℝ × FixedFrameSegment E) × V)
      ((ℝ × FixedFrameSegment E) × V))
    (b : ℝ × FixedFrameSegment E → V) (x : ℝ × FixedFrameSegment E) {r : ℝ} (hr : 0 < r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {U : Set ((ℝ × FixedFrameSegment E) × V)} (hU : IsOpen U)
    (hmU : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ U)
    (hforward : ContDiffOn ℝ ∞ m U)
    {h : ℝ × FixedFrameSegment E → ℝ} (hh : ContDiffOn ℝ ∞ h (ball x r))
    (hpos : ∀ p ∈ ball x r, 0 < h p)
    {D : Set (ℝ × FixedFrameSegment E)} (hDA : D ⊆ ball x r)
    {χ : ℝ × FixedFrameSegment E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ ball x r)
    (hplateau : ∀ p ∈ D, χ p = 1) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun p v => (m.symm (p,v)).2
    let F := fun p u => (m (p,u)).2
    let k := fun p v => actualMorseChartDensity d (fun z => b z.1 + (m.symm z).2) (p,v)
    let a := fun p v i u => ⟪basis i,fderiv ℝ (Q p) (F p u) v⟫_ℝ
    let L := fun p => actualDistanceFrozenSeries basis (a p) (k p ∘ F p) (Q p 0) (h p)
    let u := fun p => actualDistanceLeadingUnit
      (actualDistanceFrozenScalar n 0 (h p) * (k p 0 : ℂ))
    let B := fun p => PowerSeries.coeff (FrozenWord (Fin n)) j
      (ShellInverse.inverse (L p) (frozenWordScalarUnit _ (u p)))
    ∃ S : Finset (FreeMonoid (Fin n)), (∀ w ∈ S, w.length ≤ 2*j) ∧
      ∃ g : FreeMonoid (Fin n) → ℝ × FixedFrameSegment E → ℂ,
        (∀ w, ContDiff ℝ ∞ (g w)) ∧
        (∀ w, tsupport (g w) ⊆ tsupport χ) ∧
        (∀ w ∉ S, g w = 0) ∧
        (∀ p ∈ D, ∀ f₁ f₂ : V → ℂ, ContDiff ℝ ∞ f₁ → ContDiff ℝ ∞ f₂ →
          ∀ z : V,
          ambientWordApply (fun i => basis i) (B p).support (fun w _ => B p w)
            (fun y => f₁ (b p+y)*f₂ (b p+y)) (z-b p) =
          ∑ w ∈ S, g w p * ((endpointWordSplits w.toList).map (fun v =>
            directionalWord (fun i _ => basis i) v.1 f₁ z *
            directionalWord (fun i _ => basis i) v.2 f₂ z)).sum) := by
  dsimp only
  obtain ⟨S,hS,g,hg,hgs,hg0,_,hgD⟩ :=
    actualJointDistanceInverse_compact_extension d m b x hr hb hD hm hpres
      hU hmU hforward hh hpos hDA hχ hχc hsub hplateau j
  refine ⟨S,hS,g,hg,hgs,hg0,?_⟩
  intro p hp f₁ f₂ hf₁ hf₂ z
  rw [ambientWordApply_const_translate (a := fun z => f₁ z * f₂ z),
    ambientWordApply_replace_support _ _ S (fun w => g w p) (hgD p hp)
      (fun w hw => congrFun (hg0 w hw) p)]
  exact ambientWordApply_endpoint_product _ _ _ _ _ hf₁ hf₂ z

end Frame

section AngularMeasure
variable {E V P : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The fixed gnomonic surface density can be absorbed into the cap
selector, retaining smoothness. This is not a frozen Hessian or a
flat-volume replacement. -/
theorem fixedAngularDensity_cap_smooth
    (d : ℕ) (A : P × V → ℝ) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun z : P × V =>
      (Real.sqrt (1+‖z.2‖^2))⁻¹ ^ d * A z) := by
  have hq : ContDiff ℝ ∞ (fun z : P × V => 1+‖z.2‖^2) :=
    contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hs := hq.sqrt (fun z => by positivity)
  exact ((hs.inv (fun z => (Real.sqrt_pos.2 (by positivity)).ne')).pow d).mul hA

/-- Exact positive sphere selector integration over the unshifted,
fixed angular coordinate, with the sphere surface density included.
No compact support or regularity of the endpoint symbols is needed
for the measure change itself. -/
theorem positiveFrame_fixedAngular_integral
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (plus : E → ℝ) (A : V → ℝ)
    (hplus0 : ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus w = 0)
    (hplus : ∀ z, plus (gnomonicChart e T z) = A z)
    (f : sphere (0:E) 1 → ℂ) :
    (∫ w : sphere (0:E) 1, (plus (w:E) : ℂ)*f w ∂(volume : Measure E).toSphere) =
      ∫ z : V, ((((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ E)*A z:ℝ):ℂ) *
        f (gnomonicSphereChart e T he ho z) := by
  obtain ⟨L,hL⟩ := exists_axialCoordinates e T he ho hd
  let chart := gnomonicSphereChart e T he ho
  let g : sphere (0:E) 1 → ℂ := fun w => (plus (w:E):ℂ)*f w
  have hzero : ∀ w ∉ chart '' (univ : Set V), g w = 0 := by
    intro w hw
    rw [image_univ,range_gnomonicSphereChart e T he ho L hL] at hw
    change (plus (w:E):ℂ)*f w = 0
    rw [show plus (w:E) = 0 from hplus0 _ (le_of_not_gt hw)]
    simp [g]
  have H := integral_gnomonicSphereChart_image e T he ho L hL
    (MeasurableSet.univ : MeasurableSet (univ : Set V)) g
  change (∫ w in chart '' univ, g w ∂(volume : Measure E).toSphere) = _ at H
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero] at H
  have hp (z : V) : plus (gnomonicSphereChart e T he ho z : E) = A z := hplus z
  simpa only [setIntegral_univ,g,chart,hp,Complex.real_smul,Complex.ofReal_mul,mul_assoc] using H
end AngularMeasure

section PairCoordinates
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Use the actual Hilbert product for the spatial Fourier coordinate,
not the max-norm product of normed spaces. -/
abbrev ShellPairSpace (E : Type) := WithLp 2 (E × E)

theorem shellPairSpace_finiteDimensional [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (ShellPairSpace E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toLinearEquiv.finiteDimensional

theorem shellPairSpace_finrank [FiniteDimensional ℝ E] :
    Module.finrank ℝ (ShellPairSpace E) = 2*Module.finrank ℝ E := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ E E).toLinearEquiv.finrank_eq,
    Module.finrank_prod,two_mul]

def shellEmbedLeft (u : E) : ShellPairSpace E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm (u,0)

def shellEmbedRight (v : E) : ShellPairSpace E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm (0,v)

theorem shellEmbedLeft_smooth : ContDiff ℝ ∞ (shellEmbedLeft : E → ShellPairSpace E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)

theorem shellEmbedRight_smooth : ContDiff ℝ ∞ (shellEmbedRight : E → ShellPairSpace E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.contDiff.comp
    (contDiff_const.prodMk contDiff_id)

def shellPairInput (p : ℝ × ℝ × E × E) (z : ShellPairSpace E) :
    RescaledShellInput E :=
  (p.1,p.2.1,p.2.2.1,p.2.2.2,
    WithLp.prodContinuousLinearEquiv 2 ℝ E E z)

theorem shellPairInput_embedding (p : ℝ × ℝ × E × E) (u v : E) :
    shellPairInput p (shellEmbedLeft u + shellEmbedRight v) =
      (p.1,p.2.1,p.2.2.1,p.2.2.2,u,v) := by
  unfold shellPairInput shellEmbedLeft shellEmbedRight
  rw [map_add,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  simp

theorem shellPairInput_smooth :
    ContDiff ℝ ∞ (Function.uncurry (shellPairInput : ℝ × ℝ × E × E → ShellPairSpace E → _)) := by
  unfold Function.uncurry shellPairInput
  exact (contDiff_fst.fst).prodMk ((contDiff_fst.snd.fst).prodMk
    ((contDiff_fst.snd.snd.fst).prodMk ((contDiff_fst.snd.snd.snd).prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).contDiff.comp contDiff_snd))))

theorem shellEmbedLeft_measurable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)] :
    Measurable (shellEmbedLeft : E → ShellPairSpace E) := shellEmbedLeft_smooth.continuous.measurable

theorem shellEmbedRight_measurable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (ShellPairSpace E)] [BorelSpace (ShellPairSpace E)] :
    Measurable (shellEmbedRight : E → ShellPairSpace E) := shellEmbedRight_smooth.continuous.measurable
end PairCoordinates

section Geometry
variable {E V P W : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- A compact collar coefficient for a frozen word at a fixed angular
coordinate. The chart selector includes its parameter partition
weight already; a separate collar cutoff is one on the active
parameters and merely extends the spatial coefficient smoothly. -/
theorem actualShell_word_geometric_separation
    {U K : Set (P × W)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (rescale : P × W → RescaledShellInput E)
    (hrescale : ContDiffOn ℝ ∞ rescale U)
    (hsep : ∀ z ∈ U, shellLocalDiff (rescale z) ≠ 0)
    (h : ℝ × FixedFrameSegment E → ℝ)
    {H : Set (ℝ × FixedFrameSegment E)} (hh : ContDiffOn ℝ ∞ h H)
    (hmap : ∀ z ∈ U, shellRescaledFrame (rescale z) ∈ H)
    (hpos : ∀ z ∈ U, 0 < h (shellRescaledFrame (rescale z)))
    (angle : P → V) (hangle : ContDiff ℝ ∞ angle)
    (A : (ℝ × FixedFrameSegment E) × V → ℝ) (hA : ContDiff ℝ ∞ A)
    (g : ℝ × FixedFrameSegment E → ℂ) (hg : ContDiff ℝ ∞ g)
    (η : P × W → ℝ) (hη : ContDiff ℝ ∞ η) (hη0 : ∀ z ∈ U \ K, η z = 0)
    (j : ℕ) :
    let geom := fun z : P × W =>
      ((shellDistanceRatio h (rescale z)^(-(j:ℝ)):ℝ):ℂ) *
      ((η z * A (shellRescaledFrame (rescale z),angle z.1):ℝ):ℂ) *
      g (shellRescaledFrame (rescale z))
    ∃ F : P → W → ℂ, ContDiff ℝ ∞ (Function.uncurry F) ∧
      (∀ p x, (p,x) ∈ U → F p x = geom (p,x)) ∧
      (∀ p x, (p,x) ∉ K → F p x = 0) ∧
      Continuous (fun p : P × W => separatedCoefficient (F p.1) p.2) ∧
      (∀ ξ, ContDiff ℝ ∞ (fun p => separatedCoefficient (F p) ξ)) ∧
      (∀ p x y, (p,x+y) ∈ U →
        geom (p,x+y) =
          ∫ ξ, separatedCoefficient (F p) ξ * (endpointChar ξ x * endpointChar ξ y)
            ∂(separationMeasure : Measure W)) ∧
      (∀ L : Set P, IsCompact L → ∃ C ≥ (0:ℝ), ∀ p ∈ L, ∀ ξ : W,
        ‖separatedCoefficient (F p) ξ‖ ≤ C) ∧
      (∀ (I : Type) (axis : I → V) (w : List I) (u : List I × List I),
        u ∈ endpointWordSplits w → ∀ (f₁ f₂ : V → ℂ) p x y,
        (p,x+y) ∈ U → ∀ {scale : ℝ}, 0 < scale →
        geom (p,x+y) * (directionalWord (fun i _ => axis i) u.1 f₁ (angle p) *
          directionalWord (fun i _ => axis i) u.2 f₂ (angle p)) =
          (((scale^w.length:ℝ):ℂ)) * ∫ ξ : W, separatedCoefficient (F p) ξ *
            (endpointChar ξ x * normalizedEndpointWord axis u.1 f₁ scale (angle p)) *
            (endpointChar ξ y * normalizedEndpointWord axis u.2 f₂ scale (angle p))
              ∂(separationMeasure : Measure W)) := by
  dsimp only
  let H' := {p : RescaledShellInput E | shellLocalDiff p ≠ 0 ∧ shellRescaledFrame p ∈ H}
  have hrH : MapsTo rescale U H' := fun z hz => ⟨hsep z hz,hmap z hz⟩
  have hsH' : H' ⊆ {p | shellLocalDiff p ≠ 0} := fun p hp => hp.1
  have hf : ContDiffOn ℝ ∞ (fun z => shellRescaledFrame (rescale z)) U :=
    contDiffOn_shellRescaledFrame.comp hrescale (fun z hz => hsep z hz)
  have hr : ContDiffOn ℝ ∞ (fun z => shellDistanceRatio h (rescale z)) U :=
    (contDiffOn_shellDistanceRatio h hsH' hh (fun p hp => hp.2)).comp hrescale hrH
  have hp : ∀ z ∈ U, 0 < shellDistanceRatio h (rescale z) :=
    fun z hz => mul_pos (norm_pos_iff.mpr (hsep z hz)) (hpos z hz)
  let B : P × W → ℂ := fun z =>
    ((η z * A (shellRescaledFrame (rescale z),angle z.1):ℝ):ℂ) *
      g (shellRescaledFrame (rescale z))
  have hB : ContDiffOn ℝ ∞ B U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hη.contDiffOn.mul (hA.comp_contDiffOn (hf.prodMk (hangle.comp_contDiffOn contDiffOn_fst))))).mul
      (hg.comp_contDiffOn hf)
  obtain ⟨F,hF,hFe,hF0⟩ := exists_shellCompactCoefficient hU hK hKU
    (fun z => shellDistanceRatio h (rescale z)) hr hp B hB
    (fun z hz => by simp [B,hη0 z hz]) (-(j:ℝ))
  have hKV : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hFs : ∀ p x, x ∉ Prod.snd '' K → F p x = 0 :=
    fun p x hx => hF0 p x (fun hz => hx ⟨(p,x),hz,rfl⟩)
  obtain ⟨hsm,hinv⟩ := actualSpatialFourier_normalized_family hKV hF hFs
  obtain ⟨hcon,hbound⟩ := shellCompactCoefficient_uniform_normalized F hKV
    (isCompact_empty : IsCompact (∅ : Set P)) hF hFs
  have he (p : P) (x : W) (hz : (p,x) ∈ U) :
      F p x = ((shellDistanceRatio h (rescale (p,x))^(-(j:ℝ)):ℝ):ℂ) *
      ((η (p,x)*A (shellRescaledFrame (rescale (p,x)),angle p):ℝ):ℂ) *
      g (shellRescaledFrame (rescale (p,x))) := by
    rw [hFe p x hz]
    dsimp [B]
    ring
  refine ⟨F,hF,he,hF0,hcon,hsm,fun p x y hz =>
    (he p (x+y) hz).symm.trans (hinv p x y),
    fun L hL => (shellCompactCoefficient_uniform_normalized F hKV hL hF hFs).2,?_⟩
  intro I axis w v hv f₁ f₂ p x y hxy scale hscale
  rw [← he p (x+y) hxy]
  exact normalizedEndpointWord_spatial_separation hKV hF hFs axis w v hv f₁ f₂ (angle p) p x y hscale
end Geometry
end
end Falconer
