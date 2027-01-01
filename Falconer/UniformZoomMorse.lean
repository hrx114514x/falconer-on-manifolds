import Falconer.UniformFrameThresholds
import Falconer.FixedFrameMorseWitness
import Falconer.MorseParameterCover

/-! Assemble finite independent angular frames with the genuine exact
parameter-dependent Morse germs on the actual normalized zoom. -/
open Set Metric
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A uniform zoom threshold supplies positive stationary Morse collars at
all compact segment parameters, with the actual full angular critical set.
There is no supplied pointwise Hessian or open parameter collar premise. -/
theorem uniform_zoomSegment_morse_local
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    [HasContDiffBump (FixedFrameMorseParameter E)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ R,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1 + p.2.1 • p.2.2 ∈ R)
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    let V := EuclideanSpace ℝ (Fin n)
    ∃ (S : Finset (sphere (0 : E) 1))
      (T : sphere (0 : E) 1 → V →ₗᵢ[ℝ] E)
      (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧
      (∀ q ∈ S, ∀ u, ⟪q.1,T q u⟫_ℝ = 0) ∧
      ∀ a, |a| < ε → ∀ p ∈ K, ∃ q ∈ S,
        ∃ (B : Set (FixedFrameMorseParameter E)) (c : FixedFrameMorseParameter E → V)
          (m : PartialHomeomorph (FixedFrameMorseParameter E × V) (FixedFrameMorseParameter E × V))
          (r : ℝ),
          IsOpen B ∧ (a,p) ∈ B ∧ 0 < r ∧ ContDiffOn ℝ ∞ c B ∧
          ContDiffOn ℝ ∞ (fun x => fixedFrameZoomScalar Ψ q.1 (T q) (x.1,x.2,c x)) B ∧
          (∀ x ∈ B, 0 < fixedFrameZoomScalar Ψ q.1 (T q) (x.1,x.2,c x)) ∧
          (∀ w, ‖w‖ = 1 → zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w ≤
            fixedFrameZoomScalar Ψ q.1 (T q) (a,p,c (a,p))) ∧
          (∀ w, ‖w‖ = 1 → (zoomAngularGradient Ψ a ((w,p.1),(p.2.1,p.2.2)) = 0 ↔
            w = gnomonicChart q.1 (T q) (c (a,p)) ∨ w = -gnomonicChart q.1 (T q) (c (a,p)))) ∧
          (∀ x ∈ B, |x.1| < ε → x.2 ∈ K → ∀ w, ‖w‖ = 1 →
            (zoomAngularGradient Ψ x.1 ((w,x.2.1),x.2.2) = 0 ↔
              w = gnomonicChart q.1 (T q) (c x) ∨ w = -gnomonicChart q.1 (T q) (c x))) ∧
          let D := ball (a,p) r ×ˢ ball (0 : V) (3*r)
          let L := closedBall (a,p) (r/2) ×ˢ closedBall (0 : V) (2*r)
          m.symm ((a,p),0) = ((a,p),0) ∧ (∀ x, m (x,0) = (x,0)) ∧
          D ⊆ m.target ∧ ContDiffOn ℝ ∞ m.symm D ∧
          (∃ W : Set (FixedFrameMorseParameter E × V), IsOpen W ∧
            m.symm '' D ⊆ W ∧ ContDiffOn ℝ ∞ m W) ∧
          L ⊆ D ∧ IsCompact (m.symm '' L) ∧
          (∀ z ∈ D, (m.symm z).1 = z.1 ∧ z.1 ∈ B ∧
            fixedFrameZoomScalar Ψ q.1 (T q) (z.1.1,z.1.2,c z.1 + (m.symm z).2) =
              fixedFrameZoomScalar Ψ q.1 (T q) (z.1.1,z.1.2,c z.1) - (1/2) * ‖z.2‖^2) := by
  dsimp only
  obtain ⟨η,hη,H⟩ := exists_fixedFrameZoom_positiveMorse_of_closedBall
    (E := E) (V := EuclideanSpace ℝ (Fin n))
  let κ := min η (1/2)
  have hκ : 0 < κ := lt_min hη (by norm_num)
  have hκ₁ : κ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨S,T,r,ρ,b,ε,_,hε,hεδ,hframes,hstationary⟩ :=
    uniform_zoomSegment_fixedFrame_witness n hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit hκ hκ₁
  refine ⟨S,T,ε,hε,hεδ,fun q hq => (hframes q hq).2.2.1,fun a ha p hp => ?_⟩
  obtain ⟨q,hq,_,u,hu,hpos,hzero,hH,hclass,hmax⟩ := hstationary a ha p hp
  have hn : ‖q.1‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using q.2
  have haI : a ∈ Ioo (-δ) δ := abs_lt.mp (ha.trans_le hεδ)
  have hdom : MapsTo (fixedFrameMorseInput q.1 (T q))
      ({(a,p)} ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r q))
      (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) := by
    rintro ⟨x,v⟩ ⟨hx,_⟩
    have he : x = (a,p) := hx
    subst x
    exact ⟨haI,hSphere _ (norm_gnomonicChart q.1 (T q) hn (hframes q hq).2.2.1 v),
      (hends p hp).1,(hends p hp).2⟩
  obtain ⟨B,c,m,l,hB,hpB,hl,hc0,hc,hval,hroot,hrest⟩ :=
    H hδ hO hR hcR hΨ hflat q.1 (T q) hu hdom hzero hpos
      (fun v hv => (hH v hv).trans_le (min_le_left _ _))
  refine ⟨q,hq,B,c,m,l,hB,hpB,hl,hc,hval,fun x hx => (hroot x hx).2.1,?_,?_,?_,?_⟩
  · simpa only [hc0] using hmax
  · simpa only [hc0] using hclass
  · intro x hx hxa hxK w hw
    obtain ⟨j,hj,_,v,_,hjpos,hjzero,_,hjclass,_⟩ := hstationary x.1 hxa x.2 hxK
    have hn' : ‖j.1‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using j.2
    let y := gnomonicChart q.1 (T q) (c x)
    let y' := gnomonicChart j.1 (T j) v
    let f := zoomSegmentAngular Ψ x.1 x.2.1 x.2.2.1 x.2.2.2
    let G := fun z : E => zoomAngularGradient Ψ x.1 ((z,x.2.1),x.2.2)
    have hy : ‖y‖ = 1 := norm_gnomonicChart q.1 (T q) hn (hframes q hq).2.2.1 _
    have hy' : ‖y'‖ = 1 := norm_gnomonicChart j.1 (T j) hn' (hframes j hj).2.2.1 _
    have hxI : x.1 ∈ Ioo (-δ) δ := abs_lt.mp (hxa.trans_le hεδ)
    obtain ⟨hDom,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
    have hd : DifferentiableAt ℝ f y := by
      have hc' : ContDiff ℝ ∞ (fun u : E => (x.1,((u,x.2.1),x.2.2))) :=
        contDiff_const.prodMk ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
      exact ((hZ.contDiffAt ((isOpen_Ioo.prod hDom).mem_nhds
        ⟨hxI,hSphere y hy,(hends x.2 hxK).1,(hends x.2 hxK).2⟩)).comp y
        hc'.contDiffAt).differentiableAt (by simp)
    have ht := zoomAngularGradient_tangent hδ hO hR hcR hΨ hflat (hinv x.1 hxI) hxI
      (hSphere y hy) (hends x.2 hxK).1 (hends x.2 hxK).2
    have hstat := ((hroot x hx).2.2 (c x) (hroot x hx).1).2 rfl
    have hGy : G y = 0 := (zoomAngularGradient_eq_zero_iff_gnomonic_stationary Ψ
      x.1 x.2.2.1 x.2.1 x.2.2.2 q.1 (T q) hn (hframes q hq).2.2.1
      (hframes q hq).2.2.2 (c x) hd ht).2 hstat
    have hodd' (z : E) (hz : ‖z‖ = 1) : f (-z) = -f z := by
      have hzO := hSphere z hz
      have hnzO := hSphere (-z) (by simpa only [norm_neg] using hz)
      apply zoomSegmentPhase_neg_pole hO hR hΨ (hodd x.1 hxI z hzO hnzO) hxI hzO hnzO
      intro t ht'
      have hc' := hcR (hends x.2 hxK).1 (hends x.2 hxK).2
        (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel 1 t)
      rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul] at hc'
      simpa only [mul_smul] using hc'
    have heq : y = y' := positive_critical_roots_agree hy' hy hodd' hjclass hGy hjpos (hroot x hx).2.1
    change G w = 0 ↔ w = y ∨ w = -y
    rw [heq]
    exact hjclass w hw
  · obtain ⟨h0,hsec,hD,hinv',hW,hL,hC,hphase⟩ := hrest
    exact ⟨h0,hsec,hD,hinv',hW,hL,hC,fun z hz =>
      ⟨(hphase z hz).1,(hphase z hz).2.1,(hphase z hz).2.2.2⟩⟩

/-- Each nonzero parameter weight lives in a genuine compactly contained
Morse collar for this same zoomed phase. The finite partition sums to one
on the whole compact signed-zoom/segment set, including collision. -/
theorem uniform_zoomSegment_morse_partition
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    [HasContDiffBump (FixedFrameMorseParameter E)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ R,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1 + p.2.1 • p.2.2 ∈ R)
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    let V := EuclideanSpace ℝ (Fin n)
    let P := FixedFrameMorseParameter E
    ∃ ε > (0 : ℝ), ε ≤ δ ∧
      let C := Icc (-(ε/2)) (ε/2) ×ˢ K
      ∃ (N : ℕ) (χ : ℕ → P → ℝ),
        (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i x, χ i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ C, ∑ i ∈ Finset.range N, χ i x = 1) ∧
        ∀ i < N, ∃ (x : P) (e : E) (T : V →ₗᵢ[ℝ] E)
          (B : Set P) (c : P → V) (m : PartialHomeomorph (P × V) (P × V)) (r : ℝ),
          x ∈ C ∧ ‖e‖ = 1 ∧ (∀ u, ⟪e,T u⟫_ℝ = 0) ∧
          IsOpen B ∧ x ∈ B ∧ 0 < r ∧ HasCompactSupport (χ i) ∧
          tsupport (χ i) ⊆ ball x (r/2) ∧ ContDiffOn ℝ ∞ c B ∧
          ContDiffOn ℝ ∞ (fun p => fixedFrameZoomScalar Ψ e T (p.1,p.2,c p)) B ∧
          (∀ p ∈ B, 0 < fixedFrameZoomScalar Ψ e T (p.1,p.2,c p)) ∧
          (∀ p ∈ B, p ∈ C → ∀ w, ‖w‖ = 1 →
            (zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ↔
              w = gnomonicChart e T (c p) ∨ w = -gnomonicChart e T (c p))) ∧
          let D := ball x r ×ˢ ball (0 : V) (3*r)
          let L := closedBall x (r/2) ×ˢ closedBall (0 : V) (2*r)
          m.symm (x,0) = (x,0) ∧ (∀ p, m (p,0) = (p,0)) ∧
          D ⊆ m.target ∧ ContDiffOn ℝ ∞ m.symm D ∧
          (∃ W : Set (P × V), IsOpen W ∧ m.symm '' D ⊆ W ∧ ContDiffOn ℝ ∞ m W) ∧
          L ⊆ D ∧ IsCompact (m.symm '' L) ∧
          (∀ z ∈ D, (m.symm z).1 = z.1 ∧ z.1 ∈ B ∧
            fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,c z.1 + (m.symm z).2) =
              fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,c z.1) - (1/2) * ‖z.2‖^2) := by
  classical
  dsimp only
  obtain ⟨S,T,ε,hε,hεδ,hframes,H⟩ := uniform_zoomSegment_morse_local n hδ hO hR hcR
    hΨ hflat hSphere hinv hodd hK hends hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have hC : IsCompact C := isCompact_Icc.prod hK
  have hsmall (p : C) : |p.1.1| < ε := by
    have := abs_le.mpr p.2.1
    linarith
  choose q hq B c m r hB hx hr hc hval hpos hmax hclass hlocal hdata using
    fun p : C => H p.1.1 (hsmall p) p.1.2 p.2.2
  obtain ⟨N,χ,hχ,hχb,hχs,hχsum⟩ := exists_morse_parameter_partition hC
    (fun p => r p/2) (fun p => half_pos (hr p))
  refine ⟨ε,hε,hεδ,N,χ,hχ,hχb,hχsum,fun i hi => ?_⟩
  obtain ⟨p,hcpt,hsupp⟩ := hχs i hi
  have hn : ‖(q p).1‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using (q p).2
  obtain ⟨h0,hsec,hD,hm,hW,hL,hLC,hphase⟩ := hdata p
  refine ⟨p.1,(q p).1,T (q p),B p,c p,m p,r p,p.2,hn,hframes _ (hq p),hB p,hx p,
    hr p,hcpt,hsupp,hc p,hval p,hpos p,?_,h0,hsec,hD,hm,hW,hL,hLC,hphase⟩
  intro x hx' hxC w hw
  exact hlocal p x hx' (hsmall ⟨x,hxC⟩) hxC.2 w hw

end Falconer
