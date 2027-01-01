import Falconer.UniformZoomMorse
import Falconer.ActualUnweightedLeading

/-! Actual weighted two-cap decomposition over the same compact parameter
family, with a uniform nonstationary floor on all remote supports. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology BigOperators
namespace Falconer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E]

theorem uniform_zoomSegment_morse_angular_split_centered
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
        ∃ γ > (0 : ℝ), ∀ i < N, ∃ (x : P) (e : E) (T : V →ₗᵢ[ℝ] E)
          (B : Set P) (b : P → V) (m : PartialHomeomorph (P × V) (P × V)) (r : ℝ)
          (A : P × V → ℝ) (plus minus : P × E → ℝ),
          x ∈ C ∧ ‖e‖ = 1 ∧ (∀ u, ⟪e,T u⟫_ℝ = 0) ∧
          IsOpen B ∧ x ∈ B ∧ 0 < r ∧ HasCompactSupport (χ i) ∧
          tsupport (χ i) ⊆ ball x (r/2) ∧ ContDiffOn ℝ ∞ b B ∧
          ContDiffOn ℝ ∞ (fun p => fixedFrameZoomScalar Ψ e T (p.1,p.2,b p)) B ∧
      (∀ p ∈ B, 0 < fixedFrameZoomScalar Ψ e T (p.1,p.2,b p)) ∧
      (∀ p ∈ B, p ∈ C → ∀ w, ‖w‖ = 1 →
        (zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ↔
          w = gnomonicChart e T (b p) ∨ w = -gnomonicChart e T (b p))) ∧
          ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
          ContDiff ℝ ∞ plus ∧ ContDiff ℝ ∞ minus ∧ HasCompactSupport plus ∧ HasCompactSupport minus ∧
          (∀ z, minus z = plus (z.1,-z.2)) ∧
          (∀ z, ⟪e,z.2⟫_ℝ ≤ 0 → plus z = 0) ∧
          (∀ z, 0 ≤ ⟪e,z.2⟫_ℝ → minus z = 0) ∧
          (∀ p u, plus (p,gnomonicChart e T u) = A (p,u)) ∧
          (∀ p u, minus (p,-gnomonicChart e T u) = A (p,u)) ∧
          (∀ p ∉ tsupport (χ i), ∀ w, plus (p,w) = 0 ∧ minus (p,w) = 0) ∧
          let D := ball x r ×ˢ ball (0 : V) (3*r)
          let L := tsupport (χ i) ×ˢ closedBall (0 : V) (2*r)
          let shift := fun z : P × V => (z.1,b z.1 + z.2)
          D ⊆ m.target ∧ ContDiffOn ℝ ∞ m.symm D ∧
          (∃ W, IsOpen W ∧ m.symm '' D ⊆ W ∧ ContDiffOn ℝ ∞ m W) ∧
          tsupport A ⊆ shift '' (m.symm '' L) ∧
          (∀ p ∈ ball x r, ∀ v ∈ closedBall (0 : V) r,
            A (shift (m.symm (p,v))) = χ i p) ∧
          (∃ β : ContDiffBump (0: EuclideanSpace ℝ (Fin n)), β.rIn = r ∧ β.rOut = 2*r ∧
            ∀ p ∈ ball x r, ∀ v ∈ ball 0 (3*r),
              A (shift (m.symm (p,v))) = χ i p * β v) ∧
          (∀ z ∈ D, (m.symm z).1 = z.1 ∧ z.1 ∈ B ∧
            fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1 + (m.symm z).2) =
              fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1) - (1/2) * ‖z.2‖^2) ∧
          (∀ p ∈ ball x r, m.symm (p,0) = (p,0)) ∧
          (∀ z ∈ closure ((C ×ˢ sphere (0:E) 1) ∩ {z | χ i z.1 - plus z - minus z ≠ 0}),
            γ ≤ ‖zoomRemoteGradient Ψ z‖) := by
  classical
  dsimp only
  obtain ⟨ε,hε,hεδ,N,χ,hχ,hχb,hχsum,H⟩ := uniform_zoomSegment_morse_partition n
    hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have hC : IsCompact C := isCompact_Icc.prod hK
  have hCends (p : FixedFrameMorseParameter E) (hp : p ∈ C) :
      p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1+p.2.2.1 • p.2.2.2 ∈ R := by
    have ha : |p.1| < ε := by
      have := abs_le.mpr hp.1
      linarith
    exact ⟨abs_lt.mp (ha.trans_le hεδ),(hends p.2 hp.2).1,(hends p.2 hp.2).2⟩
  refine ⟨ε,hε,hεδ,N,χ,hχ,hχb,hχsum,?_⟩
  -- Carry out the finite per-piece construction, then take one common floor.
  have hlocal (i : Fin N) : ∃ γ > (0 : ℝ), ∃ (x : FixedFrameMorseParameter E) (e : E)
      (T : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E) (B : Set (FixedFrameMorseParameter E))
      (b : FixedFrameMorseParameter E → EuclideanSpace ℝ (Fin n))
      (m : PartialHomeomorph (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))
        (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))) (r : ℝ)
      (A : FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n) → ℝ)
      (plus minus : FixedFrameMorseParameter E × E → ℝ),
      x ∈ C ∧ ‖e‖ = 1 ∧ (∀ u, ⟪e,T u⟫_ℝ = 0) ∧
      IsOpen B ∧ x ∈ B ∧ 0 < r ∧ HasCompactSupport (χ i) ∧
      tsupport (χ i) ⊆ ball x (r/2) ∧ ContDiffOn ℝ ∞ b B ∧
      ContDiffOn ℝ ∞ (fun p => fixedFrameZoomScalar Ψ e T (p.1,p.2,b p)) B ∧
      (∀ p ∈ B, 0 < fixedFrameZoomScalar Ψ e T (p.1,p.2,b p)) ∧
      (∀ p ∈ B, p ∈ C → ∀ w, ‖w‖ = 1 →
        (zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ↔
          w = gnomonicChart e T (b p) ∨ w = -gnomonicChart e T (b p))) ∧
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ContDiff ℝ ∞ plus ∧ ContDiff ℝ ∞ minus ∧ HasCompactSupport plus ∧ HasCompactSupport minus ∧
      (∀ z, minus z = plus (z.1,-z.2)) ∧
      (∀ z, ⟪e,z.2⟫_ℝ ≤ 0 → plus z = 0) ∧
      (∀ z, 0 ≤ ⟪e,z.2⟫_ℝ → minus z = 0) ∧
      (∀ p u, plus (p,gnomonicChart e T u) = A (p,u)) ∧
      (∀ p u, minus (p,-gnomonicChart e T u) = A (p,u)) ∧
      (∀ p ∉ tsupport (χ i), ∀ w, plus (p,w) = 0 ∧ minus (p,w) = 0) ∧
      let D := ball x r ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (3*r)
      let L := tsupport (χ i) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2*r)
      let shift := fun z : FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n) => (z.1,b z.1 + z.2)
      D ⊆ m.target ∧ ContDiffOn ℝ ∞ m.symm D ∧
          (∃ W, IsOpen W ∧ m.symm '' D ⊆ W ∧ ContDiffOn ℝ ∞ m W) ∧
          tsupport A ⊆ shift '' (m.symm '' L) ∧
      (∀ p ∈ ball x r, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        A (shift (m.symm (p,v))) = χ i p) ∧
          (∃ β : ContDiffBump (0: EuclideanSpace ℝ (Fin n)), β.rIn = r ∧ β.rOut = 2*r ∧
            ∀ p ∈ ball x r, ∀ v ∈ ball 0 (3*r),
              A (shift (m.symm (p,v))) = χ i p * β v) ∧
      (∀ z ∈ D, (m.symm z).1 = z.1 ∧ z.1 ∈ B ∧
        fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1 + (m.symm z).2) =
          fixedFrameZoomScalar Ψ e T (z.1.1,z.1.2,b z.1) - (1/2) * ‖z.2‖^2) ∧
          (∀ p ∈ ball x r, m.symm (p,0) = (p,0)) ∧
      (∀ z ∈ closure ((C ×ˢ sphere (0:E) 1) ∩ {z | χ i z.1 - plus z - minus z ≠ 0}),
        γ ≤ ‖zoomRemoteGradient Ψ z‖) := by
    obtain ⟨x,e,T,B,b,m,r,hx,he,ho,hB,hxB,hr,hcs,hcss,hb,hval,hpos,hcrit,hbase,hsec,hD,hm,hW,hL,hLC,hphase⟩ := H i i.isLt
    obtain ⟨β,A,plus,minus,hβin,hβout,hA,hAs,hAss,hplus,hminus,hps,hms,href,hp0,hm0,hpc,hmc,hplateau,hfactor,hp,hmi,hns0⟩ :=
      actual_morse_two_angular_cutoffs_factor e T he ho x hr m (χ i) (hχ i) hcs hcss hD hm hW
        hB b hb (fun z hz => ⟨(hphase z hz).1,(hphase z hz).2.1⟩) hsec hbase
    have hnonsupp (p : FixedFrameMorseParameter E) (h : p ∉ tsupport (χ i)) (w : E) :
        plus (p,w) = 0 ∧ minus (p,w) = 0 := hns0 (p,w) h
    let L := C ∩ tsupport (χ i)
    have hLc : IsCompact L := hC.inter_right isClosed_closure
    have hpart (p : FixedFrameMorseParameter E) (hp : p ∈ L) : p ∈ ball x r :=
      ball_subset_ball (by linarith) (hcss hp.2)
    have hpartB (p : FixedFrameMorseParameter E) (hp : p ∈ L) : p ∈ B :=
      (hphase (p,0) ⟨hpart p hp,mem_ball_self (by positivity)⟩).2.1
    obtain ⟨γ,hγ,hγL⟩ := weighted_zoomRemote_gradient_floor hδ hO hR hcR hΨ hflat hSphere hLc
      (fun p hp => hCends p hp.1) e T b (fun p hp w hw => hcrit p (hpartB p hp) hp.1 w hw)
      (χ i) plus minus (fun p hp' => hp p (hpart p hp')) (fun p hp' => hmi p (hpart p hp'))
    have hQzero (p : FixedFrameMorseParameter E) (hp : p ∈ ball x r) :
        m.symm (p,0) = (p,0) := by
      let D := ball x r ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (3*r)
      let j : FixedFrameMorseParameter E → FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n) := fun q => (q,0)
      have hj : Continuous j := continuous_id.prodMk continuous_const
      let S := j ⁻¹' m.source ∩ ball x r
      have hSo : IsOpen S := (m.open_source.preimage hj).inter isOpen_ball
      have hxb : x ∈ ball x r := mem_ball_self hr
      have hxs : x ∈ S := by
        have hh := m.map_target (hD (show (x,(0:EuclideanSpace ℝ (Fin n))) ∈ D from
          ⟨hxb,mem_ball_self (by positivity)⟩))
        rw [hbase] at hh
        exact ⟨hh,hxb⟩
      have hEq : EqOn (m.symm ∘ j) j S := by
        intro q hq
        change m.symm (q,0) = (q,0)
        exact (congrArg m.symm (hsec q).symm).trans (m.left_inv hq.1)
      have hjD : MapsTo j (ball x r) D := fun q hq => ⟨hq,mem_ball_self (by positivity)⟩
      have hjc : ContinuousOn (m.symm ∘ j) (ball x r) := hm.continuousOn.comp hj.continuousOn hjD
      have hcl : closure S ∩ ball x r ⊆ S := by
        intro q hq
        have he := hEq.of_subset_closure (hjc.mono inter_subset_right)
          (hj.continuousOn) (fun y hy => ⟨subset_closure hy,hy.2⟩) inter_subset_left hq
        have hh := m.map_target (hD (hjD hq.2))
        change m.symm (j q) = j q at he
        rw [he] at hh
        exact ⟨hh,hq.2⟩
      exact hEq ((convex_ball x r).isPreconnected.subset_of_closure_inter_subset
        hSo ⟨x,hxb,hxs⟩ hcl hp)
    refine ⟨γ,hγ,x,e,T,B,b,m,r,A,plus,minus,hx,he,ho,hB,hxB,hr,hcs,hcss,hb,hval,hpos,hcrit,hA,hAs,
      hplus,hminus,hps,hms,href,hp0,hm0,hpc,hmc,hnonsupp,hD,hm,hW,hAss,hplateau,⟨β,hβin,hβout,hfactor⟩,hphase,hQzero,?_⟩
    intro z hz
    apply hγL z
    apply closure_mono _ hz
    rintro ⟨p,w⟩ ⟨⟨hpC,hw⟩,hn⟩
    have hpχ : p ∈ tsupport (χ i) := by
      by_contra hnot
      have hc0 : χ i p = 0 := by
        by_contra hne
        exact hnot (subset_closure hne)
      have hn0 := hnonsupp p hnot w
      exact hn (by simpa [hc0,hn0.1,hn0.2])
    exact ⟨⟨⟨hpC,hpχ⟩,hw⟩,hn⟩
  choose γ hγ hdata using hlocal
  obtain ⟨γ₀,hγ₀,hmin⟩ := finite_positive_threshold (Finset.univ : Finset (Fin N)) γ (fun i _ => hγ i)
  refine ⟨γ₀,hγ₀,fun i hi => ?_⟩
  obtain ⟨x,e,T,B,b,m,r,A,plus,minus,hx,he,ho,hB,hxB,hr,hcs,hcss,hb,hval,hpos,hcrit,hA,hAs,
    hplus,hminus,hps,hms,href,hp0,hm0,hpc,hmc,hnonsupp,hD,hm,hW,hAss,hplateau,hfactor,hphase,hQzero,hfloor⟩ := hdata ⟨i,hi⟩
  exact ⟨x,e,T,B,b,m,r,A,plus,minus,hx,he,ho,hB,hxB,hr,hcs,hcss,hb,hval,hpos,hcrit,hA,hAs,
    hplus,hminus,hps,hms,href,hp0,hm0,hpc,hmc,hnonsupp,hD,hm,hW,hAss,hplateau,hfactor,hphase,hQzero,
    fun z hz => (hmin ⟨i,hi⟩ (Finset.mem_univ _)).trans (hfloor z hz)⟩

end Falconer
