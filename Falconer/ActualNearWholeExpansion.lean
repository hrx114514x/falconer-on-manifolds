import Falconer.ActualNearExpansionAssembly

/-! Actual full-sphere finite stationary expansion in the chord frequency
convention: every retained term is the Gaussian word of the exact
translated inverse chart, and the actual weighted remote term is paid
at the same remainder order. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators Nat
namespace Falconer
noncomputable section

variable {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def actualNearWeightedFiber
    (e : E) (T : V →ₗᵢ[ℝ] E) (m : PartialHomeomorph (P × V) (P × V))
    (b : P → V) (ρ : ℝ) (A : P × V → ℝ) (p : P) (a : E → ℂ) (s : ℝ) :
    V → ℂ := by
  classical
  let g := fun v : V => b p + (m.symm (p,v)).2
  exact fun v => if v ∈ ball (0:V) (3*ρ) then
    (gnomonicMorseDensity (Module.finrank ℝ E) g (fderiv ℝ g) v * A (p,g v)) •
      a (s • gnomonicChart e T (g v)) else 0

noncomputable def actualNearFrameApprox
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (ρ : ℝ) (A : P × V → ℝ) (K : Set P)
    (p : P) (a : E → ℂ) (c freq s : ℝ) : ℂ := by
  classical
  exact if p ∈ K then
    actualNearWordApprox (stdOrthonormalBasis ℝ V) j
      (actualNearWeightedFiber e T m b ρ A p a s) freq (s*c) (s*freq) else 0

variable [CompleteSpace E] [HasContDiffBump E]
    [HasContDiffBump (FixedFrameMorseParameter E)] [MeasurableSpace E] [BorelSpace E]

/-- The two genuine near integrals on one chart, plus zero outside the
parameter support, are approximated uniformly by their respective
signed exact Gaussian words. -/
theorem actualNear_single_frame_power_budget
    (j : ℕ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (ho : ∀ v, ⟪e,T v⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x : P) {ρ : ℝ} (hρ : 0 < ρ)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x ρ)
    (hb : ContDiffOn ℝ ∞ b (ball x ρ))
    (hD : ball x ρ ×ˢ ball (0:V) (3*ρ) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x ρ ×ˢ ball (0:V) (3*ρ)))
    (hpres : ∀ z ∈ ball x ρ ×ˢ ball (0:V) (3*ρ), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x ρ ×ˢ ball (0:V) (3*ρ)) ⊆ W) (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × V → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*ρ))))
    (plus minus : P × E → ℝ)
    (hplus0 : ∀ p ∈ K, ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hminus0 : ∀ p ∈ K, ∀ w, 0 ≤ ⟪e,w⟫_ℝ → minus (p,w) = 0)
    (hplus : ∀ p ∈ K, ∀ v, plus (p,gnomonicChart e T v) = A (p,v))
    (hminus : ∀ p ∈ K, ∀ v, minus (p,-gnomonicChart e T v) = A (p,v))
    (hout : ∀ p ∉ K, ∀ w, plus (p,w) = 0 ∧ minus (p,w) = 0) :
    ∃ C ≥ (0:ℝ), ∀ (p : P) (a : E → ℂ), ContDiff ℝ ∞ a →
      ∀ S : ℝ, 1 ≤ S →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 2*(j+1)+(Module.finrank ℝ V+1),
        ‖iteratedFDeriv ℝ i a w‖ ≤ S^i) →
      ∀ (phase : sphere (0:E) 1 → ℝ) (c freq : ℝ), 0 < freq →
      (∀ w, phase (morseAntipode w) = -phase w) →
      (p ∈ K → ∀ v ∈ ball (0:V) (3*ρ),
        phase (gnomonicSphereChart e T he ho (b p+(m.symm (p,v)).2)) = c-(1/2)*‖v‖^2) →
      let err := C*(freq ^ (-((Module.finrank ℝ V:ℝ)/2) - (j+1:ℕ)) *
        S^(2*(j+1)+Module.finrank ℝ V+3))
      ‖(∫ w : sphere (0:E) 1, (plus (p,w) : ℂ) * (realPhaseExp freq (phase w) * a w)
          ∂(volume : Measure E).toSphere) - actualNearFrameApprox j e T m b ρ A K p a c freq 1‖ ≤ err ∧
      ‖(∫ w : sphere (0:E) 1, (minus (p,w) : ℂ) * (realPhaseExp freq (phase w) * a w)
          ∂(volume : Measure E).toSphere) - actualNearFrameApprox j e T m b ρ A K p a c freq (-1)‖ ≤ err := by
  classical
  obtain ⟨C,hC,H⟩ := actualNear_frame_both_expansion (stdOrthonormalBasis ℝ V) j e T he ho hd
    m b x hρ hK hKx hb hD hm hpres hW hmW hforward A hAs hA plus minus hplus0 hminus0 hplus hminus
  let B := (2*Real.pi)^((Module.finrank ℝ V:ℝ)/2) * ((2*Real.pi^2)^(j+1)/(j ! : ℝ)) *
    morseFourierConstant V (closedBall (0:V) (2*ρ)) (2*(j+1)) C
  have hB : 0 ≤ B := mul_nonneg (by positivity) (morseFourierConstant_nonneg hC)
  refine ⟨B,hB,fun p a ha S hS hj phase c freq hf hodd hphase => ?_⟩
  dsimp only
  have hmul (v : ℝ) (w : sphere (0:E) 1) :
      (v:ℂ) * (realPhaseExp freq (phase w) * a w) =
        (v • a w) * realPhaseExp freq (phase w) := by rw [Complex.real_smul]; ring
  simp_rw [hmul]
  by_cases hp : p ∈ K
  · have HH := H p hp a ha hS (B := 1) zero_le_one
      (fun w hw i hi => by simpa using hj w hw i hi) phase c freq hf.ne' hodd (hphase hp)
    have Herr := actualNear_error_frequency_power (V := V) (closedBall (0:V) (2*ρ)) j hC hS hf
    dsimp only at HH Herr
    have hp' : (actualNearFrameApprox j e T m b ρ A K p a c freq 1) =
        actualNearWordApprox (stdOrthonormalBasis ℝ V) j (actualNearWeightedFiber e T m b ρ A p a 1) freq c freq := by
      simp [actualNearFrameApprox,hp]
    have hm' : (actualNearFrameApprox j e T m b ρ A K p a c freq (-1)) =
        actualNearWordApprox (stdOrthonormalBasis ℝ V) j (actualNearWeightedFiber e T m b ρ A p a (-1)) freq (-c) (-freq) := by
      simp [actualNearFrameApprox,hp]
    rw [hp',hm']
    constructor
    · exact (by simpa only [actualNearWeightedFiber,one_smul,mul_one] using HH.1 :
        ‖_ - _‖ ≤ _).trans Herr
    · exact (by simpa only [actualNearWeightedFiber,neg_one_smul,mul_one] using HH.2 :
        ‖_ - _‖ ≤ _).trans Herr
  · have h₁ : (fun w : sphere (0:E) 1 => (plus (p,(w:E)) • a w) * realPhaseExp freq (phase w)) = 0 := by
      funext w
      simp [(hout p hp (w:E)).1]
    have h₂ : (fun w : sphere (0:E) 1 => (minus (p,(w:E)) • a w) * realPhaseExp freq (phase w)) = 0 := by
      funext w
      simp [(hout p hp (w:E)).2]
    rw [h₁,h₂]
    simp only [integral_zero,actualNearFrameApprox,if_neg hp,sub_zero,norm_zero]
    have herr : 0 ≤ B*(freq ^ (-((Module.finrank ℝ V:ℝ)/2) - (j+1:ℕ)) * S^(2*(j+1)+Module.finrank ℝ V+3)) :=
      mul_nonneg hB (mul_nonneg (Real.rpow_nonneg hf.le _) (pow_nonneg (zero_le_one.trans hS) _))
    constructor <;> simpa using herr

/-- Existence of a finite actual two-sign stationary expansion for the
whole sphere, with common chord-frequency remainder. Each term uses
the genuine chart inverse and its exact density; the parameter partition
may vanish and the zero-weight charts contribute exactly zero. -/
theorem actual_zoom_full_sphere_expansion
    (n j : ℕ) [Fact (Module.finrank ℝ E = n+2)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin (n+1)))]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (hinv : ∀ a ∈ Ioo (-δ) δ, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (a,(q₁,x)) = Ψ (a,(q₂,x)))
    (hodd : ∀ a ∈ Ioo (-δ) δ, ∀ q ∈ O, -q ∈ O → ∀ x ∈ R,
      Ψ (a,(-q,x)) = -Ψ (a,(q,x)))
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1+p.2.1 • p.2.2 ∈ R)
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1) :
    let V := EuclideanSpace ℝ (Fin (n+1))
    let P := FixedFrameMorseParameter E
    ∃ ε > (0:ℝ), ε ≤ δ ∧
    let C := Icc (-(ε/2)) (ε/2) ×ˢ K
    ∃ (N : ℕ) (χ : Fin N → P → ℝ) (e : Fin N → E)
      (T : Fin N → V →ₗᵢ[ℝ] E)
      (b : Fin N → P → V) (m : Fin N → PartialHomeomorph (P × V) (P × V))
      (ρ : Fin N → ℝ) (A : Fin N → P × V → ℝ) (h : P → ℝ),
      (∀ p ∈ C, 0 < h p ∧ ∃ w : E, ‖w‖ = 1 ∧
        zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
        zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w = h p) ∧
      (∃ l > (0:ℝ), ∃ U > (0:ℝ), ∀ p ∈ C, l ≤ h p ∧ h p ≤ U) ∧
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i)) ∧
      (∀ p ∈ C, ∑ i : Fin N, χ i p = 1) ∧
      (∀ i p, p ∈ C → p ∈ tsupport (χ i) →
        fixedFrameZoomScalar Ψ (e i) (T i) (p.1,p.2,b i p) = h p) ∧
      ∃ B ≥ (0:ℝ), ∀ p ∈ C, ∀ a : E → ℂ, ContDiff ℝ ∞ a →
      ∀ freq S : ℝ, 1 ≤ freq → 1 ≤ S →
      (∀ w : E, ‖w‖ = 1 → ∀ i ≤ 2*(j+1)+(n+1)+3, ‖iteratedFDeriv ℝ i a w‖ ≤ S^i) →
      let f := fun w : sphere (0:E) 1 =>
        realPhaseExp freq (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:E)) * a w
      ‖(∫ w, f w ∂(volume : Measure E).toSphere) -
        ∑ i : Fin N, (actualNearFrameApprox j (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i))
          p a (h p) freq 1 + actualNearFrameApprox j (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i))
          p a (h p) freq (-1))‖ ≤
        B*(freq ^ (-((n+1:ℝ)/2) - (j+1:ℕ)) * S^(2*(j+1)+(n+1)+3)) := by
  classical
  dsimp only
  letI : Fact (Module.finrank ℝ E = (n+1)+1) := ⟨Fact.out (p := Module.finrank ℝ E = n+2)⟩
  obtain ⟨ε,hε,hεδ,N,χ,hχ,hχb,hχsum,γ,hγ,H⟩ := uniform_zoomSegment_morse_angular_split (n+1)
    hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have hcC : IsCompact C := isCompact_Icc.prod hK
  choose x e T U b m ρ A plus minus hx he ho hU hxU hρ hχc hχs hb hval hpos hcrit hAs hAc
    hpS hmS hpC hmC href hp0 hm0 hpc hmc hout hD hm hforward hA hplateau hfactor hphase hfloor using
      fun i : Fin N => H i i.isLt
  let χ' : Fin N → FixedFrameMorseParameter E → ℝ := fun i => χ i
  have hendsC (p : FixedFrameMorseParameter E) (hp : p ∈ C) :
      p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1+p.2.2.1 • p.2.2.2 ∈ R := by
    have hh := hp.1
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,(hends p.2 hp.2).1,(hends p.2 hp.2).2⟩
  have hχsum' (p : FixedFrameMorseParameter E) (hp : p ∈ C) : ∑ i : Fin N, χ' i p = 1 := by
    exact (Fin.sum_univ_eq_sum_range (fun i => χ i p) N).trans (hχsum p hp)
  have hex (p : FixedFrameMorseParameter E) (hp : p ∈ C) : ∃ i : Fin N, p ∈ tsupport (χ' i) := by
    by_cases h : ∃ i : Fin N, p ∈ tsupport (χ' i)
    · exact h
    · exfalso
      have hh (i : Fin N) : χ' i p = 0 := by
        by_cases hn : χ' i p = 0
        · exact hn
        · exact False.elim (h ⟨i,subset_closure hn⟩)
      have hs := hχsum' p hp
      simp [hh] at hs
  let h (p : FixedFrameMorseParameter E) : ℝ :=
    if hp : p ∈ C then
      fixedFrameZoomScalar Ψ (e (hex p hp).choose) (T (hex p hp).choose) (p.1,p.2,b (hex p hp).choose p)
    else 0
  have hpU (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p ∈ tsupport (χ' i)) :
      p ∈ U i :=
    (hphase i (p,0) ⟨ball_subset_ball (by linarith [hρ i]) (hχs i hp),
      mem_ball_self (mul_pos (by norm_num : (0:ℝ) < 3) (hρ i))⟩).2.1
  have hroot (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p ∈ C)
      (hs : p ∈ tsupport (χ' i)) :
      zoomAngularGradient Ψ p.1 ((gnomonicChart (e i) (T i) (b i p),p.2.1),p.2.2) = 0 :=
    (hcrit i p (hpU i p hs) hp _ (norm_gnomonicChart (e i) (T i) (he i) (ho i) _)).2 (Or.inl rfl)
  have hcommon (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p ∈ C)
      (hs : p ∈ tsupport (χ' i)) : fixedFrameZoomScalar Ψ (e i) (T i) (p.1,p.2,b i p) = h p := by
    let k := (hex p hp).choose
    have hk : p ∈ tsupport (χ' k) := (hex p hp).choose_spec
    have hiU := hpU i p hs
    have hkU := hpU k p hk
    have hki := (hcrit i p hiU hp _ (norm_gnomonicChart (e k) (T k) (he k) (ho k) _)).1 (hroot k p hp hk)
    have hposi := hpos i p hiU
    have hposk := hpos k p hkU
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, p.2.1+(t*p.2.2.1) • p.2.2.2 ∈ R := by
      intro t ht
      have hseg' := hcR (hendsC p hp).2.1 (hendsC p hp).2.2
        (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
      convert hseg' using 1 <;> simp [smul_add,smul_smul,sub_smul] <;> abel
    rcases hki with heq | heq
    · simp only [h,dif_pos hp]
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2
        (gnomonicChart (e i) (T i) (b i p)) = zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2
        (gnomonicChart (e k) (T k) (b k p))
      rw [heq]
    · let w := gnomonicChart (e i) (T i) (b i p)
      have hw : ‖w‖ = 1 := norm_gnomonicChart (e i) (T i) (he i) (ho i) _
      have hneg := zoomSegmentPhase_neg_pole hO hR hΨ
        (hodd p.1 (hendsC p hp).1 w (hSphere w hw) (hSphere (-w) (by simpa using hw)))
        (hendsC p hp).1 (hSphere w hw) (hSphere (-w) (by simpa using hw)) hseg
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w > 0 at hposi
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (gnomonicChart (e k) (T k) (b k p)) > 0 at hposk
      rw [heq] at hposk
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (-w) > 0 at hposk
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (-w) = -zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w at hneg
      linarith
  refine ⟨ε,hε,hεδ,N,χ',e,T,b,m,ρ,A,h,?_,?_,fun i => ⟨hχ i,hχc i⟩,hχsum',hcommon,?_⟩
  · intro p hp
    let k := (hex p hp).choose
    have hk := (hex p hp).choose_spec
    have hc := hcommon k p hp hk
    exact ⟨hc ▸ hpos k p (hpU k p hk),gnomonicChart (e k) (T k) (b k p),
      norm_gnomonicChart (e k) (T k) (he k) (ho k) _,hroot k p hp hk,hc⟩
  · have hbounds (i : Fin N) : ∃ l > (0:ℝ), ∃ M > (0:ℝ),
        ∀ p ∈ C ∩ tsupport (χ' i), l ≤ h p ∧ h p ≤ M := by
      let L := C ∩ tsupport (χ' i)
      have hL : IsCompact L := hcC.inter_right isClosed_closure
      let f := fun p => fixedFrameZoomScalar Ψ (e i) (T i) (p.1,p.2,b i p)
      have hL0 : L ⊆ U i := fun p hp => hpU i p hp.2
      have hf : ContinuousOn f L := (hval i).continuousOn.mono hL0
      by_cases hn : L.Nonempty
      · obtain ⟨p,hp,hmin⟩ := hL.exists_isMinOn hn hf
        obtain ⟨q,hq,hmax⟩ := hL.exists_isMaxOn hn hf
        refine ⟨f p,hpos i p (hL0 hp),f q,hpos i q (hL0 hq),?_⟩
        intro w hw
        rw [← hcommon i w hw.1 hw.2]
        exact ⟨hmin hw,hmax hw⟩
      · exact ⟨1,by norm_num,1,by norm_num,fun p hp => (hn ⟨p,hp⟩).elim⟩
    choose l hl M hM HM using hbounds
    obtain ⟨l₀,hl₀,hlmin⟩ := finite_positive_threshold (Finset.univ : Finset (Fin N))
      l (fun i _ => hl i)
    let M₀ := 1 + ∑ i : Fin N, M i
    have hM0 : 0 < M₀ := by
      dsimp [M₀]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hM i).le)]
    refine ⟨l₀,hl₀,M₀,hM0,?_⟩
    intro p hp
    obtain ⟨i,hi⟩ := hex p hp
    have hh := HM i p ⟨hp,hi⟩
    have hsum : M i ≤ ∑ k : Fin N,M k := Finset.single_le_sum (fun k _ => (hM k).le) (Finset.mem_univ i)
    exact ⟨(hlmin i (Finset.mem_univ _)).trans hh.1,hh.2.trans (by dsimp [M₀]; linarith)⟩
  · have hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1)))+1 := by
      simp [Fact.out (p := Module.finrank ℝ E = n+2)]
    obtain ⟨Br,hBr,Hr⟩ := actual_zoom_stationary_partition_error n hδ hO hR hcR hΨ hflat hSphere
      hcC hendsC (fun p hp => hinv p.1 (hendsC p hp).1) N χ' plus minus
      (fun i => hχ i) hpS hmS hχsum' hγ hfloor (j+1)
    choose W hWo hWsub hWf using hforward
    have hKx (i : Fin N) : tsupport (χ' i) ⊆ ball (x i) (ρ i) :=
      (hχs i).trans (ball_subset_ball (by linarith [hρ i]))
    have hb' (i : Fin N) : ContDiffOn ℝ ∞ (b i) (ball (x i) (ρ i)) :=
      (hb i).mono (fun p hp => (hphase i (p,0) ⟨hp,mem_ball_self (mul_pos (by norm_num : (0:ℝ) < 3) (hρ i))⟩).2.1)
    choose B hB Hn using fun i : Fin N => actualNear_single_frame_power_budget j (e i) (T i) (he i) (ho i) hd
      (m i) (b i) (x i) (hρ i) (hχc i) (hKx i) (hb' i) (hD i) (hm i)
      (fun z hz => (hphase i z hz).1) (hWo i) (hWsub i) (hWf i) (A i) (hAs i) (hA i)
      (plus i) (minus i) (fun p _ w hw => hp0 i (p,w) hw) (fun p _ w hw => hm0 i (p,w) hw)
      (fun p _ v => hpc i p v) (fun p _ v => hmc i p v) (hout i)
    refine ⟨Br+2*∑ i : Fin N,B i,add_nonneg hBr (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => hB i))),?_⟩
    intro p hp a ha freq S hf hS hj
    let phase := fun w : sphere (0:E) 1 => zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (w:E)
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, p.2.1+(t*p.2.2.1) • p.2.2.2 ∈ R := by
      intro t ht
      have hseg' := hcR (hendsC p hp).2.1 (hendsC p hp).2.2
        (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
      convert hseg' using 1 <;> simp [smul_add,smul_smul,sub_smul] <;> abel
    have hodd' (w : sphere (0:E) 1) : phase (morseAntipode w) = -phase w := by
      have hw : ‖(w:E)‖ = 1 := by simpa using w.2
      exact zoomSegmentPhase_neg_pole hO hR hΨ
        (hodd p.1 (hendsC p hp).1 _ (hSphere _ hw) (hSphere _ (by simpa using hw)))
        (hendsC p hp).1 (hSphere _ hw) (hSphere _ (by simpa using hw)) hseg
    have hvdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1 := by simp
    have Hnear (i : Fin N) := Hn i p a ha S hS
      (fun w hw k hk => hj w hw k (by
        rw [hvdim] at hk
        omega))
      phase (h p) freq (zero_lt_one.trans_le hf) hodd' (fun hs v hv => by
        have ht := (hphase i (p,v) ⟨hKx i hs,hv⟩).2.2
        rw [hcommon i p hp hs] at ht
        exact ht)
    have Hremote := Hr p hp a ha freq S hf hS
      (fun w hw k hk => hj w hw k (hk.trans (offCap_order_arithmetic (n+1) (j+1)).2))
    dsimp only at Hnear Hremote
    exact finite_near_remote_error Finset.univ _ _ _ _ _ Br B _
      Hremote (fun i _ => by simpa only [hvdim,Nat.cast_add,Nat.cast_one] using (Hnear i).1)
      (fun i _ => by simpa only [hvdim,Nat.cast_add,Nat.cast_one] using (Hnear i).2)


end
end Falconer
