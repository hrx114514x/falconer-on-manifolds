import Falconer.ActualFarCoefficientSupport
import Falconer.UniformMorseAngularSplitCentered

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

variable [CompleteSpace E] [HasContDiffBump E]
    [HasContDiffBump (FixedFrameMorseParameter E)] [MeasurableSpace E] [BorelSpace E]

theorem actual_zoom_full_sphere_coefficient_support_expansion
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
      (∀ i p a k s, p ∈ C → (s=1 ∨ s = -1) →
        actualNearDistanceCoefficient (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i)) p a (h p) s k ≠ 0 →
        let w := s • gnomonicChart (e i) (T i) (b i p)
        w ∈ tsupport a ∧ ‖w‖ = 1 ∧
          zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ∧
          ‖gnomonicChart (e i) (T i) (b i p)‖ = 1 ∧
          zoomAngularGradient Ψ p.1 ((gnomonicChart (e i) (T i) (b i p),p.2.1),p.2.2) = 0 ∧
          zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (gnomonicChart (e i) (T i) (b i p)) = h p) ∧
      (∀ H > (0:ℝ), ∃ Bc ≥ (0:ℝ), ∀ (i : Fin N) (p : P) (a : E → ℂ) (S B : ℝ),
        ContDiff ℝ ∞ a → 0 < h p → h p ≤ H → 1 ≤ S → 0 ≤ B →
        (∀ w : E, ‖w‖ = 1 → ∀ k ≤ j+j, ‖iteratedFDeriv ℝ k a w‖ ≤ B*S^k) →
        ∀ k ≤ j, ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ‖actualNearDistanceCoefficient (e i) (T i) (m i) (b i) (ρ i) (A i) (tsupport (χ i)) p a (h p) s k‖ ≤ Bc*B*S^(k+k)) ∧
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
  obtain ⟨ε,hε,hεδ,N,χ,hχ,hχb,hχsum,γ,hγ,H⟩ := uniform_zoomSegment_morse_angular_split_centered (n+1)
    hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have hcC : IsCompact C := isCompact_Icc.prod hK
  choose x e T U b m ρ A plus minus hx he ho hU hxU hρ hχc hχs hb hval hpos hcrit hAs hAc
    hpS hmS hpC hmC href hp0 hm0 hpc hmc hout hD hm hforward hA hplateau hfactor hphase hQzero hfloor using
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
  refine ⟨ε,hε,hεδ,N,χ',e,T,b,m,ρ,A,h,?_,?_,fun i => ⟨hχ i,hχc i⟩,hχsum',hcommon,?_,?_,?_⟩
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
  · intro i p a k s hp hs hne
    have hpK : p ∈ tsupport (χ' i) := by
      by_contra hn
      exact hne (by simp [actualNearDistanceCoefficient,hn])
    have hpx : p ∈ ball (x i) (ρ i) :=
      ball_subset_ball (by linarith [hρ i]) (hχs i hpK)
    have hzero := hQzero i p hpx
    have ht := hD i (show (p,(0:EuclideanSpace ℝ (Fin (n+1)))) ∈
      ball (x i) (ρ i) ×ˢ ball 0 (3*ρ i) from ⟨hpx,mem_ball_self (mul_pos (by norm_num : (0:ℝ)<3) (hρ i))⟩)
    have hsupp : s • gnomonicChart (e i) (T i) (b i p) ∈ tsupport a := by
      by_cases hy : s • gnomonicChart (e i) (T i) (b i p) ∈ tsupport a
      · exact hy
      · exfalso
        apply hne
        apply actualNearDistanceCoefficient_zero_outside_support (e i) (T i) (m i) (b i) (ρ i) (A i)
          (tsupport (χ' i)) p a (h p) s k ht
        simpa [hzero] using hy
    refine ⟨hsupp,?_,?_,norm_gnomonicChart _ _ (he i) (ho i) _,hroot i p hp hpK,hcommon i p hp hpK⟩
    · rcases hs with rfl | rfl <;> simp [norm_gnomonicChart _ _ (he i) (ho i)]
    · rcases hs with rfl | rfl
      · simpa using hroot i p hp hpK
      · simp only [neg_one_smul]
        exact (hcrit i p (hpU i p hpK) hp _ (by
          rw [norm_neg]; exact norm_gnomonicChart _ _ (he i) (ho i) _)).2 (Or.inr rfl)
  · intro H hH
    choose W hWo hWsub hWf using hforward
    have hKx (i : Fin N) : tsupport (χ' i) ⊆ ball (x i) (ρ i) :=
      (hχs i).trans (ball_subset_ball (by linarith [hρ i]))
    have hb' (i : Fin N) : ContDiffOn ℝ ∞ (b i) (ball (x i) (ρ i)) :=
      (hb i).mono (fun p hp => (hphase i (p,0) ⟨hp,mem_ball_self (mul_pos (by norm_num : (0:ℝ) < 3) (hρ i))⟩).2.1)
    choose Bc hBc HC using fun i : Fin N => actualNear_frame_coefficient_budget j
      (e i) (T i) (he i) (ho i) (m i) (b i) (x i) (hρ i) (hχc i) (hKx i) (hb' i)
      (hD i) (hm i) (fun z hz => (hphase i z hz).1) (hWo i) (hWsub i) (hWf i)
      (A i) (hAs i) (hA i) hH
    refine ⟨∑ i : Fin N, Bc i,Finset.sum_nonneg (fun i _ => hBc i),?_⟩
    intro i p a S B ha hh hhH hS hB hj k hk s hs
    refine (HC i p a (h p) S B ha hh hhH hS hB hj k hk s hs).trans ?_
    have hi : Bc i ≤ ∑ i : Fin N, Bc i := Finset.single_le_sum (fun i _ => hBc i) (Finset.mem_univ i)
    gcongr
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
