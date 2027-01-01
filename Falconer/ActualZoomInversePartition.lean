import Falconer.ActualZoomInverseIntegral
import Falconer.ActualNearWholeExpansion

/-! Finite actual positive inverse expansion for the same normalized
zoom segment. Every frame is constructed from the actual uniform
Morse partition; all inactive frames vanish exactly. -/
open Set Metric MeasureTheory Classical
open scoped ContDiff InnerProductSpace BigOperators Topology
namespace Falconer
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump (FixedFrameMorseParameter E)]

theorem actual_zoom_positive_inverse_partition
    (n j : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    [HasContDiffBump (FixedFrameMorseParameter E × EuclideanSpace ℝ (Fin n))]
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
    let V := EuclideanSpace ℝ (Fin n)
    let P := FixedFrameMorseParameter E
    ∃ ε > (0:ℝ), ε ≤ δ ∧
      let C := Icc (-(ε/2)) (ε/2) ×ˢ K
      ∃ (N : ℕ) (χ : Fin N → P → ℝ) (e : Fin N → E)
        (T : Fin N → V →ₗᵢ[ℝ] E)
        (b : Fin N → P → V)
        (A : Fin N → P × V → ℝ)
        (S : Fin N → ℕ → Finset (ZoomInverseWord V))
        (g : Fin N → ℕ → ZoomInverseWord V → P → ℂ)
        (w₀ : P → E) (h : P → ℝ),
        (∀ i, ‖e i‖ = 1 ∧ ∀ x, ⟪e i,T i x⟫_ℝ = 0) ∧
        Measurable w₀ ∧ ContinuousOn w₀ C ∧ ContinuousOn h C ∧
        (∀ p ∈ C, ‖w₀ p‖ = 1 ∧
          zoomAngularGradient Ψ p.1 ((w₀ p,p.2.1),p.2.2) = 0 ∧
          zoomInversePhase Ψ p (w₀ p) = h p ∧ 0 < h p) ∧
        (∀ p∈C, ∀ w : E, ‖w‖=1 → (zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2) = 0 ↔ w=w₀ p ∨ w= -w₀ p)) ∧
        (∃ l > (0:ℝ), ∃ U > (0:ℝ), ∀ p ∈ C, l ≤ h p ∧ h p ≤ U) ∧
        (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
          ContDiff ℝ ∞ (A i) ∧ HasCompactSupport (A i)) ∧
        (∀ p∈C, ∑ i : Fin N, χ i p = 1) ∧
        (∀ i p, p ∈ C → p ∈ tsupport (χ i) →
          gnomonicChart (e i) (T i) (b i p) = w₀ p ∧
          zoomInverseHeight Ψ (e i) (T i) (b i) p = h p) ∧
        (∀ i, ∃ U : Set P, IsOpen U ∧ tsupport (χ i) ⊆ U ∧
          ContDiffOn ℝ ∞ (zoomInverseHeight Ψ (e i) (T i) (b i)) U ∧
          ∀ p∈U, 0<zoomInverseHeight Ψ (e i) (T i) (b i) p) ∧
        (∀ i p, p ∉ tsupport (χ i) → ∀ z, A i (p,z)=0) ∧
        (∀ i t w, ContDiff ℝ ∞ (g i t w) ∧ HasCompactSupport (g i t w)) ∧
        (∀ i t, ∀ w ∈ S i t, w.length ≤ 2*t) ∧
        ∃ B ≥ (0:ℝ), ∀ p∈C, ∀ a : E → ℂ, ContDiff ℝ ∞ a →
        ∀ {amp L freq : ℝ}, 0≤amp → 1≤L → 0<freq →
        L^2/(freq*h p)≤1 →
        (∀ w : E, ‖w‖=1 → ∀ t≤4*(j+1)+(Module.finrank ℝ V+1),
          ‖iteratedFDeriv ℝ t a w‖ ≤ amp*L^t) →
        let lam := freq*h p
        ‖(∑ i : Fin N, ∑ t ∈ Finset.range (j+1),
            ((lam⁻¹:ℝ):ℂ)^t*(zoomInverseFixedIntegral Ψ (e i) (T i) (A i)
              (S i) (g i) p a freq t / zoomInverseG (Module.finrank ℝ V) lam)) - a (w₀ p)‖ ≤
          B*amp*(L^2/lam)^(j+1)*L^(Module.finrank ℝ V+2) := by
  classical
  dsimp only
  obtain ⟨ε,hε,hεδ,N,χ,hχ,hχb,hχsum,H⟩ := uniform_zoomSegment_morse_partition n
    hδ hO hR hcR hΨ hflat hSphere hinv hodd hK hends hunit
  let C := Icc (-(ε/2)) (ε/2) ×ˢ K
  have hcC : IsCompact C := isCompact_Icc.prod hK
  choose x e T U b m ρ hx he ho hU hxU hρ hχc hχs hb hval hpos hcrit
    hbase hsec hD hm hforward hLD hLc hphase using fun i : Fin N => H i i.isLt
  let χ' : Fin N → FixedFrameMorseParameter E → ℝ := fun i => χ i
  have hendsC (p : FixedFrameMorseParameter E) (hp : p ∈ C) :
      p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1+p.2.2.1 • p.2.2.2 ∈ R := by
    have hh := hp.1
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,(hends p.2 hp.2).1,(hends p.2 hp.2).2⟩
  have hχsum' (p : FixedFrameMorseParameter E) (hp : p ∈ C) : ∑ i : Fin N, χ' i p = 1 :=
    (Fin.sum_univ_eq_sum_range (fun i => χ i p) N).trans (hχsum p hp)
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
  let w₀ (p : FixedFrameMorseParameter E) : E :=
    if hp : p ∈ C then
      gnomonicChart (e (hex p hp).choose) (T (hex p hp).choose) (b (hex p hp).choose p)
    else 0
  let h (p : FixedFrameMorseParameter E) := zoomInversePhase Ψ p (w₀ p)
  have hpU (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p ∈ tsupport (χ' i)) :
      p ∈ U i :=
    (hphase i (p,0) ⟨ball_subset_ball (by linarith [hρ i]) (hχs i hp),
      mem_ball_self (mul_pos (by norm_num : (0:ℝ) < 3) (hρ i))⟩).2.1
  have hroot (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p ∈ C)
      (hs : p ∈ tsupport (χ' i)) :
      zoomAngularGradient Ψ p.1 ((gnomonicChart (e i) (T i) (b i p),p.2.1),p.2.2) = 0 :=
    (hcrit i p (hpU i p hs) hp _ (norm_gnomonicChart (e i) (T i) (he i) (ho i) _)).2 (Or.inl rfl)
  have hcommon (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p ∈ C)
      (hs : p ∈ tsupport (χ' i)) : gnomonicChart (e i) (T i) (b i p) = w₀ p := by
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
    · simp only [w₀,dif_pos hp]
      exact heq.symm
    · let w := gnomonicChart (e i) (T i) (b i p)
      have hw : ‖w‖=1 := norm_gnomonicChart (e i) (T i) (he i) (ho i) _
      have hneg := zoomSegmentPhase_neg_pole hO hR hΨ
        (hodd p.1 (hendsC p hp).1 w (hSphere w hw) (hSphere (-w) (by simpa using hw)))
        (hendsC p hp).1 (hSphere w hw) (hSphere (-w) (by simpa using hw)) hseg
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w > 0 at hposi
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (gnomonicChart (e k) (T k) (b k p)) > 0 at hposk
      rw [heq] at hposk
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (-w) > 0 at hposk
      change zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 (-w) = -zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2 w at hneg
      linarith
  have hhcommon (i : Fin N) (p : FixedFrameMorseParameter E) (hp : p ∈ C)
      (hs : p ∈ tsupport (χ' i)) : zoomInverseHeight Ψ (e i) (T i) (b i) p = h p := by
    change zoomInversePhase Ψ p (gnomonicChart (e i) (T i) (b i p)) = _
    rw [hcommon i p hp hs]
  have hcovered (p : FixedFrameMorseParameter E) (hp : p∈C) : ∃ i : Fin N, χ' i p ≠ 0 := by
    by_contra hn
    push_neg at hn
    have H := hχsum' p hp
    simp [hn] at H
  have hwcon : ContinuousOn w₀ C := by
    intro p hp
    obtain ⟨i,hi⟩ := hcovered p hp
    have hpU' := hpU i p (subset_closure hi)
    have hc : ContinuousAt (fun p => gnomonicChart (e i) (T i) (b i p)) p :=
      (gnomonicChart_contDiff (e i) (T i)).continuous.continuousAt.comp
        ((hb i).continuousOn.continuousAt ((hU i).mem_nhds hpU'))
    apply hc.continuousWithinAt.congr_of_eventuallyEq _ (hcommon i p hp (subset_closure hi)).symm
    filter_upwards [self_mem_nhdsWithin,((hχ i).continuous.continuousAt.eventually_ne hi).filter_mono nhdsWithin_le_nhds] with q hq hqi
    exact (hcommon i q hq (subset_closure hqi)).symm
  have hhcon : ContinuousOn h C := by
    intro p hp
    obtain ⟨i,hi⟩ := hcovered p hp
    have hpU' := hpU i p (subset_closure hi)
    have hc := (hval i).continuousOn.continuousAt ((hU i).mem_nhds hpU')
    apply hc.continuousWithinAt.congr_of_eventuallyEq _ (hhcommon i p hp (subset_closure hi)).symm
    filter_upwards [self_mem_nhdsWithin,((hχ i).continuous.continuousAt.eventually_ne hi).filter_mono nhdsWithin_le_nhds] with q hq hqi
    exact (hhcommon i q hq (subset_closure hqi)).symm
  have hwm : Measurable w₀ := by
    have H : Measurable (C.piecewise w₀ (fun _ => (0:E))) :=
      hwcon.measurable_piecewise continuousOn_const hcC.measurableSet
    have heq : C.piecewise w₀ (fun _ => (0:E)) = w₀ := by
      funext p
      by_cases hp : p∈C
      · simp [hp]
      · simp [hp,w₀]
    rwa [heq] at H
  have hclass (p : FixedFrameMorseParameter E) (hp : p∈C) (w : E) (hw : ‖w‖=1) :
      zoomAngularGradient Ψ p.1 ((w,p.2.1),p.2.2)=0 ↔ w=w₀ p ∨ w= -w₀ p := by
    obtain ⟨i,hi⟩ := hex p hp
    rw [← hcommon i p hp hi]
    exact hcrit i p (hpU i p hi) hp w hw
  have hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin n))+1 := by
    simp [Fact.out (p := Module.finrank ℝ E = n+1)]
  have hlocal (i : Fin N) := zoomInverseFrame_local j (e i) (T i) (he i) (ho i) hd
    hO hR hcR hΨ hSphere hodd hendsC (x i) (hρ i) (m i) (b i)
    (hU i) (hb i) (hval i) (hpos i) (χ' i) (hχ i) (hχc i) (hχs i)
    (hbase i) (hsec i) (hD i) (hm i) (hforward i) (hphase i)
  choose A S g hAs hAc hout hgs hgc hS B hB HB using hlocal
  refine ⟨ε,hε,hεδ,N,χ',e,T,b,A,S,g,w₀,h,fun i => ⟨he i,ho i⟩,hwm,hwcon,hhcon,?_,hclass,?_,fun i => ⟨hχ i,hχc i,hAs i,hAc i⟩,
    hχsum',fun i p hp hs => ⟨hcommon i p hp hs,hhcommon i p hp hs⟩,
    fun i => ⟨U i,hU i,fun p hp => hpU i p hp,hval i,hpos i⟩,hout,
    fun i t w => ⟨hgs i t w,hgc i t w⟩,hS,?_⟩
  · intro p hp
    let k := (hex p hp).choose
    have hk := (hex p hp).choose_spec
    have hw := hcommon k p hp hk
    have hh := hhcommon k p hp hk
    rw [←hw]
    exact ⟨norm_gnomonicChart (e k) (T k) (he k) (ho k) _,hroot k p hp hk,hh,
      hh ▸ hpos k p (hpU k p hk)⟩
  · have hbounds (i : Fin N) : ∃ l > (0:ℝ), ∃ M > (0:ℝ),
        ∀ p ∈ C ∩ tsupport (χ' i), l ≤ h p ∧ h p ≤ M := by
      let L := C ∩ tsupport (χ' i)
      have hL : IsCompact L := hcC.inter_right isClosed_closure
      let f := zoomInverseHeight Ψ (e i) (T i) (b i)
      have hL0 : L ⊆ U i := fun p hp => hpU i p hp.2
      have hf : ContinuousOn f L := (hval i).continuousOn.mono hL0
      by_cases hn : L.Nonempty
      · obtain ⟨p,hp,hmin⟩ := hL.exists_isMinOn hn hf
        obtain ⟨q,hq,hmax⟩ := hL.exists_isMaxOn hn hf
        refine ⟨f p,hpos i p (hL0 hp),f q,hpos i q (hL0 hq),?_⟩
        intro w hw
        rw [← hhcommon i w hw.1 hw.2]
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
  · refine ⟨∑ i : Fin N, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
    intro p hp a ha amp L freq hamp hL hf hq hj
    let lam := freq*h p
    have hhpos : 0 < h p := by
      obtain ⟨i,hi⟩ := hex p hp
      rw [← hhcommon i p hp hi]
      exact hpos i p (hpU i p hi)
    let I := fun i : Fin N => ∑ t ∈ Finset.range (j+1), ((lam⁻¹:ℝ):ℂ)^t *
      (zoomInverseFixedIntegral Ψ (e i) (T i) (A i) (S i) (g i) p a freq t /
      zoomInverseG (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) lam)
    let err := amp*(L^2/lam)^(j+1)*L^(Module.finrank ℝ (EuclideanSpace ℝ (Fin n))+2)
    have herr : 0≤err := by dsimp [err,lam]; positivity
    have hsum := frameSphere_inverse_sum_active (Finset.univ : Finset (Fin N))
      {i | p ∈ tsupport (χ' i)} (fun i => χ' i p) (hχsum' p hp) (a (w₀ p)) I B err
      (fun i _ => hB i) herr ?_ ?_
    · convert hsum using 1 <;> dsimp [err,lam,I] <;> ring
    · intro i hi hs
      have hhi := hhcommon i p hp hs
      have hw := hcommon i p hp hs
      have hq' : L^2/(freq*zoomInverseHeight Ψ (e i) (T i) (b i) p) ≤ 1 := by rw [hhi]; exact hq
      have H := HB i p hp hs a ha hamp hL hf hq' hj
      dsimp only at H
      rw [hhi,hw] at H
      convert H using 1 <;> dsimp [I,err,lam] <;> ring
    · intro i hi hs
      have hzero : χ' i p = 0 := by
        by_contra hn
        exact hs (subset_closure hn)
      refine ⟨?_,hzero⟩
      unfold I
      apply Finset.sum_eq_zero
      intro t ht
      rw [zoomInverseFixedIntegral_zero Ψ (e i) (T i) (A i) (S i) (g i) p a freq t (hout i p hs)]
      simp

end
end Falconer
