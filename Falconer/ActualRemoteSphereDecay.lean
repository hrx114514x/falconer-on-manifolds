import Falconer.ActualRemoteAxisProduct
import Falconer.ActualRemoteDecay
import Falconer.DefiniteMorseIntegral
import Falconer.ActualRemoteJetBudget
import Falconer.ActualRemoteSphereIntegral

/-! Fixed-axis angular integration by parts after exact Euclidean product
transport. The phase need be smooth only on the larger ball; the amplitude
has strict interior support. -/
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace Interval BigOperators
namespace Falconer
noncomputable section

theorem remoteAxis_comp_phase_decay {n : ℕ}
    (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
    (T : RemoteAxisTail n →ₗᵢ[ℝ] RemoteAxisSpace n)
    (L : (ℝ × RemoteAxisTail n) ≃L[ℝ] RemoteAxisSpace n)
    (hT : ∀ y, ⟪u,T y⟫_ℝ = 0) (hL : ∀ t y, L (t,y) = t • u + T y)
    {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (A Q : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (hQ : ∀ j, 0 ≤ Q j) (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (P : RemoteAxisSpace n → ℝ) (F : RemoteAxisSpace n → ℂ)
      (r d W : ℝ), 1 ≤ W →
      ContDiffOn ℝ ∞ P (ball (0:RemoteAxisSpace n) R) →
      ContDiff ℝ ∞ F → Function.support F ⊆ closedBall (0:RemoteAxisSpace n) (R/3) →
      (∀ z ∈ ball (0:RemoteAxisSpace n) R, c ≤ fderiv ℝ P z u) →
      (∀ y ∈ closedBall (0:RemoteAxisTail n) (R/2), ∀ t ∈ Icc (-(R/2)) (R/2),
        ∀ j ≤ J, ‖iteratedDeriv j (fun s : ℝ => F (L (s,y))) t‖ ≤ A j * W^j) →
      (∀ y ∈ closedBall (0:RemoteAxisTail n) (R/2), ∀ t ∈ Icc (-(R/2)) (R/2),
        ∀ j, 0 < j → j ≤ J →
          ‖iteratedFDeriv ℝ j (deriv (fun s : ℝ => P (L (s,y)))) t‖ ≤ Q j) →
      ‖∫ z : RemoteAxisSpace n, realPhaseExp (r*d) (P z) * F z‖ ≤ C*(W/(W+|r| * |d|))^J := by
  classical
  let S := closedBall (0:RemoteAxisTail n) (R/2)
  have hS : (volume : Measure (RemoteAxisTail n)) S < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨C,hC,H⟩ := remoteAngularBox_uniform_decay (volume : Measure (RemoteAxisTail n))
    hS hc A Q hA hQ J
  refine ⟨volume.real S * (R * C),by positivity,?_⟩
  intro P F r d W hW hP hF hs hlo hJ hQJ
  let f : RemoteAxisSpace n → ℂ := fun z => realPhaseExp (r*d) (P z) * F z
  have hfs : Function.support f ⊆ closedBall (0:RemoteAxisSpace n) (R/3) := by
    intro z hz
    apply hs
    intro he
    exact hz (by simp [f,he])
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ ball (0:RemoteAxisSpace n) R
    · have hp := (hP.continuousOn.continuousAt (isOpen_ball.mem_nhds hz))
      have hphase : ContinuousAt (fun w => realPhaseExp (r*d) (P w)) z := by
        unfold realPhaseExp
        fun_prop
      exact hphase.mul hF.continuous.continuousAt
    · have hh : z ∉ closedBall (0:RemoteAxisSpace n) (R/3) :=
        fun h => hz (closedBall_subset_ball (by linarith) h)
      have he : ∀ᶠ w in 𝓝 z, w ∉ closedBall (0:RemoteAxisSpace n) (R/3) :=
        isClosed_closedBall.isOpen_compl.mem_nhds hh
      exact continuousAt_const.congr (he.mono fun w hw => by
        have hz' : f w = 0 := by
          by_contra hn
          exact hw (hfs hn)
        exact hz'.symm)
  have hint : Integrable f volume :=
    hfc.integrable_of_hasCompactSupport ((isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure (closure_minimal hfs isClosed_closedBall))
  have hline (y : RemoteAxisTail n) (hy : y ∈ S) :
      ContDiffOn ℝ ∞ (fun t : ℝ => P (L (t,y))) (ball 0 (2*R/3)) := by
    have hy' : ‖y‖ ≤ R/2 := by simpa [S] using hy
    apply hP.comp ((L.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn)
    intro t ht
    have ht' : |t| < 2*R/3 := by simpa [Real.norm_eq_abs] using ht
    have hsq := remoteAxis_norm_sq hu hT hL y t
    change L (t,y) ∈ ball (0:RemoteAxisSpace n) R
    rw [mem_ball,dist_zero_right]
    rw [abs_lt] at ht'
    nlinarith [norm_nonneg (L (t,y)),norm_nonneg y]
  have hext (y : RemoteAxisTail n) (hy : y ∈ S) :
      ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
        ∀ t ∈ closedBall (0:ℝ) (R/2), q =ᶠ[𝓝 t] deriv (fun s : ℝ => P (L (s,y))) := by
    exact remote_slice_extend_collar (by positivity : 0 < R/2) (by linarith : R/2 < 2*R/3)
      ((hline y hy).deriv_of_isOpen isOpen_ball (by simp))
  let q (y : RemoteAxisTail n) : ℝ → ℝ :=
    if hy : y ∈ S then (hext y hy).choose else 0
  let P' (y : RemoteAxisTail n) (t : ℝ) := P (L (t,y))
  let F' (y : RemoteAxisTail n) (t : ℝ) := F (L (t,y))
  have hfRewrite (z : RemoteAxisTail n × ℝ) :
      Complex.exp ((((r*d : ℝ) : ℂ) * Complex.I) * (P' z.1 z.2 : ℂ)) * F' z.1 z.2 =
        f (L (z.2,z.1)) := by
    simp only [f,realPhaseExp,P',F',Complex.ofReal_mul]
    congr 2
    ring
  have hi := remoteAxis_integrableOn hu hT hL f hint
    (S ×ˢ Ioc (-(R/2)) (R/2))
  have hI : IntegrableOn (fun z : RemoteAxisTail n × ℝ =>
      Complex.exp ((((r*d : ℝ) : ℂ) * Complex.I) * (P' z.1 z.2 : ℂ)) * F' z.1 z.2)
      (S ×ˢ Ioc (-(R/2)) (R/2)) (volume.prod volume) := by
    simpa only [hfRewrite] using hi
  have hbox := H (show -(R/2) ≤ R/2 by linarith) hW (Or.inl (rfl : (1:ℝ)=1))
    P' q F' hI (r := r) (d := d) ?_
  · have he := remoteAxis_restricted_integral hu hT hL hR f hfs
    change (∫ z, f z) = ∫ z in S ×ˢ Ioc (-(R/2)) (R/2), f (L (z.2,z.1)) at he
    change ‖∫ z, f z‖ ≤ _
    rw [he]
    have heqf : (fun z : RemoteAxisTail n × ℝ => f (L (z.2,z.1))) =
        (fun z : RemoteAxisTail n × ℝ =>
          Complex.exp ((((r*d : ℝ) : ℂ) * Complex.I) * (P' z.1 z.2 : ℂ)) * F' z.1 z.2) :=
      funext fun z => (hfRewrite z).symm
    rw [heqf]
    simpa only [show R/2 - -(R/2) = R by ring,abs_of_pos hR,mul_assoc] using hbox
  · rw [ae_restrict_iff' measurableSet_closedBall]
    refine Eventually.of_forall fun y hy => ?_
    have hqeq : q y = (hext y hy).choose := dif_pos hy
    have hqy : ContDiff ℝ ∞ (q y) := hqeq.symm ▸ (hext y hy).choose_spec.1
    have heq (t : ℝ) (ht : t ∈ Icc (-(R/2)) (R/2)) :
        q y =ᶠ[𝓝 t] deriv (P' y) := by
      have hh : t ∈ closedBall (0:ℝ) (R/2) := by simpa [Real.norm_eq_abs,abs_le] using ht
      rw [hqeq]
      exact (hext y hy).choose_spec.2 _ hh
    have hbig (t : ℝ) (ht : t ∈ Icc (-(R/2)) (R/2)) : L (t,y) ∈ ball (0:RemoteAxisSpace n) R := by
      apply mem_ball.mpr
      rw [dist_zero_right]
      exact remoteAxis_large_box hu hT hL hR y t (by simpa [S] using hy) (abs_le.mpr ht)
    have hd (t : ℝ) (ht : t ∈ Icc (-(R/2)) (R/2)) :
        HasDerivAt (P' y) (fderiv ℝ P (L (t,y)) u) t :=
      (((hP.contDiffAt (isOpen_ball.mem_nhds (hbig t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (remoteAxis_deriv hL y t))
    have hstrips := remote_slice_small_ball_strips (fun s => L (s,y)) hR
      (remoteAxis_abs_le_norm hu hT hL y)
      (f := F' y) (fun t ht => by simpa using hs ht)
    have hsm : ContDiff ℝ ∞ (F' y) := hF.comp (L.contDiff.comp (contDiff_id.prodMk contDiff_const))
    rw [uIcc_of_le (show -(R/2) ≤ R/2 by linarith),min_eq_left (show -(R/2) ≤ R/2 by linarith),
      max_eq_right (show -(R/2) ≤ R/2 by linarith)]
    refine ⟨(fun t ht => (hd t ht).continuousAt.continuousWithinAt),hqy,hsm,?_,?_,(by simpa only [neg_div] using hstrips.1),hstrips.2,
      fun t ht j hj => hJ y hy t ht j hj,?_⟩
    · intro t ht
      have ht' := Ioo_subset_Icc_self ht
      rw [one_mul,(heq t ht').eq_of_nhds,(hd t ht').deriv]
      exact hd t ht'
    · intro t ht
      rw [(heq t ht).eq_of_nhds,(hd t ht).deriv]
      exact hlo _ (hbig t ht)
    · intro t ht j hj hj'
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,(heq t ht).iteratedDeriv_eq j,
        ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hQJ y hy t ht j hj hj'

/-- The actual normalized phase on a single fixed gnomonic frame obeys
a uniform order-J remote estimate. Cutoff and angular measure density
are paid using fixed-scale derivatives; only the supplied sphere symbol
jets contribute W. -/
theorem actualRemote_gnomonic_frame_decay {M : Type}
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [FiniteDimensional ℝ M]
    (n : ℕ) {Ψ : ℝ × (M × M) → ℝ} {O R : Set M} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : M, ‖w‖ = 1 → w ∈ O)
    (e : M) (T : RemoteAxisSpace n →ₗᵢ[ℝ] M)
    (he : ‖e‖ = 1) (ho : ∀ v, ⟪e,T v⟫_ℝ = 0)
    (u : RemoteAxisSpace n) (hu : ‖u‖ = 1)
    (p₀ : ZoomRemoteParameter M) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hends : ∀ p ∈ closedBall p₀ ρ,
      p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1+p.2.2.1 • p.2.2.2 ∈ R)
    (hfloor : ∀ p ∈ closedBall p₀ ρ, ∀ v ∈ closedBall (0:RemoteAxisSpace n) ρ,
      c ≤ fderiv ℝ (fun t => fixedFrameZoomScalar Ψ e T (p.1,p.2,t)) v u)
    (β : ZoomRemoteParameter M × M → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ p ∈ closedBall p₀ ρ, ∀ v : RemoteAxisSpace n,
      β (p,gnomonicChart e T v) ≠ 0 → ‖v‖ ≤ ρ/3)
    (J : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ closedBall p₀ ρ, ∀ a : M → ℂ,
      ContDiff ℝ ∞ a → ∀ r d W : ℝ, 1 ≤ W →
      (∀ v ∈ closedBall (0:RemoteAxisSpace n) ρ, ∀ i ≤ J,
        ‖iteratedFDeriv ℝ i a (gnomonicChart e T v)‖ ≤ W^i) →
      ‖∫ v : RemoteAxisSpace n, realPhaseExp (r*d) (fixedFrameZoomScalar Ψ e T (p.1,p.2,v)) *
        (((β (p,gnomonicChart e T v) * remoteDensity (Module.finrank ℝ M) v : ℝ) : ℂ) *
          a (gnomonicChart e T v))‖ ≤ C * (W/(W+|r| * |d|))^J := by
  obtain ⟨U,L,hU,hL⟩ := exists_remoteAxis_coordinates u hu
  let K := (closedBall p₀ ρ ×ˢ (U '' closedBall (0:RemoteAxisTail n) (ρ/2))) ×ˢ
    Icc (-(ρ/2)) (ρ/2)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).image U.continuous)).prod isCompact_Icc
  have hKR (z : (ZoomRemoteParameter M × RemoteAxisSpace n) × ℝ) (hz : z ∈ K) :
      ‖z.1.2 + z.2 • u‖ ≤ ρ := by
    obtain ⟨y,hy,heq⟩ := hz.1.2
    have h := remoteAxis_large_box hu hU hL hρ y z.2 (by simpa using hy) (abs_le.mpr hz.2)
    simp only [hL,heq] at h
    simpa only [add_comm] using h.le
  have hdom (z : (ZoomRemoteParameter M × RemoteAxisSpace n) × ℝ) (hz : z ∈ K) :
      fixedFrameMorseInput e T (z.1.1,z.1.2+z.2 • u) ∈ Ioo (-δ) δ ×ˢ angularSegmentDomain O R := by
    have hp := hends _ hz.1.1
    exact ⟨hp.1,hSphere _ (norm_gnomonicChart e T he ho _),hp.2.1,hp.2.2⟩
  obtain ⟨Q,hQ,hQj⟩ := actualRemote_fixedAxis_phase_jets hδ hO hR hcR hΨ hflat e T u hK hdom
  obtain ⟨A,hA,hAj⟩ := actualRemote_weighted_symbol_jets e T u hu.le (Module.finrank ℝ M)
    β hβ hK ρ hKR
  obtain ⟨C,hC,H⟩ := remoteAxis_comp_phase_decay u hu U L hU hL hρ hc A
    (fun j => Q (j+1)) hA (fun j => hQ (j+1)) J
  refine ⟨C,hC,fun p hp a ha r d W hW hjets => ?_⟩
  let P := fun v : RemoteAxisSpace n => fixedFrameZoomScalar Ψ e T (p.1,p.2,v)
  let F := fun v : RemoteAxisSpace n =>
    (((β (p,gnomonicChart e T v) * remoteDensity (Module.finrank ℝ M) v : ℝ) : ℂ) *
      a (gnomonicChart e T v))
  have hP : ContDiffOn ℝ ∞ P (ball (0:RemoteAxisSpace n) ρ) :=
    (fixedFrameZoom_contDiff_slice hδ hO hR hcR hΨ hflat hSphere
      (hends p hp).1 p.2 (hends p hp).2 e T he ho).contDiffOn
  have hchart : ContDiff ℝ ∞ (gnomonicChart e T) := gnomonicChart_contDiff e T
  have hden : ContDiff ℝ ∞ (remoteDensity (Module.finrank ℝ M) : RemoteAxisSpace n → ℝ) := by
    have hq : ContDiff ℝ ∞ (fun v : RemoteAxisSpace n => 1+‖v‖^2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    exact ((hq.sqrt (fun v => by positivity)).inv (fun v => (Real.sqrt_pos.2 (by positivity)).ne')).pow _
  have hF : ContDiff ℝ ∞ F :=
    (Complex.ofRealLI.contDiff.comp ((hβ.comp (contDiff_const.prodMk hchart)).mul hden)).mul (ha.comp hchart)
  have hS : Function.support F ⊆ closedBall (0:RemoteAxisSpace n) (ρ/3) := by
    intro v hv
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    apply hsupp p hp v
    intro h
    exact hv (by simp [F,h])
  apply H P F r d W hW hP hF hS
    (fun v hv => hfloor p hp v (ball_subset_closedBall hv))
  · intro y hy t ht j hj
    let z := ((p,U y),t)
    have hz : z ∈ K := ⟨⟨hp,⟨y,hy,rfl⟩⟩,ht⟩
    have h := hAj (fun _ => a) (fun _ => ha) hW j z hz
      (fun i hi => hjets _ (mem_closedBall.mpr (by rw [dist_zero_right]; exact hKR z hz)) i (hi.trans hj))
    simpa only [z,F,remoteDensity,hL,add_comm (U y)] using h
  · intro y hy t ht j _ _
    let z := ((p,U y),t)
    have hz : z ∈ K := ⟨⟨hp,⟨y,hy,rfl⟩⟩,ht⟩
    simpa only [z,P,hL,add_comm (U y)] using hQj j z hz


end
end Falconer
