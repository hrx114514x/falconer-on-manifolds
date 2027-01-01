import Falconer.FixedDirectionCover
import Falconer.FixedFrameZoom
import Falconer.ActualMorseCritical
import Falconer.FixedFrameStationaryDistance

open Set Metric
open scoped ContDiff InnerProductSpace
namespace Falconer

/-- Common positive threshold on a finite index set, including the empty
case. Unlike an infimum construction this needs no nonempty hypothesis. -/
theorem finite_positive_threshold {I : Type*} (S : Finset I) (f : I → ℝ)
    (hf : ∀ i ∈ S, 0 < f i) :
    ∃ t > (0 : ℝ), ∀ i ∈ S, t ≤ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨t,ht,htS⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨min t (f i),lt_min ht (hf i (Finset.mem_insert_self _ _)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (htS j hj)

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- Compact segments crossed with the fixed compact coordinate balls admit
one common zoom window for every frame in a finite family. -/
theorem finite_fixedFrameZoom_uniform_hessian [ProperSpace V]
    {I : Type*} (S : Finset I) (e : I → E) (T : I → V →ₗᵢ[ℝ] E)
    (r : I → ℝ) (he : ∀ i ∈ S, ‖e i‖ = 1)
    (ho : ∀ i ∈ S, ∀ z, ⟪e i,T i z⟫_ℝ = 0)
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {K : Set (FixedFrameSegment E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ R ∧ p.1 + p.2.1 • p.2.2 ∈ R)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ a, |a| < ε → ∀ i ∈ S, ∀ p ∈ K,
      ∀ z ∈ closedBall (0 : V) (r i),
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ (e i) (T i) a p) z -
        fderiv ℝ (fixedFrameGradient (e i) (T i) p.2.2) z‖ < η := by
  classical
  have H (i : I) (hi : i ∈ S) :=
    fixedFrameZoom_hessian_uniform_flat hδ hO hR hcR hΨ hflat hSphere
      (e i) (T i) (he i hi) (ho i hi)
      (hK.prod (isCompact_closedBall (0 : V) (r i)))
      (fun p hp => hends p.1 hp.1) hη
  choose b hb hbound using fun i : ↑S => H i.1 i.2
  obtain ⟨ε,hε,hle⟩ := finite_positive_threshold S.attach b
    (fun i _ => hb i)
  refine ⟨ε,hε,fun a ha i hi p hp z hz => ?_⟩
  exact hbound ⟨i,hi⟩ a (ha.trans_le (hle ⟨i,hi⟩ (Finset.mem_attach _ _))) (p,z) ⟨hp,hz⟩

/-- Strengthen the finite direction cover with numerical margins so that the
near-critical cap of one common radius can be embedded in the chosen frame
independently of the displacement direction. -/
theorem exists_finite_fixed_direction_cover_margins (n : ℕ)
    [Fact (Module.finrank ℝ E = n+1)] {η : ℝ} (hη : 0 < η) :
    ∃ (S : Finset (sphere (0 : E) 1))
      (T : sphere (0 : E) 1 → EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E)
      (R ρ : sphere (0 : E) 1 → ℝ) (b : ℝ),
      0 < b ∧
      (∀ w : E, ‖w‖ = 1 → ∃ q ∈ S, w ∈ ball q.1 (ρ q / 2)) ∧
      ∀ q ∈ S, 0 < R q ∧ 0 < ρ q ∧ b ≤ ρ q ∧ ρ q ≤ 1/4 ∧ ρ q ≤ R q / 4 ∧
        (∀ u, ⟪q.1,T q u⟫_ℝ = 0) ∧ (∀ v, ⟪q.1,v⟫_ℝ = 0 → ∃ u, T q u = v) ∧
        ∀ θ ∈ closedBall q.1 (ρ q / 2),
          b + ‖θ-q.1‖ ≤ 1/2 ∧ (8/7 : ℝ)*(b + ‖θ-q.1‖) < R q ∧
          ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R q),
            ‖fderiv ℝ (fixedFrameGradient q.1 (T q) θ) z + 1‖ < η := by
  classical
  have hn (w : E) : w ∈ sphere (0 : E) 1 ↔ ‖w‖ = 1 := by rw [mem_sphere,dist_zero_right]
  choose T ho ht using fun q : sphere (0 : E) 1 =>
    exists_transverse_euclidean_frame n q.1 ((hn _).mp q.2)
  choose R hR W hW hqW hbound using fun q : sphere (0 : E) 1 =>
    exists_fixedFrame_hessian_direction_patch q.1 (T q) ((hn _).mp q.2) (ho q) hη
  choose α hα hαW using fun q : sphere (0 : E) 1 => Metric.isOpen_iff.mp (hW q) q.1 (hqW q)
  let ρ := fun q => min (α q) (min (1/4 : ℝ) (R q/4))
  have hρ (q) : 0 < ρ q := lt_min (hα q) (lt_min (by norm_num) (div_pos (hR q) (by norm_num)))
  have hcover : sphere (0 : E) 1 ⊆ ⋃ q : sphere (0 : E) 1, ball q.1 (ρ q / 2) := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,mem_ball_self (half_pos (hρ _))⟩
  obtain ⟨S,hS⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover
    (fun q : sphere (0 : E) 1 => ball q.1 (ρ q / 2)) (fun _ => isOpen_ball) hcover
  obtain ⟨b,hb,hbS⟩ := finite_positive_threshold S ρ (fun q _ => hρ q)
  refine ⟨S,T,R,ρ,b,hb,?_,?_⟩
  · intro w hw
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hS ((hn _).mpr hw))
    obtain ⟨hqS,hwq⟩ := mem_iUnion.mp hq
    exact ⟨q,hqS,hwq⟩
  · intro q hq
    have hρ₁ : ρ q ≤ (1/4 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    have hρR : ρ q ≤ R q/4 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨hR q,hρ q,hbS q hq,hρ₁,hρR,ho q,ht q,fun θ hθ => ?_⟩
    have hnorm : ‖θ-q.1‖ ≤ ρ q/2 := by simpa only [mem_closedBall,dist_eq_norm] using hθ
    have hθW : θ ∈ W q := hαW q (by
      rw [mem_ball,dist_eq_norm]
      exact hnorm.trans_lt ((half_lt_self (hρ q)).trans_le (min_le_left _ _)))
    exact ⟨by linarith [hbS q hq],by linarith [hbS q hq,hR q],hbound q θ hθW⟩


/-- A chart slice is jointly inherited from the smooth blown-up phase,
even when the displacement is unrelated to the pole. -/
theorem fixedFrameZoom_contDiff_slice
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ a : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (ha : a ∈ Ioo (-δ) δ) (p : FixedFrameSegment E)
    (hp : p.1 ∈ R ∧ p.1 + p.2.1 • p.2.2 ∈ R)
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) :
    ContDiff ℝ ∞ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) := by
  obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  let M : V → ℝ × AngularSegmentInput E :=
    fun u => (a,((gnomonicChart e T u,p.1),p.2))
  have hM : ContDiff ℝ ∞ M :=
    contDiff_const.prodMk (((gnomonicChart_contDiff e T).prodMk contDiff_const).prodMk contDiff_const)
  rw [← contDiffOn_univ]
  exact hZ.comp hM.contDiffOn (fun u _ =>
    ⟨ha,hSphere _ (norm_gnomonicChart e T he ho u),hp.1,hp.2⟩)

/-- A smooth fixed-frame chart with Hessian sufficiently close to minus the
identity has at most one stationary point in a convex coordinate ball. -/
theorem fixedFrameZoom_stationary_unique
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (p : FixedFrameSegment E)
    (e : E) (T : V →ₗᵢ[ℝ] E) {r : ℝ}
    (hF : ContDiff ℝ ∞ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)))
    {η : ℝ} (hη : η < 1)
    (hh : ∀ z ∈ ball (0 : V) r,
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ e T a p) z + 1‖ ≤ η)
    {b : V} (hb : b ∈ ball (0 : V) r)
    (hz : fderiv ℝ (fun u => fixedFrameZoomScalar Ψ e T (a,p,u)) b = 0) :
    ∀ u ∈ ball (0 : V) r,
      fderiv ℝ (fun v => fixedFrameZoomScalar Ψ e T (a,p,v)) u = 0 ↔ u = b := by
  have hG : ContDiff ℝ ∞ (fixedFrameZoomGradient Ψ e T a p) :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
      (hF.fderiv_right (by simp))
  have hinj : InjOn (fixedFrameZoomGradient Ψ e T a p) (ball (0 : V) r) := by
    apply injOn_of_derivative_perturbation (convex_ball (0 : V) r)
      (-ContinuousLinearMap.id ℝ V) hη (DF := fun z => fderiv ℝ (fixedFrameZoomGradient Ψ e T a p) z)
    · intro z _
      exact ((hG.differentiable (by simp)) z).hasFDerivAt.hasFDerivWithinAt
    · intro z hz'
      simpa only [sub_neg_eq_add] using hh z hz'
    · intro z
      simp only [one_mul,ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,norm_neg,le_rfl]
  intro u hu
  constructor
  · intro hzu
    apply hinj hu hb
    simp [fixedFrameZoomGradient,hzu,hz]
  · rintro rfl
    exact hz


/-- One zoom threshold suffices for all compact unit-displacement segments.
Every member lies in a fixed frame where the actual phase has exactly its
positive critical point and its antipode, including zero segment length.
Homogeneity and oddness are explicit hypotheses on the original phase. -/
theorem uniform_zoomSegment_twoCritical
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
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
    ∃ ε > (0 : ℝ), ∀ a, |a| < ε → ∀ p ∈ K, ∃ q : E, ‖q‖ = 1 ∧
      0 < zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 q ∧
      ∀ w, ‖w‖ = 1 →
        (zoomAngularGradient Ψ a ((w,p.1),(p.2.1,p.2.2)) = 0 ↔ w = q ∨ w = -q) := by
  classical
  obtain ⟨S,T,r,ρ,b,hb,hcover,hpatch⟩ :=
    exists_finite_fixed_direction_cover_margins (E := E) n (η := 1/4) (by norm_num)
  have hnorm (q : sphere (0 : E) 1) : ‖q.1‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using q.2
  obtain ⟨εH,hεH,HH⟩ := finite_fixedFrameZoom_uniform_hessian S (fun q => q.1) T r
    (fun q _ => hnorm q) (fun q hq => (hpatch q hq).2.2.2.2.2.1)
    hδ hO hR hcR hΨ hflat hSphere hK hends (η := 1/4) (by norm_num)
  let η := min (1/2 : ℝ) (b^2/8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηb : 4*η < b^2 := by
    have : η ≤ b^2/8 := min_le_right _ _
    nlinarith [sq_pos_of_ne_zero hb.ne']
  obtain ⟨εV,hεV,HV⟩ := zoomSegmentAngular_uniform_flat_value hδ hO hR hcR hΨ hflat
    hSphere hK hends hη
  obtain ⟨εG,hεG,HG⟩ := zoomSegmentAngular_uniform_flat_gradient hδ hO hR hcR hΨ hflat
    hSphere hK hends (show 0 < b/4 by positivity)
  let ε := min δ (min εH (min εV εG))
  refine ⟨ε,lt_min hδ (lt_min hεH (lt_min hεV hεG)),fun a ha p hp => ?_⟩
  have haδ : a ∈ Ioo (-δ) δ := abs_lt.mp (ha.trans_le (min_le_left _ _))
  have haH : |a| < εH := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haV : |a| < εV := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haG : |a| < εG := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q,hq,hqθ⟩ := hcover _ (hunit p hp)
  obtain ⟨hr,hρ,hbρ,hρ₁,hρr,ho,honto,hcap⟩ := hpatch q hq
  obtain ⟨hsize,hmargin,hHflat⟩ := hcap _ (ball_subset_closedBall hqθ)
  let f := zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2
  have hC : ContinuousOn f (sphere (0 : E) 1) := by
    obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
    let M : E → ℝ × AngularSegmentInput E := fun w => (a,((w,p.1),p.2))
    have hM : Continuous M := continuous_const.prodMk ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    exact hZ.continuousOn.comp hM.continuousOn (fun w hw =>
      ⟨haδ,hSphere w (by simpa only [mem_sphere,dist_zero_right] using hw),(hends p hp).1,(hends p hp).2⟩)
  obtain ⟨z,hz,hpos,hstat⟩ := exists_fixedFrameZoom_positive_root Ψ a p q.1 (T q)
    (hnorm q) (hunit p hp) ho honto hb hη₁ hηb hsize hmargin hC
    (fun w hw => (HV a haV p hp w hw).le)
  have hF := fixedFrameZoom_contDiff_slice hδ hO hR hcR hΨ hflat hSphere
    haδ p (hends p hp) q.1 (T q) (hnorm q) ho
  have hh (u) (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r q)) :
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ q.1 (T q) a p) u + 1‖ ≤ (1/2 : ℝ) := by
    have h₁ := HH a haH q hq p hp u (ball_subset_closedBall hu)
    have h₂ := hHflat u (ball_subset_closedBall hu)
    let A := fderiv ℝ (fixedFrameZoomGradient Ψ q.1 (T q) a p) u
    let B := fderiv ℝ (fixedFrameGradient q.1 (T q) p.2.2) u
    change ‖A + 1‖ ≤ _
    calc
      ‖A + 1‖ = ‖(A-B)+(B+1)‖ := by congr 1; abel
      _ ≤ ‖A-B‖+‖B+1‖ := norm_add_le _ _
      _ ≤ 1/2 := by linarith
  have huniq := fixedFrameZoom_stationary_unique Ψ a p q.1 (T q) hF
    (show (1/2 : ℝ) < 1 by norm_num) hh hz hstat
  refine ⟨gnomonicChart q.1 (T q) z,norm_gnomonicChart q.1 (T q) (hnorm q) ho z,hpos,?_⟩
  exact zoomSegmentAngular_twoCritical_of_fixedCap hδ hO hR hcR hΨ hflat hSphere
    (hinv a haδ) (hodd a haδ) haδ (hends p hp).1 (hends p hp).2
    (hnorm q) (hunit p hp) (T q) ho honto hb hz hsize hmargin
    (fun w hw => (HG a haG p hp w hw).le) huniq

/-- The finite-frame stationary witnesses and quantitative Hessian bounds
are exposed for the ensuing local Morse chart construction. -/
theorem uniform_zoomSegment_fixedFrame_witness
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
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
    (hunit : ∀ p ∈ K, ‖p.2.2‖ = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ < 1) :
    ∃ (S : Finset (sphere (0 : E) 1))
      (T : sphere (0 : E) 1 → EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] E)
      (r ρ : sphere (0 : E) 1 → ℝ) (b ε : ℝ),
      0 < b ∧ 0 < ε ∧ ε ≤ δ ∧
      (∀ q ∈ S, 0 < r q ∧ 0 < ρ q ∧
        (∀ u, ⟪q.1,T q u⟫_ℝ = 0) ∧ (∀ v, ⟪q.1,v⟫_ℝ = 0 → ∃ u,T q u = v)) ∧
      ∀ a, |a| < ε → ∀ p ∈ K, ∃ q ∈ S,
        p.2.2 ∈ ball q.1 (ρ q/2) ∧ ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r q),
          0 < fixedFrameZoomScalar Ψ q.1 (T q) (a,p,z) ∧
          fderiv ℝ (fun u => fixedFrameZoomScalar Ψ q.1 (T q) (a,p,u)) z = 0 ∧
          (∀ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r q),
            ‖fderiv ℝ (fixedFrameZoomGradient Ψ q.1 (T q) a p) u + 1‖ < κ) ∧
          (∀ w, ‖w‖ = 1 → (zoomAngularGradient Ψ a ((w,p.1),(p.2.1,p.2.2)) = 0 ↔
            w = gnomonicChart q.1 (T q) z ∨ w = -gnomonicChart q.1 (T q) z)) ∧
          (∀ w, ‖w‖ = 1 → zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2 w ≤
            fixedFrameZoomScalar Ψ q.1 (T q) (a,p,z)) := by
  classical
  obtain ⟨S,T,r,ρ,b,hb,hcover,hpatch⟩ :=
    exists_finite_fixed_direction_cover_margins (E := E) n (η := κ/2) (half_pos hκ)
  have hnorm (q : sphere (0 : E) 1) : ‖q.1‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using q.2
  obtain ⟨εH,hεH,HH⟩ := finite_fixedFrameZoom_uniform_hessian S (fun q => q.1) T r
    (fun q _ => hnorm q) (fun q hq => (hpatch q hq).2.2.2.2.2.1)
    hδ hO hR hcR hΨ hflat hSphere hK hends (η := κ/2) (half_pos hκ)
  let η := min (1/2 : ℝ) (b^2/8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηb : 4*η < b^2 := by
    have : η ≤ b^2/8 := min_le_right _ _
    nlinarith [sq_pos_of_ne_zero hb.ne']
  obtain ⟨εV,hεV,HV⟩ := zoomSegmentAngular_uniform_flat_value hδ hO hR hcR hΨ hflat
    hSphere hK hends hη
  obtain ⟨εG,hεG,HG⟩ := zoomSegmentAngular_uniform_flat_gradient hδ hO hR hcR hΨ hflat
    hSphere hK hends (show 0 < b/4 by positivity)
  let ε := min δ (min εH (min εV εG))
  refine ⟨S,T,r,ρ,b,ε,hb,lt_min hδ (lt_min hεH (lt_min hεV hεG)),min_le_left _ _,?_,fun a ha p hp => ?_⟩
  · intro q hq
    obtain ⟨hr,hρ,_,_,_,ho,honto,_⟩ := hpatch q hq
    exact ⟨hr,hρ,ho,honto⟩
  have haδ : a ∈ Ioo (-δ) δ := abs_lt.mp (ha.trans_le (min_le_left _ _))
  have haH : |a| < εH := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have haV : |a| < εV := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haG : |a| < εG := ha.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨q,hq,hqθ⟩ := hcover _ (hunit p hp)
  obtain ⟨hr,hρ,hbρ,hρ₁,hρr,ho,honto,hcap⟩ := hpatch q hq
  obtain ⟨hsize,hmargin,hHflat⟩ := hcap _ (ball_subset_closedBall hqθ)
  let f := zoomSegmentAngular Ψ a p.1 p.2.1 p.2.2
  have hC : ContinuousOn f (sphere (0 : E) 1) := by
    obtain ⟨_,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
    let M : E → ℝ × AngularSegmentInput E := fun w => (a,((w,p.1),p.2))
    have hM : Continuous M := continuous_const.prodMk ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    exact hZ.continuousOn.comp hM.continuousOn (fun w hw =>
      ⟨haδ,hSphere w (by simpa only [mem_sphere,dist_zero_right] using hw),(hends p hp).1,(hends p hp).2⟩)
  obtain ⟨z,hz,hmax,hpos,hstat,_,_⟩ := exists_fixedFrameZoom_max_stationary Ψ a p q.1 (T q)
    (hnorm q) (hunit p hp) ho honto hb hη₁ hηb hsize hmargin hC
    (fun w hw => (HV a haV p hp w hw).le)
  have hF := fixedFrameZoom_contDiff_slice hδ hO hR hcR hΨ hflat hSphere
    haδ p (hends p hp) q.1 (T q) (hnorm q) ho
  have hh (u) (hu : u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r q)) :
      ‖fderiv ℝ (fixedFrameZoomGradient Ψ q.1 (T q) a p) u + 1‖ < κ := by
    have h₁ := HH a haH q hq p hp u hu
    have h₂ := hHflat u hu
    let A := fderiv ℝ (fixedFrameZoomGradient Ψ q.1 (T q) a p) u
    let B := fderiv ℝ (fixedFrameGradient q.1 (T q) p.2.2) u
    change ‖A + 1‖ < _
    calc
      ‖A + 1‖ = ‖(A-B)+(B+1)‖ := by congr 1; abel
      _ ≤ ‖A-B‖+‖B+1‖ := norm_add_le _ _
      _ < κ := by linarith
  have huniq := fixedFrameZoom_stationary_unique Ψ a p q.1 (T q) hF
    hκ₁ (fun u hu => (hh u (ball_subset_closedBall hu)).le) hz hstat
  refine ⟨q,hq,hqθ,z,hz,hpos,hstat,hh,?_,hmax⟩
  exact zoomSegmentAngular_twoCritical_of_fixedCap hδ hO hR hcR hΨ hflat hSphere
    (hinv a haδ) (hodd a haδ) haδ (hends p hp).1 (hends p hp).2
    (hnorm q) (hunit p hp) (T q) ho honto hb hz hsize hmargin
    (fun w hw => (HG a haG p hp w hw).le) huniq

end Falconer
