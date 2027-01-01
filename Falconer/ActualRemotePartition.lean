import Falconer.UniformMorseAngularSplit
import Falconer.FixedDirectionCover
import Falconer.UniformFrameThresholds
import Falconer.OffCapProductBump
import Falconer.OffCapPartition

/-! A finite smooth localization of the compact remote support, allowing a
locally chosen chart and axis in each box without normalizing the cutoffs. -/

open Set Metric Filter
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace Falconer

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [HasContDiffBump P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [HasContDiffBump V]

/-- On a compact subset of a product, any admissible positive radius at each
point yields a finite, smooth, nonnegative telescoping partition. Each weight
is supported strictly inside its own radius neighborhood. The empty compact
set gives the empty partition. -/
theorem exists_remote_product_partition {K : Set (P × V)} (hK : IsCompact K)
    (r : K → ℝ) (hr : ∀ z, 0 < r z) :
    ∃ (N : ℕ) (center : Fin N → K) (χ : ℕ → P × V → ℝ),
      (∀ j, ContDiff ℝ ∞ (χ j)) ∧ (∀ j z, χ j z ∈ Icc 0 1) ∧
      (∀ z ∈ K, ∃ j < N, χ j z = 1) ∧
      ∀ j : Fin N, tsupport (offCapPartitionWeight χ j) ⊆
        ball (center j).1.1 (r (center j)) ×ˢ ball (center j).1.2 (r (center j)) := by
  classical
  have hc : K ⊆ ⋃ z : K, ball z.1 (r z / 2) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (hr _))⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun z : K => ball z.1 (r z / 2))
    (fun _ => isOpen_ball) hc
  let N := Fintype.card {z : K // z ∈ s}
  let e := (Fintype.equivFin {z : K // z ∈ s}).symm
  let center : Fin N → K := fun j => (e j).1
  choose χ₀ hχ₀ hχB hχone hχsup using fun j : Fin N =>
    exists_offCap_product_bump (center j).1.1 (center j).1.2 (hr (center j))
  let χ (j : ℕ) : P × V → ℝ := if h : j < N then χ₀ ⟨j,h⟩ else 0
  refine ⟨N,center,χ,?_,?_,?_,?_⟩
  · intro j
    unfold χ
    split_ifs with hj
    · exact hχ₀ _
    · exact contDiff_const
  · intro j z
    unfold χ
    split_ifs with hj
    · exact hχB _ _
    · simp
  · intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hws,hwz⟩ := mem_iUnion.mp hw
    let j := e.symm ⟨w,hws⟩
    have hj : center j = w := by simp [center,j]
    refine ⟨j,j.isLt,?_⟩
    have hjlt : (j : ℕ) < N := j.isLt
    simp only [χ,dif_pos hjlt,Fin.eta]
    apply hχone j
    rw [hj]
    change max (dist z.1 w.1.1) (dist z.2 w.1.2) < r w / 2 at hwz
    exact ⟨le_of_lt (max_lt_iff.mp hwz).1,le_of_lt (max_lt_iff.mp hwz).2⟩
  · intro j
    have hχj : χ j = χ₀ j := by simp [χ,j.isLt]
    exact (closure_mono (support_offCapPartitionWeight_subset χ j)).trans
      (by rw [hχj]; exact hχsup j)

/-- The actual weighted remote support is compact and contains the nonzero
set on the compact parameter family and sphere, even if it is empty. -/
theorem isCompact_actual_weightedRemoteSupport {C : Set P} (hC : IsCompact C)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (χ : P → ℝ) (plus minus : P × E → ℝ) :
    IsCompact (closure ((C ×ˢ sphere (0:E) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0})) := by
  exact (hC.prod (isCompact_sphere _ _)).of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_left (hC.prod (isCompact_sphere _ _)).isClosed)

/-- Integrands with a factor of the actual weighted remote amplitude decompose
exactly on the compact parameter family and sphere. No phase or derivative
bounds are imposed outside its closed remote support. -/
theorem sum_actualRemotePartition {C : Set P} {E : Type*} [NormedAddCommGroup E]
    (χ : P → ℝ) (plus minus : P × E → ℝ) (a : P × E → ℂ)
    (β : ℕ → P × E → ℝ) (N : ℕ)
    (hcover : ∀ z ∈ closure ((C ×ˢ sphere (0:E) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0}),
      ∃ j < N, β j z = 1) (z : P × E) (hz : z ∈ C ×ˢ sphere (0:E) 1) :
    ∑ j ∈ Finset.range N, (offCapPartitionWeight β j z : ℂ) *
        (((χ z.1 - plus z - minus z : ℝ) : ℂ) * a z) =
      ((χ z.1 - plus z - minus z : ℝ) : ℂ) * a z := by
  by_cases h : χ z.1 - plus z - minus z = 0
  · simp [h]
  rw [← Finset.sum_mul,← Complex.ofReal_sum,
    sum_offCapPartitionWeight_eq_one β z (hcover z (subset_closure ⟨hz,h⟩))]
  simp

/-- A positive directional slope at the center extends to a full larger
closed product, not just to the nonzero set of the amplitude. -/
theorem exists_remote_fixed_axis_closed_product {P V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (P × V)} (hD : IsOpen D) {F : P × V → ℝ}
    (hF : ContDiffOn ℝ ∞ F D) (p : P) (v u : V) (hmem : (p,v) ∈ D)
    {γ : ℝ} (hγ : 0 < γ)
    (haxis : γ ≤ fderiv ℝ (fun w => F (p,w)) v u) :
    ∃ r > (0 : ℝ), closedBall p r ×ˢ closedBall v r ⊆ D ∧
      ∀ q ∈ closedBall p r, ∀ w ∈ closedBall v r,
        γ / 2 ≤ fderiv ℝ (fun t => F (q,t)) w u := by
  let G (z : P × V) : ℝ := fderiv ℝ F z (0,u)
  have hcG : ContinuousOn G D :=
    (ContinuousLinearMap.apply ℝ ℝ (0,u)).continuous.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hD (by simp))
  have heq (z : P × V) (hz : z ∈ D) :
      fderiv ℝ (fun w => F (z.1,w)) z.2 u = G z := by
    have h := ((hF.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (F ∘ fun w => (z.1,w)) z.2 u = G z
    rw [(h.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv]
    rfl
  have hpos : γ / 2 < G (p,v) := by
    rw [← heq (p,v) hmem]
    exact (half_lt_self hγ).trans_le haxis
  have hnh : {z | γ / 2 < G z} ∩ D ∈ 𝓝 (p,v) :=
    inter_mem ((hcG.continuousAt (hD.mem_nhds hmem)).preimage_mem_nhds
      (Ioi_mem_nhds hpos)) (hD.mem_nhds hmem)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hnh
  have hprod : closedBall p (R/2) ×ˢ closedBall v (R/2) ⊆ ball (p,v) R := by
    intro z hz
    exact max_lt_iff.mpr ⟨lt_of_le_of_lt hz.1 (half_lt_self hR),
      lt_of_le_of_lt hz.2 (half_lt_self hR)⟩
  refine ⟨R/2,half_pos hR,fun z hz => (hsub (hprod hz)).2,?_⟩
  intro q hq w hw
  obtain ⟨hgap,hd⟩ := hsub (hprod (show (q,w) ∈ _ from ⟨hq,hw⟩))
  rw [heq (q,w) hd]
  exact le_of_lt hgap

/-- For the normalized segment phase itself, a nonzero tangent remote gradient
supplies a fixed chart axis with a positive slope on an entire closed product.
The parameter neighborhood also remains in the actual segment domain. -/
theorem exists_actual_remote_fixed_axis {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    (p : ZoomRemoteParameter E) (w : E) (hw : ‖w‖ = 1)
    (hp : p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1 + p.2.2.1 • p.2.2.2 ∈ R)
    (hinv : ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (p.1,(q₁,x)) = Ψ (p.1,(q₂,x)))
    {γ : ℝ} (hγ : 0 < γ) (hfloor : γ ≤ ‖zoomRemoteGradient Ψ (p,w)‖) :
    let V := EuclideanSpace ℝ (Fin n)
    ∃ (T : V →ₗᵢ[ℝ] E) (u : V) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧
      (∀ t, ⟪w,T t⟫_ℝ = 0) ∧ (∀ v, ⟪w,v⟫_ℝ = 0 → ∃ t, T t = v) ∧
      (∀ q ∈ closedBall p r, q.1 ∈ Ioo (-δ) δ ∧ q.2.1 ∈ R ∧ q.2.1 + q.2.2.1 • q.2.2.2 ∈ R) ∧
      ∀ q ∈ closedBall p r, ∀ v ∈ closedBall (0 : V) r,
        γ / 2 ≤ fderiv ℝ (fun t => fixedFrameZoomScalar Ψ w T (q.1,q.2,t)) v u := by
  dsimp only
  let V := EuclideanSpace ℝ (Fin n)
  obtain ⟨T,ho,ht⟩ := exists_transverse_euclidean_frame n w hw
  obtain ⟨hdom,hZ,_,_⟩ := zoomSegmentPhase_data hδ hO hR hcR hΨ hflat
  let A := Ioo (-δ) δ ×ˢ angularSegmentDomain O R
  have hA : IsOpen A := isOpen_Ioo.prod hdom
  let M (q : E) : ℝ × AngularSegmentInput E := (p.1,((q,p.2.1),p.2.2))
  have hM : DifferentiableAt ℝ M w := by unfold M; fun_prop
  have hMw : M w ∈ A := ⟨hp.1,hSphere w hw,hp.2.1,hp.2.2⟩
  have hf : DifferentiableAt ℝ (zoomSegmentAngular Ψ p.1 p.2.1 p.2.2.1 p.2.2.2) w :=
    ((hZ.contDiffAt (hA.mem_nhds hMw)).differentiableAt (by simp)).comp w hM
  have htan : ⟪w,zoomRemoteGradient Ψ (p,w)⟫_ℝ = 0 :=
    zoomAngularGradient_tangent hδ hO hR hcR hΨ hflat hinv hp.1 (hSphere w hw) hp.2.1 hp.2.2
  have hn : zoomRemoteGradient Ψ (p,w) ≠ 0 := by
    intro h
    rw [h,norm_zero] at hfloor
    exact (not_le_of_gt hγ) hfloor
  obtain ⟨u,hu,hd⟩ := zoomRemote_unit_axis_derivative Ψ p w T ht hf htan hn
  let D := (fixedFrameMorseInput w T) ⁻¹' A
  have hD : IsOpen D := hA.preimage (contDiff_fixedFrameMorseInput w T).continuous
  have hF := fixedFrameMorseScalar_contDiffOn hδ hO hR hcR hΨ hflat w T
    (S := D) (fun z hz => hz)
  have hzero : gnomonicChart w T (0 : V) = w := by simp [gnomonicChart]
  have hmem : (p,(0:V)) ∈ D := by
    change fixedFrameMorseInput w T (p,0) ∈ A
    simp only [fixedFrameMorseInput,hzero]
    exact hMw
  let F (v : V) := fixedFrameZoomScalar Ψ w T (p.1,p.2,v)
  have hcf := fixedFrameZoom_contDiff_slice hδ hO hR hcR hΨ hflat hSphere hp.1 p.2 hp.2 w T hw ho
  have hder : HasFDerivAt F (fderiv ℝ F 0) ((0:ℝ) • u) := by
    rw [zero_smul]
    exact (hcf.differentiable (by simp) 0).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const u
  have hcomp := hder.comp_hasDerivAt 0 hline
  have hcomp' : HasDerivAt (fun t : ℝ => F (t • u)) (fderiv ℝ F 0 u) 0 := by
    simpa [F] using hcomp
  have haxis : γ ≤ fderiv ℝ F 0 u := by
    rw [hcomp'.unique hd]
    exact hfloor
  obtain ⟨r,hr,hDprod,hgap⟩ := exists_remote_fixed_axis_closed_product hD hF p 0 u hmem hγ haxis
  refine ⟨T,u,r,hr,hu,ho,ht,?_,hgap⟩
  intro q hq
  have h := hDprod (show (q,(0:V)) ∈ _ from ⟨hq,mem_closedBall_self hr.le⟩)
  change fixedFrameMorseInput w T (q,0) ∈ A at h
  exact ⟨h.1,h.2.2.1,h.2.2.2⟩

/-- Choose chart data at each remote support point, then finitely many fixed
frames by compactness. The support of each smooth partition piece on the
unit sphere has a coordinate representative strictly inside its box. This
keeps the larger integration product independent of the frequency. -/
theorem exists_actual_remote_finite_partition {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [HasContDiffBump (ZoomRemoteParameter E)]
    (n : ℕ) [Fact (Module.finrank ℝ E = n+1)]
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ}
    (hδ : 0 < δ) (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {C : Set (ZoomRemoteParameter E)} (hC : IsCompact C)
    (hends : ∀ p ∈ C, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧ p.2.1 + p.2.2.1 • p.2.2.2 ∈ R)
    (hinv : ∀ p ∈ C, ∀ q₁ ∈ O, ∀ q₂ ∈ O, ∀ x ∈ R,
      radialNormalize q₁ = radialNormalize q₂ → Ψ (p.1,(q₁,x)) = Ψ (p.1,(q₂,x)))
    (χ : ZoomRemoteParameter E → ℝ) (plus minus : ZoomRemoteParameter E × E → ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (hfloor : ∀ z ∈ closure ((C ×ˢ sphere (0:E) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0}),
       γ ≤ ‖zoomRemoteGradient Ψ z‖) :
    let K := closure ((C ×ˢ sphere (0:E) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0})
    let V := EuclideanSpace ℝ (Fin n)
    ∃ (N : ℕ) (center : Fin N → K) (T : Fin N → V →ₗᵢ[ℝ] E)
      (u : Fin N → V) (r : Fin N → ℝ) (β : ℕ → ZoomRemoteParameter E × E → ℝ),
      (∀ j, ContDiff ℝ ∞ (β j)) ∧ (∀ j z, β j z ∈ Icc 0 1) ∧
      (∀ z ∈ K, ∃ j < N, β j z = 1) ∧
      ∀ j : Fin N,
        0 < r j ∧ ‖u j‖ = 1 ∧ ‖(center j).1.2‖ = 1 ∧
        (∀ t, ⟪(center j).1.2,T j t⟫_ℝ = 0) ∧
        (∀ q ∈ closedBall (center j).1.1 (r j), q.1 ∈ Ioo (-δ) δ ∧ q.2.1 ∈ R ∧ q.2.1 + q.2.2.1 • q.2.2.2 ∈ R) ∧
        (∀ q ∈ closedBall (center j).1.1 (r j), ∀ v ∈ closedBall (0 : V) (r j),
          γ / 2 ≤ fderiv ℝ (fun t => fixedFrameZoomScalar Ψ (center j).1.2 (T j) (q.1,q.2,t)) v (u j)) ∧
        ∀ z ∈ tsupport (offCapPartitionWeight β j), ‖z.2‖ = 1 →
          z.1 ∈ ball (center j).1.1 (r j) ∧
          ∃ v ∈ ball (0 : V) (r j/3), gnomonicChart (center j).1.2 (T j) v = z.2 := by
  classical
  dsimp only
  let K := closure ((C ×ˢ sphere (0:E) 1) ∩ {z | χ z.1 - plus z - minus z ≠ 0})
  have hK : IsCompact K := isCompact_actual_weightedRemoteSupport hC χ plus minus
  have hsub : K ⊆ C ×ˢ sphere (0:E) 1 :=
    closure_minimal inter_subset_left (hC.prod (isCompact_sphere _ _)).isClosed
  have hunit (z : K) : ‖z.1.2‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using (hsub z.2).2
  choose T u r hr hu ho ht hends' hgap using fun z : K =>
    exists_actual_remote_fixed_axis n hδ hO hR hcR hΨ hflat hSphere z.1.1 z.1.2 (hunit z)
      (hends _ (hsub z.2).1) (hinv _ (hsub z.2).1) hγ (hfloor _ z.2)
  let ρ (z : K) := min (1/4 : ℝ) (r z/8)
  have hρ (z : K) : 0 < ρ z := lt_min (by norm_num) (by linarith [hr z])
  obtain ⟨N,center,β,hβ,hβB,hcover,hsup⟩ := exists_remote_product_partition hK ρ hρ
  refine ⟨N,center,fun j => T (center j),fun j => u (center j),fun j => r (center j),β,
    hβ,hβB,hcover,fun j => ⟨hr _,hu _,hunit _,ho _,hends' _,hgap _,?_⟩⟩
  intro z hz hw
  have hz' := hsup j hz
  have hsmall : ρ (center j) ≤ r (center j)/8 := min_le_right _ _
  have hη : ρ (center j) ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  refine ⟨ball_subset_ball (by linarith [hr (center j)]) hz'.1,?_⟩
  obtain ⟨v,hv,hvnorm⟩ := exists_gnomonicCoord_of_chord (center j).1.2 (T (center j))
    (hunit _) (ho _) (ht _) hw hη (by
      have hh := mem_ball.mp hz'.2
      rw [dist_eq_norm] at hh
      exact hh.le)
  refine ⟨v,mem_ball.mpr ?_,hv⟩
  rw [dist_zero_right]
  linarith [hr (center j)]

end Falconer
