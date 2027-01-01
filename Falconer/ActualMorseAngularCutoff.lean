import Falconer.MorseTargetBump
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Falconer.GnomonicCapCoordinates
import Falconer.ReflectedMorseCap
import Falconer.MorseRemoteGap
import Falconer.ZoomRemoteGap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-! The same stationary chart supplies a fixed target bump and a compact
smooth cutoff in the original angular coordinates, without extending the
phase itself. -/
open Set Filter Metric
open scoped ContDiff Topology
namespace Falconer

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [HasContDiffBump V]

theorem actual_morse_centered_cutoff
    (x : P) {r : ℝ} (hr : 0 < r)
    (m : PartialHomeomorph (P × V) (P × V))
    (c : P → ℝ) (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c)
    (hcs' : tsupport c ⊆ ball x (r/2))
    (hD : ball x r ×ˢ ball (0 : V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0 : V) (3*r)))
    (hW : ∃ W : Set (P × V), IsOpen W ∧
      m.symm '' (ball x r ×ˢ ball (0 : V) (3*r)) ⊆ W ∧ ContDiffOn ℝ ∞ m W)
    (hparam : ∀ z ∈ ball x r ×ˢ ball (0 : V) (3*r), (m.symm z).1 = z.1)
    (hsec : ∀ p, m (p,0) = (p,0))
    (hbase : m.symm (x,0) = (x,0)) :
    ∃ A : P × V → ℝ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      tsupport A ⊆ m.symm '' (tsupport c ×ˢ closedBall (0:V) (2*r)) ∧
      (∀ p ∈ ball x r, ∀ v ∈ closedBall (0:V) r,
        A (m.symm (p,v)) = c p) ∧
      (∀ p ∈ ball x r, ∀ᶠ z in 𝓝 (p,(0:V)), A z = c z.1) := by
  let D := ball x r ×ˢ ball (0 : V) (3*r)
  let U := m.symm '' D
  have hDo : IsOpen D := isOpen_ball.prod isOpen_ball
  have hU : IsOpen U := (m.symm.isOpen_image_iff_of_subset_source hD).2 hDo
  obtain ⟨W,hWo,hUW,hfm⟩ := hW
  let F : P × V → V := fun z => (m z).2
  have hF : ContDiffOn ℝ ∞ F U := (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : P × V → V)).comp_contDiffOn (hfm.mono hUW)
  let β : ContDiffBump (0:V) := ⟨r,2*r,hr,by linarith⟩
  have hK : tsupport c ×ˢ closedBall (0:V) β.rOut ⊆ D := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    exact ⟨(ball_subset_ball (by linarith : r/2 ≤ r)) (hcs' hp),
      (closedBall_subset_ball (by change 2*r < 3*r; linarith)) hv⟩
  have hc0 : ∀ p ∉ tsupport c, c p = 0 := by
    intro p hp
    by_contra h
    exact hp (subset_closure (show p ∈ Function.support c from h))
  have hleft : ∀ z ∈ U, z.1 ∈ tsupport c → F z ∈ closedBall (0:V) β.rOut →
      m.symm (z.1,F z) = z := by
    rintro z ⟨y,hy,rfl⟩ _ _
    rw [show (m.symm y).1 = y.1 from hparam y hy]
    change m.symm (y.1,(m (m.symm y)).2) = m.symm y
    rw [m.right_inv (hD hy)]
  obtain ⟨A,hA,hAc,hAs,hAe,hplateau⟩ := exists_morse_target_pullback_cutoff hU hcs
      F m.symm hF c hc hc0 β (hm.continuousOn.mono hK)
      (fun z hz => ⟨z,hK hz,rfl⟩) hleft
  have hplate (p : P) (hp : p ∈ ball x r) (v : V) (hv : v ∈ closedBall (0:V) r) :
      A (m.symm (p,v)) = c p := by
    have hv' : (p,v) ∈ D := ⟨hp,closedBall_subset_ball (by linarith) hv⟩
    rw [hplateau _ ⟨(p,v),hv',rfl⟩,hparam _ hv']
    change (m (m.symm (p,v))).2 ∈ closedBall (0:V) r
    rwa [m.right_inv (hD hv')]
  refine ⟨A,hA,hAc,hAs,hplate,fun p hp => ?_⟩
  have hpt : (p,(0:V)) ∈ D := ⟨hp,mem_ball_self (by linarith)⟩
  let j : P → P × V := fun q => (q,0)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  let S := j ⁻¹' m.source ∩ ball x r
  have hSo : IsOpen S := (m.open_source.preimage hj).inter isOpen_ball
  have hxb : x ∈ ball x r := mem_ball_self hr
  have hxs : x ∈ S := by
    have hh := m.map_target (hD (show (x,(0:V)) ∈ D from
      ⟨hxb,mem_ball_self (by linarith)⟩))
    rw [hbase] at hh
    exact ⟨hh,hxb⟩
  have hEq : EqOn (m.symm ∘ j) j S := by
    intro q hq
    change m.symm (q,0) = (q,0)
    exact (congrArg m.symm (hsec q).symm).trans (m.left_inv hq.1)
  have hjD : MapsTo j (ball x r) D := fun q hq => ⟨hq,mem_ball_self (by linarith)⟩
  have hjc : ContinuousOn (m.symm ∘ j) (ball x r) := hm.continuousOn.comp hj.continuousOn hjD
  have hcl : closure S ∩ ball x r ⊆ S := by
    intro q hq
    have he := hEq.of_subset_closure (hjc.mono inter_subset_right)
      (hj.continuousOn) (fun y hy => ⟨subset_closure hy,hy.2⟩) inter_subset_left hq
    have hh := m.map_target (hD (hjD hq.2))
    change m.symm (j q) = j q at he
    rw [he] at hh
    exact ⟨hh,hq.2⟩
  have hsub := (convex_ball x r).isPreconnected.subset_of_closure_inter_subset
    hSo ⟨x,hxb,hxs⟩ hcl
  have heq : m.symm (p,0) = (p,0) := hEq (hsub hp)
  have hpt' : (p,(0:V)) ∈ U := ⟨(p,0),hpt,heq⟩
  have hF0 : F (p,0) = 0 := by simp [F,hsec]
  have hne : ∀ᶠ z in 𝓝 (p,(0:V)), F z ∈ ball (0:V) r :=
    ((hF.continuousOn.continuousAt (hU.mem_nhds hpt')).tendsto)
      (show ball (0:V) r ∈ 𝓝 (F (p,0)) from by rw [hF0]; exact isOpen_ball.mem_nhds (mem_ball_self hr))
  filter_upwards [hU.mem_nhds hpt',hne] with z hz hz'
  exact hplateau _ hz (ball_subset_closedBall hz')


/-- Translate the centered cutoff through the actual smooth stationary branch.
The source support is the compact translated inverse-chart image, not a
support assumption on the original angular phase. -/
theorem actual_morse_shifted_cutoff
    (x : P) {r : ℝ} (hr : 0 < r)
    (m : PartialHomeomorph (P × V) (P × V))
    (c : P → ℝ) (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c)
    (hcs' : tsupport c ⊆ ball x (r/2))
    (hD : ball x r ×ˢ ball (0 : V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0 : V) (3*r)))
    (hW : ∃ W : Set (P × V), IsOpen W ∧
      m.symm '' (ball x r ×ˢ ball (0 : V) (3*r)) ⊆ W ∧ ContDiffOn ℝ ∞ m W)
    {B : Set P} (hB : IsOpen B) (b : P → V) (hb : ContDiffOn ℝ ∞ b B)
    (hparam : ∀ z ∈ ball x r ×ˢ ball (0 : V) (3*r), (m.symm z).1 = z.1 ∧ z.1 ∈ B)
    (hsec : ∀ p, m (p,0) = (p,0))
    (hbase : m.symm (x,0) = (x,0)) :
    let shift : P × V → P × V := fun z => (z.1,b z.1 + z.2)
    ∃ A : P × V → ℝ, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      tsupport A ⊆ shift '' (m.symm '' (tsupport c ×ˢ closedBall (0:V) (2*r))) ∧
      (∀ p ∈ ball x r, ∀ v ∈ closedBall (0:V) r,
        A (shift (m.symm (p,v))) = c p) ∧
      (∀ p ∈ ball x r, ∀ᶠ z in 𝓝 (p,b p), A z = c z.1) := by
  dsimp only
  let shift : P × V → P × V := fun z => (z.1,b z.1+z.2)
  let unshift : P × V → P × V := fun z => (z.1,z.2-b z.1)
  let U := B ×ˢ (univ : Set V)
  have hU : IsOpen U := hB.prod isOpen_univ
  have hshift : ContDiffOn ℝ ∞ shift U :=
    contDiff_fst.contDiffOn.prodMk ((hb.comp contDiff_fst.contDiffOn (fun _ h => h.1)).add contDiff_snd.contDiffOn)
  have hunshift : ContDiffOn ℝ ∞ unshift U :=
    contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub (hb.comp contDiff_fst.contDiffOn (fun _ h => h.1)))
  have hleft (z : P × V) : shift (unshift z) = z := by simp [shift,unshift,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  have hright (z : P × V) : unshift (shift z) = z := by simp [shift,unshift,add_comm]
  obtain ⟨C,hC,hCc,hCs,hCp,hCnear⟩ := actual_morse_centered_cutoff x hr m c hc hcs hcs' hD hm hW
    (fun z hz => (hparam z hz).1) hsec hbase
  let K := m.symm '' (tsupport c ×ˢ closedBall (0:V) (2*r))
  have hKD : tsupport c ×ˢ closedBall (0:V) (2*r) ⊆ ball x r ×ˢ ball (0:V) (3*r) :=
    fun z hz => ⟨ball_subset_ball (by linarith : r/2 ≤ r) (hcs' hz.1), closedBall_subset_ball (by linarith) hz.2⟩
  have hKc : IsCompact K := (hcs.prod (isCompact_closedBall _ _)).image_of_continuousOn (hm.continuousOn.mono hKD)
  have hKU : K ⊆ U := by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨heq,hb'⟩ := hparam y (hKD hy)
    exact ⟨heq.symm ▸ hb',mem_univ _⟩
  have hSU : shift '' K ⊆ U := by
    rintro z ⟨y,hy,rfl⟩
    exact ⟨(hKU hy).1,mem_univ _⟩
  have hSc : IsCompact (shift '' K) := hKc.image_of_continuousOn (hshift.continuousOn.mono hKU)
  have hlocal : ContDiffOn ℝ ∞ (C ∘ unshift) U := hC.comp_contDiffOn hunshift
  have hzero : ∀ z ∈ U \ shift '' K, (C ∘ unshift) z = 0 := by
    intro z hz
    by_contra hn
    exact hz.2 ⟨unshift z,hCs (subset_closure (show unshift z ∈ Function.support C from hn)),hleft z⟩
  obtain ⟨A,hA,hAc,hAe,hAz⟩ := smooth_zero_extension_inside_compact hU hSc hSU _ hlocal hzero
  have hAs : tsupport A ⊆ shift '' K := by
    apply closure_minimal _ hSc.isClosed
    intro z hz
    by_contra hn
    by_cases hu : z ∈ U
    · exact hz ((hAe z hu).trans (hzero z ⟨hu,hn⟩))
    · exact hz (hAz z hu)
  refine ⟨A,hA,hAc,hAs,fun p hp v hv => ?_,fun p hp => ?_⟩
  · have hpt : (p,v) ∈ ball x r ×ˢ ball (0:V) (3*r) := ⟨hp,closedBall_subset_ball (by linarith) hv⟩
    obtain ⟨he,hbp⟩ := hparam _ hpt
    rw [hAe _ ⟨he.symm ▸ hbp,mem_univ _⟩,Function.comp_apply,hright]
    exact hCp p hp v hv
  · have hbp := (hparam (p,0) ⟨hp,mem_ball_self (by linarith)⟩).2
    have hpu : (p,b p) ∈ U := ⟨hbp,mem_univ _⟩
    have ht := (hunshift.continuousOn.continuousAt (hU.mem_nhds hpu)).tendsto
    have he : unshift (p,b p) = (p,0) := by simp [unshift]
    rw [he] at ht
    filter_upwards [hU.mem_nhds hpu, ht.eventually (hCnear p hp)] with z hz hnear
    rw [hAe z hz]
    exact hnear


section Hemisphere
open scoped InnerProductSpace
variable {A E : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def gnomonicAmbientCoord (e : E) (T : A →ₗᵢ[ℝ] E) (w : E) : A :=
  (⟪e,w⟫_ℝ)⁻¹ • T.toContinuousLinearMap.adjoint w

theorem gnomonicAmbientCoord_contDiffOn (e : E) (T : A →ₗᵢ[ℝ] E) :
    ContDiffOn ℝ ∞ (gnomonicAmbientCoord e T) {w | 0 < ⟪e,w⟫_ℝ} := by
  unfold gnomonicAmbientCoord
  exact ((innerSL ℝ e).contDiff.contDiffOn.inv (fun w hw => (show 0 < ⟪e,w⟫_ℝ from hw).ne')).smul
    T.toContinuousLinearMap.adjoint.contDiff.contDiffOn

theorem gnomonicAmbientCoord_chart (e : E) (T : A →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (u : A) :
    gnomonicAmbientCoord e T (gnomonicChart e T u) = u := by
  have h0 : T.toContinuousLinearMap.adjoint e = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
    exact ho v
  have h1 : T.toContinuousLinearMap.adjoint (T u) = u := by
    have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T.toContinuousLinearMap).mp T.norm_map
    exact DFunLike.congr_fun h u
  rw [gnomonicAmbientCoord,inner_gnomonicChart_pole e T he ho]
  rw [gnomonicChart, map_smul,map_add,h0,zero_add,h1,inv_inv,smul_smul]
  have hpos : 0 < Real.sqrt (1+‖u‖^2) := Real.sqrt_pos.2 (by positivity)
  rw [mul_inv_cancel₀ hpos.ne',one_smul]

/-- A compact chart support is uniformly away from the equatorial boundary. -/
theorem exists_gnomonic_support_margin (e : E) (T : A →ₗᵢ[ℝ] E)
    (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    {K : Set (P × A)} (hK : IsCompact K) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ z ∈ K, d ≤ ⟪e,gnomonicChart e T z.2⟫_ℝ := by
  let f : P × A → ℝ := fun z => ⟪e,gnomonicChart e T z.2⟫_ℝ
  have hf : Continuous f := (innerSL ℝ e).continuous.comp ((gnomonicChart_contDiff e T).continuous.comp continuous_snd)
  by_cases hne : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    have hp : 0 < f z := by change 0 < ⟪e,gnomonicChart e T z.2⟫_ℝ; rw [inner_gnomonicChart_pole e T he ho]; positivity
    exact ⟨min 1 (f z),lt_min zero_lt_one hp,min_le_left _ _,
      fun w hw => (min_le_right _ _).trans (hmin hw)⟩
  · exact ⟨1,zero_lt_one,le_rfl,fun z hz => (hne ⟨z,hz⟩).elim⟩


/-- Transfer a compactly supported source chart cutoff to a globally smooth
ambient angular cutoff. Its reflection is in the opposite hemisphere.
On the unit sphere the radial and pole cutoffs are identically one
wherever the source chart cutoff is nonzero. -/
theorem exists_gnomonic_ambient_cutoff [HasContDiffBump E]
    (e : E) (T : A →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (C : P × A → ℝ) (hC : ContDiff ℝ ∞ C) (hCs : HasCompactSupport C) :
    ∃ (plus minus : P × E → ℝ),
      ContDiff ℝ ∞ plus ∧ ContDiff ℝ ∞ minus ∧ HasCompactSupport plus ∧ HasCompactSupport minus ∧
      (∀ z, minus z = plus (z.1,-z.2)) ∧
      (∀ z, ⟪e,z.2⟫_ℝ ≤ 0 → plus z = 0) ∧
      (∀ z, 0 ≤ ⟪e,z.2⟫_ℝ → minus z = 0) ∧
      (∀ p u, plus (p,gnomonicChart e T u) = C (p,u)) ∧
      (∀ p u, minus (p,-gnomonicChart e T u) = C (p,u)) ∧
      (∀ p u, ∀ f : P → ℝ, (∀ᶠ z in 𝓝 (p,u), C z = f z.1) →
        ∀ᶠ z in 𝓝 (p,gnomonicChart e T u), plus z = f z.1 ∧ minus z = 0) ∧
      (∀ z, z.1 ∉ Prod.fst '' tsupport C → plus z = 0 ∧ minus z = 0) := by
  obtain ⟨d,hd,hd1,hmargin⟩ := exists_gnomonic_support_margin e T he ho hCs
  let H := {z : P × E | 0 < ⟪e,z.2⟫_ℝ}
  let v : P × E → P × A := fun z => (z.1,gnomonicAmbientCoord e T z.2)
  let t : P × E → ℝ := fun z => ⟪e,z.2⟫_ℝ
  have ht : ContDiff ℝ ∞ t := (innerSL ℝ e).contDiff.comp contDiff_snd
  have hH : IsOpen H := isOpen_Ioi.preimage ht.continuous
  let F := Prod.fst '' tsupport C
  have hF : IsCompact F := hCs.image continuous_fst
  let K := (F ×ˢ closedBall (0:E) 2) ∩ t ⁻¹' Ici (d/4)
  have hK : IsCompact K := (hF.prod (isCompact_closedBall _ _)).inter_right (isClosed_Ici.preimage ht.continuous)
  have hKH : K ⊆ H := by
    intro z hz
    have hz' : d/4 ≤ t z := hz.2
    exact (by linarith : 0 < t z)
  let α : ContDiffBump (0:E) := ⟨3/2,2,by norm_num,by norm_num⟩
  let β : ContDiffBump (1:ℝ) := ⟨1-d/2,1-d/4,by linarith,by linarith⟩
  let g : P × E → ℝ := fun z => C (v z) * α z.2 * β (t z)
  have hv : ContDiffOn ℝ ∞ v H := contDiff_fst.contDiffOn.prodMk
    ((gnomonicAmbientCoord_contDiffOn e T).comp contDiff_snd.contDiffOn (fun z hz => hz))
  have hg : ContDiffOn ℝ ∞ g H := ((hC.comp_contDiffOn hv).mul (α.contDiff.comp contDiff_snd).contDiffOn).mul
    (β.contDiff.comp ht).contDiffOn
  have hg0 : ∀ z ∈ H \ K, g z = 0 := by
    intro z hz
    by_cases hC' : C (v z) = 0
    · simp [g,hC']
    have hF' : z.1 ∈ F := ⟨v z,subset_closure hC',rfl⟩
    by_cases hz2 : z.2 ∈ closedBall (0:E) 2
    · have hlt : t z < d/4 := lt_of_not_ge (fun hh => hz.2 ⟨⟨hF',hz2⟩,hh⟩)
      have htd : β.rOut ≤ dist (t z) (1:ℝ) := by
        change 1-d/4 ≤ _
        rw [Real.dist_eq,abs_of_nonpos (by linarith)]
        linarith
      simp [g,β.zero_of_le_dist htd]
    · have htd : α.rOut ≤ dist z.2 0 := le_of_lt (lt_of_not_ge hz2)
      simp [g,α.zero_of_le_dist htd]
  obtain ⟨plus,hplus,hpc,hpeq,hp0⟩ := smooth_zero_extension_inside_compact hH hK hKH g hg hg0
  let neg : P × E → P × E := fun z => (z.1,-z.2)
  let minus := plus ∘ neg
  have hneg : ContDiff ℝ ∞ neg := contDiff_fst.prodMk contDiff_snd.neg
  have hmc : HasCompactSupport minus := by
    apply HasCompactSupport.of_support_subset_isCompact (hpc.image hneg.continuous)
    intro z hz
    exact ⟨neg z,subset_closure (show plus (neg z) ≠ 0 from hz),by simp [neg]⟩
  have hp0' (z : P × E) (hz : ⟪e,z.2⟫_ℝ ≤ 0) := hp0 z (not_lt_of_ge hz)
  have hm0' (z : P × E) (hz : 0 ≤ ⟪e,z.2⟫_ℝ) : minus z = 0 := by
    exact hp0' (neg z) (by change ⟪e,-z.2⟫_ℝ ≤ 0; rw [inner_neg_right]; linarith)
  have hchart (p : P) (u : A) : plus (p,gnomonicChart e T u) = C (p,u) := by
    have hpo : 0 < ⟪e,gnomonicChart e T u⟫_ℝ := by rw [inner_gnomonicChart_pole e T he ho]; positivity
    rw [hpeq _ hpo]
    change C (p,gnomonicAmbientCoord e T (gnomonicChart e T u)) * α (gnomonicChart e T u) *
      β ⟪e,gnomonicChart e T u⟫_ℝ = C (p,u)
    rw [gnomonicAmbientCoord_chart e T he ho]
    by_cases h0 : C (p,u) = 0
    · simp [h0]
    have hα : gnomonicChart e T u ∈ closedBall (0:E) α.rIn := by
      rw [mem_closedBall,dist_zero_right,norm_gnomonicChart e T he ho]; change (1:ℝ) ≤ 3/2; norm_num
    have hβ : ⟪e,gnomonicChart e T u⟫_ℝ ∈ closedBall (1:ℝ) β.rIn := by
      rw [mem_closedBall, Real.dist_eq]
      change |⟪e,gnomonicChart e T u⟫_ℝ - 1| ≤ 1-d/2
      have hlo := hmargin (p,u) (subset_closure h0)
      have hhi := real_inner_le_norm e (gnomonicChart e T u)
      rw [he,norm_gnomonicChart e T he ho u,one_mul] at hhi
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [α.one_of_mem_closedBall hα,β.one_of_mem_closedBall hβ,mul_one,mul_one]
  refine ⟨plus,minus,hplus,hplus.comp hneg,hpc,hmc,fun _ => rfl,hp0',hm0',hchart,fun p u => ?_,fun p u f hnear => ?_,?_⟩
  · simpa [minus,neg] using hchart p u
  · -- The support margin only guarantees a full plateau at nonzero
    -- weights. At any source plateau this is still enough: zero weights
    -- need no angular-factor condition.
    have hpo : 0 < ⟪e,gnomonicChart e T u⟫_ℝ := by rw [inner_gnomonicChart_pole e T he ho]; positivity
    have hzH : (p,gnomonicChart e T u) ∈ H := hpo
    have hv0 : v (p,gnomonicChart e T u) = (p,u) := by simp [v,gnomonicAmbientCoord_chart e T he ho]
    have htv := (hv.continuousOn.continuousAt (hH.mem_nhds hzH)).tendsto
    rw [hv0] at htv
    have hαn : ∀ᶠ z in 𝓝 (p,gnomonicChart e T u), z.2 ∈ ball (0:E) α.rIn := by
      apply continuous_snd.continuousAt
      apply isOpen_ball.mem_nhds
      rw [mem_ball,dist_zero_right,norm_gnomonicChart e T he ho]
      change (1:ℝ) < 3/2; norm_num
    by_cases hmem : (p,u) ∈ tsupport C
    · have hβn : ∀ᶠ z in 𝓝 (p,gnomonicChart e T u), t z ∈ ball (1:ℝ) β.rIn := by
        apply ht.continuous.continuousAt
        apply isOpen_ball.mem_nhds
        rw [mem_ball,Real.dist_eq]
        change |⟪e,gnomonicChart e T u⟫_ℝ - 1| < 1-d/2
        have hlo := hmargin (p,u) hmem
        have hhi := real_inner_le_norm e (gnomonicChart e T u)
        rw [he,norm_gnomonicChart e T he ho u,one_mul] at hhi
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      filter_upwards [hH.mem_nhds hzH,htv.eventually hnear,hαn,hβn] with z hz hn ha hb
      refine ⟨?_,hm0' z hz.le⟩
      rw [hpeq z hz]
      change C (v z) * α z.2 * β (t z) = f z.1
      rw [α.one_of_mem_closedBall (ball_subset_closedBall ha),β.one_of_mem_closedBall (ball_subset_closedBall hb),mul_one,mul_one]
      exact hn
    · have hzero : ∀ᶠ z in 𝓝 (p,u), C z = 0 := by
        filter_upwards [(isClosed_closure (s := Function.support C)).isOpen_compl.mem_nhds hmem] with z hz
        by_contra hh
        exact hz (subset_closure hh)
      filter_upwards [hH.mem_nhds hzH,htv.eventually hnear,htv.eventually hzero] with z hz hn hz0
      refine ⟨?_,hm0' z hz.le⟩
      rw [hpeq z hz]
      change C (v z) * α z.2 * β (t z) = f z.1
      rw [hz0,zero_mul,zero_mul,← hn,hz0]
  · intro z hz
    have hp (w : P × E) (hw : w.1 ∉ F) : plus w = 0 := by
      by_cases hh : w ∈ H
      · exact (hpeq w hh).trans (hg0 w ⟨hh,fun hk => hw hk.1.1⟩)
      · exact hp0 w hh
    exact ⟨hp z hz,hp (neg z) hz⟩

/-- The actual positive and negative source cutoffs are the same
parameter-weighted chart bump, evaluated on opposite angular charts.
Both plateaux are neighborhood equalities in the joint parameter-angle
product, not just pointwise equalities. -/
theorem actual_morse_two_angular_cutoffs [HasContDiffBump E] [HasContDiffBump A]
    (e : E) (T : A →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (x : P) {r : ℝ} (hr : 0 < r)
    (m : PartialHomeomorph (P × A) (P × A))
    (c : P → ℝ) (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c)
    (hcs' : tsupport c ⊆ ball x (r/2))
    (hD : ball x r ×ˢ ball (0 : A) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0 : A) (3*r)))
    (hW : ∃ W : Set (P × A), IsOpen W ∧
      m.symm '' (ball x r ×ˢ ball (0 : A) (3*r)) ⊆ W ∧ ContDiffOn ℝ ∞ m W)
    {B : Set P} (hB : IsOpen B) (b : P → A) (hb : ContDiffOn ℝ ∞ b B)
    (hparam : ∀ z ∈ ball x r ×ˢ ball (0 : A) (3*r), (m.symm z).1 = z.1 ∧ z.1 ∈ B)
    (hsec : ∀ p, m (p,0) = (p,0)) (hbase : m.symm (x,0) = (x,0)) :
    let shift : P × A → P × A := fun z => (z.1,b z.1 + z.2)
    ∃ (C : P × A → ℝ) (plus minus : P × E → ℝ),
      ContDiff ℝ ∞ C ∧ HasCompactSupport C ∧
      tsupport C ⊆ shift '' (m.symm '' (tsupport c ×ˢ closedBall (0:A) (2*r))) ∧
      ContDiff ℝ ∞ plus ∧ ContDiff ℝ ∞ minus ∧ HasCompactSupport plus ∧ HasCompactSupport minus ∧
      (∀ z, minus z = plus (z.1,-z.2)) ∧
      (∀ z, ⟪e,z.2⟫_ℝ ≤ 0 → plus z = 0) ∧
      (∀ z, 0 ≤ ⟪e,z.2⟫_ℝ → minus z = 0) ∧
      (∀ p u, plus (p,gnomonicChart e T u) = C (p,u)) ∧
      (∀ p u, minus (p,-gnomonicChart e T u) = C (p,u)) ∧
      (∀ p ∈ ball x r, ∀ v ∈ closedBall (0:A) r,
        C (shift (m.symm (p,v))) = c p) ∧
      (∀ p ∈ ball x r, ∀ᶠ z in 𝓝 (p,gnomonicChart e T (b p)), plus z = c z.1 ∧ minus z = 0) ∧
      (∀ p ∈ ball x r, ∀ᶠ z in 𝓝 (p,-gnomonicChart e T (b p)), plus z = 0 ∧ minus z = c z.1) ∧
      (∀ z, z.1 ∉ tsupport c → plus z = 0 ∧ minus z = 0) := by
  dsimp only
  obtain ⟨C,hC,hCs,hCss,hCp,hCn⟩ := actual_morse_shifted_cutoff x hr m c hc hcs hcs' hD hm hW hB b hb hparam hsec hbase
  obtain ⟨plus,minus,hp,hn,hps,hns,hrf,hp0,hn0,hpc,hnc,hpn,hProj⟩ :=
    exists_gnomonic_ambient_cutoff e T he ho C hC hCs
  refine ⟨C,plus,minus,hC,hCs,hCss,hp,hn,hps,hns,hrf,hp0,hn0,hpc,hnc,hCp,
    fun p hp' => hpn p (b p) c (hCn p hp'),fun p hp' => ?_,?_⟩
  · let neg : P × E → P × E := fun z => (z.1,-z.2)
    have hn' : Continuous neg := continuous_fst.prodMk continuous_snd.neg
    have ht := (hn'.continuousAt (x := (p,-gnomonicChart e T (b p)))).tendsto
    have heq : neg (p,-gnomonicChart e T (b p)) = (p,gnomonicChart e T (b p)) := by simp [neg]
    rw [heq] at ht
    filter_upwards [ht.eventually (hpn p (b p) c (hCn p hp'))] with z hz
    refine ⟨?_,(hrf z).trans hz.1⟩
    rw [hrf (neg z)] at hz
    simpa [neg] using hz.2

  · intro z hz
    apply hProj z
    rintro ⟨y,hy,heq⟩
    obtain ⟨w,⟨v,hv,rfl⟩,rfl⟩ := hCss hy
    have hvD : v ∈ ball x r ×ˢ ball (0:A) (3*r) :=
      ⟨ball_subset_ball (by linarith : r/2 ≤ r) (hcs' hv.1),closedBall_subset_ball (by linarith) hv.2⟩
    have he := (hparam v hvD).1
    change (m.symm v).1 = z.1 at heq
    exact hz (heq ▸ (he.symm ▸ hv.1))

end Hemisphere

/-- The same compactness argument applies to a weighted partition: the
remote term vanishes locally whenever the chosen cap equals the whole
parameter weight. -/
theorem weighted_morse_remote_floor {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [NormedAddCommGroup Y] {K : Set X} (hK : IsCompact K)
    (c plus minus : X → ℝ) (G : X → Y) (hG : ContinuousOn G K)
    (hcrit : ∀ z ∈ K, G z = 0 →
      ((∀ᶠ y in 𝓝 z, plus y = c y ∧ minus y = 0) ∨
       (∀ᶠ y in 𝓝 z, plus y = 0 ∧ minus y = c y))) :
    ∃ ε > (0:ℝ), ∀ z ∈ closure (K ∩ {z | c z - plus z - minus z ≠ 0}), ε ≤ ‖G z‖ := by
  let S := closure (K ∩ {z | c z - plus z - minus z ≠ 0})
  have hSK : S ⊆ K := closure_minimal inter_subset_left hK.isClosed
  have hSc : IsCompact S := hK.of_isClosed_subset isClosed_closure hSK
  have hpos (z : X) (hz : z ∈ S) : 0 < ‖G z‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    have hvan : ∀ᶠ y in 𝓝 z, c y - plus y - minus y = 0 := by
      rcases hcrit z (hSK hz) hzero with h | h
      · filter_upwards [h] with y hy
        simp [hy.1,hy.2]
      · filter_upwards [h] with y hy
        simp [hy.1,hy.2]
    obtain ⟨y,hy⟩ := mem_closure_iff_nhds.mp hz _ hvan
    exact hy.2.2 hy.1
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hSc.exists_isMinOn hs (hG.norm.mono hSK)
    exact ⟨‖G z‖,hpos z hz,fun y hy => hmin hy⟩
  · exact ⟨1,zero_lt_one,fun z hz => (hs ⟨z,hz⟩).elim⟩


section ActualFloor
open scoped InnerProductSpace
variable {E A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
set_option maxHeartbeats 2000000 in
/-- Actual angular gradient floor on the weighted remainder of a compact
parameter piece. The two corresponding cap cutoffs may vanish with the
parameter weight; no division by that weight is necessary. -/
theorem weighted_zoomRemote_gradient_floor
    {Ψ : ℝ × (E × E) → ℝ} {O R : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hO : IsOpen O) (hR : IsOpen R) (hcR : Convex ℝ R)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ ×ˢ (O ×ˢ R)))
    (hflat : ∀ q ∈ O, ∀ x ∈ R, Ψ (0,(q,x)) = ⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w : E, ‖w‖ = 1 → w ∈ O)
    {K : Set (ZoomRemoteParameter E)} (hK : IsCompact K)
    (hends : ∀ p ∈ K, p.1 ∈ Ioo (-δ) δ ∧ p.2.1 ∈ R ∧
      p.2.1 + p.2.2.1 • p.2.2.2 ∈ R)
    (e : E) (T : A →ₗᵢ[ℝ] E) (b : ZoomRemoteParameter E → A)
    (hcrit : ∀ p ∈ K, ∀ w : E, ‖w‖ = 1 →
      (zoomRemoteGradient Ψ (p,w) = 0 ↔
        w = gnomonicChart e T (b p) ∨ w = -gnomonicChart e T (b p)))
    (c : ZoomRemoteParameter E → ℝ) (plus minus : ZoomRemoteParameter E × E → ℝ)
    (hp : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,gnomonicChart e T (b p)), plus z = c z.1 ∧ minus z = 0)
    (hm : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,-gnomonicChart e T (b p)), plus z = 0 ∧ minus z = c z.1) :
    ∃ ε > (0 : ℝ), ∀ z ∈ closure ((K ×ˢ sphere (0 : E) 1) ∩
      {z | c z.1 - plus z - minus z ≠ 0}), ε ≤ ‖zoomRemoteGradient Ψ z‖ := by
  let M : ZoomRemoteParameter E × E → ℝ × AngularSegmentInput E :=
    fun z => (z.1.1,((z.2,z.1.2.1),z.1.2.2))
  have hM : Continuous M := (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  have hmaps : MapsTo M (K ×ˢ sphere (0 : E) 1) (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) := by
    rintro ⟨p,w⟩ hw
    have hw' : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hw.2
    exact ⟨(hends p hw.1).1,hSphere w hw',(hends p hw.1).2.1,(hends p hw.1).2.2⟩
  have hc : ContinuousOn (zoomRemoteGradient Ψ) (K ×ˢ sphere (0 : E) 1) := by
    let G : ℝ × AngularSegmentInput E → E := fun w => zoomAngularGradient Ψ w.1 w.2
    have hG : ContinuousOn G (Ioo (-δ) δ ×ˢ angularSegmentDomain O R) :=
      continuousOn_zoomAngularGradient hδ hO hR hcR hΨ hflat
    have hGM : ContinuousOn (G ∘ M) (K ×ˢ sphere (0:E) 1) := hG.comp hM.continuousOn hmaps
    exact hGM
  refine weighted_morse_remote_floor (X := ZoomRemoteParameter E × E) (Y := E)
    (K := K ×ˢ sphere (0:E) 1) (hK.prod (isCompact_sphere _ _))
    (c ∘ Prod.fst) plus minus (zoomRemoteGradient Ψ) hc ?_
  rintro ⟨p,w⟩ hw hz
  have hw' : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hw.2
  rcases (hcrit p hw.1 w hw').mp hz with h | h
  · subst w
    exact Or.inl (hp p hw.1)
  · subst w
    exact Or.inr (hm p hw.1)
end ActualFloor

end Falconer
