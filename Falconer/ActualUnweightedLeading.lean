import Falconer.ActualNearUniformBudget
import Falconer.ActualShellInverseFamily
import Falconer.ActualMorseAngularCutoff

/-! Separate the parameter cutoff from the operators before inversion.
The leading weight is the true unweighted chart density, not the
possibly vanishing weight of a parameter partition. -/
open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace BigOperators
noncomputable section
namespace Falconer
open Classical

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem actual_gnomonic_density_leading
    (d : ℕ) (m : PartialHomeomorph (P × E) (P × E))
    (b : P → E) (x : P) {r : ℝ} (hr : 0 < r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:E) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:E) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × E)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:E) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W) :
    let q := fun z : P × E => b z.1 + (m.symm z).2
    let k := fun p : P => actualMorseChartDensity d q (p,0)
    ContDiffOn ℝ ∞ k (ball x r) ∧ (∀ p ∈ ball x r, 0 < k p) ∧
    (∀ K ⊆ ball x r, IsCompact K → ∃ c > (0:ℝ), ∀ p ∈ K, c ≤ k p) := by
  dsimp only
  let q := fun z : P × E => b z.1 + (m.symm z).2
  let k := fun p : P => actualMorseChartDensity d q (p,0)
  have hd := actualMorse_translatedInverse_density_smooth d m b
    (isOpen_ball.prod isOpen_ball) hW hD hm hmW hforward hpres hb
    (fun z hz => hz.1)
  have hk : ContDiffOn ℝ ∞ k (ball x r) :=
    hd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp => ⟨hp,mem_ball_self (by linarith)⟩)
  have hpos (p : P) (hp : p ∈ ball x r) : 0 < k p := by
    apply gnomonicMorseDensity_pos
    change (fderiv ℝ (fun v => b p + (m.symm (p,v)).2) 0).det ≠ 0
    rw [fderiv_const_add]
    exact actualMorse_inverseFiber_det_ne_zero m (isOpen_ball.prod isOpen_ball)
      hW hD hm hmW hforward hpres (p,0) ⟨hp,mem_ball_self (by linarith)⟩
  refine ⟨hk,hpos,?_⟩
  intro K hK hKc
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hKc.exists_isMinOn hne (hk.continuousOn.mono hK)
    exact ⟨k p,hpos p (hK hp),fun z hz => hmin hz⟩
  · exact ⟨1,zero_lt_one,fun p hp => (hne ⟨p,hp⟩).elim⟩

/-- Constant scalar multiplication commutes with each word on its local
smoothness collar, including scalar zero. -/
theorem directionalWord_const_smul_on {I : Type*} (axis : I → E → E)
    {U : Set E} (hU : IsOpen U) (haxis : ∀ i, ContDiffOn ℝ ∞ (axis i) U)
    (w : List I) (f : E → ℂ) (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) :
    EqOn (directionalWord axis w (fun v => c • f v))
      (fun v => c • directionalWord axis w f v) U := by
  induction w with
  | nil => intro v hv; rfl
  | cons i w ih =>
    intro v hv
    have he : directionalWord axis w (fun v => c • f v) =ᶠ[𝓝 v]
        fun v => c • directionalWord axis w f v :=
      mem_of_superset (hU.mem_nhds hv) fun q hq => ih hq
    have hd : DifferentiableAt ℝ (directionalWord axis w f) v :=
      ((contDiffOn_directionalWord axis hU haxis w f hf).contDiffAt
        (hU.mem_nhds hv)).differentiableAt (by simp)
    change fderiv ℝ (directionalWord axis w (fun v => c • f v)) v (axis i v) =
      c • fderiv ℝ (directionalWord axis w f) v (axis i v)
    rw [he.fderiv_eq, fderiv_const_smul hd]
    rfl

/-- The genuine plateau suffices for extracting the outer parameter
weight from every Gaussian coefficient of the actual extended symbol. -/
theorem actualNear_plateau_word_factor (q : E → E) (A : E → ℝ)
    (c : ℝ) (k : E → ℝ) (a F : E → ℂ)
    {r : ℝ} (hr : 0 < r) (hplat : ∀ v ∈ closedBall (0:E) r, A (q v) = c)
    (hF : ∀ z ∈ ball (0:E) r, F z = k z • (A (q z) • a (q z)))
    (hsmooth : ContDiffOn ℝ ∞ (fun v => k v • a (q v)) (ball 0 r))
    (n : ℕ) (v : Fin n → E) :
    gaussianDirectionWord F n v 0 =
      c • gaussianDirectionWord (fun z => k z • a (q z)) n v 0 := by
  let f := fun z => k z • a (q z)
  have he : EqOn F (fun z => c • f z) (ball 0 r) := by
    intro z hz
    rw [hF z hz,hplat z (ball_subset_closedBall hz)]
    simp only [f,Complex.real_smul]; ring
  rw [gaussianDirectionWord_list,
    EqOn_directionalWord _ _ isOpen_ball he (mem_ball_self hr)]
  have hh := directionalWord_const_smul_on (fun i : E => fun _ => i)
    (U := ball 0 r) isOpen_ball (fun _ => contDiffOn_const)
    (List.ofFn v) f hsmooth c (mem_ball_self hr)
  rw [hh, ← gaussianDirectionWord_list]

/-- The extracted scalar commutes with the finite Gaussian polynomial,
for either signed scalar coefficient sequence. -/
theorem actualNear_trace_factor {ι : Type*} [Fintype ι]
    (q : E → E) (A : E → ℝ) (c : ℝ) (k : E → ℝ) (a F : E → ℂ)
    {r : ℝ} (hr : 0 < r) (hplat : ∀ v ∈ closedBall (0:E) r, A (q v) = c)
    (hF : ∀ z ∈ ball (0:E) r, F z = k z • (A (q z) • a (q z)))
    (hsmooth : ContDiffOn ℝ ∞ (fun v => k v • a (q v)) (ball 0 r))
    (basis : OrthonormalBasis ι ℝ E) (C : ℕ → ℂ) (J : ℕ) :
    (∑ j ∈ Finset.range J, C j *
      ∑ σ : Fin j → ι, gaussianDirectionWord F (j+j) (repeatedBasisDirections basis σ) 0) =
      c • (∑ j ∈ Finset.range J, C j *
        ∑ σ : Fin j → ι, gaussianDirectionWord (fun z => k z • a (q z))
            (j+j) (repeatedBasisDirections basis σ) 0) := by
  classical
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [actualNear_plateau_word_factor q A c k a F hr hplat hF hsmooth,
    ← Finset.smul_sum]
  rw [mul_smul_comm]

section Cutoff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [HasContDiffBump V]

/-- Preserve the exact product of the parameter weight and a fixed
target bump, not merely its plateau values. -/
theorem actual_morse_centered_cutoff_factor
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
    ∃ (β : ContDiffBump (0:V)) (A : P × V → ℝ), β.rIn = r ∧ β.rOut = 2*r ∧
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      tsupport A ⊆ m.symm '' (tsupport c ×ˢ closedBall (0:V) (2*r)) ∧
      (∀ p ∈ ball x r, ∀ v ∈ ball (0:V) (3*r),
        A (m.symm (p,v)) = c p * β v) ∧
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
  refine ⟨β,A,rfl,rfl,hA,hAc,hAs,?_,?_⟩
  · intro p hp v hv
    have hpv : (p,v) ∈ D := ⟨hp,hv⟩
    rw [hAe _ ⟨(p,v),hpv,rfl⟩,hparam _ hpv]
    change c p * β ((m (m.symm (p,v))).2) = _
    rw [m.right_inv (hD hpv)]
  · intro p hp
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

theorem actual_morse_shifted_cutoff_factor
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
    ∃ (β : ContDiffBump (0:V)) (A : P × V → ℝ), β.rIn = r ∧ β.rOut = 2*r ∧
      ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      tsupport A ⊆ shift '' (m.symm '' (tsupport c ×ˢ closedBall (0:V) (2*r))) ∧
      (∀ p ∈ ball x r, ∀ v ∈ ball (0:V) (3*r),
        A (shift (m.symm (p,v))) = c p * β v) ∧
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
  obtain ⟨β,C,hβ,hβout,hC,hCc,hCs,hCp,hCnear⟩ := actual_morse_centered_cutoff_factor x hr m c hc hcs hcs' hD hm hW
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
  refine ⟨β,A,hβ,hβout,hA,hAc,hAs,?_,?_⟩
  · intro p hp v hv
    have hpt : (p,v) ∈ ball x r ×ˢ ball (0:V) (3*r) := ⟨hp,hv⟩
    obtain ⟨he,hbp⟩ := hparam _ hpt
    rw [hAe _ ⟨he.symm ▸ hbp,mem_univ _⟩,Function.comp_apply,hright]
    exact hCp p hp v hv
  · intro p hp
    have hbp := (hparam (p,0) ⟨hp,mem_ball_self (by linarith)⟩).2
    have hpu : (p,b p) ∈ U := ⟨hbp,mem_univ _⟩
    have ht := (hunshift.continuousOn.continuousAt (hU.mem_nhds hpu)).tendsto
    have he : unshift (p,b p) = (p,0) := by simp [unshift]
    rw [he] at ht
    filter_upwards [hU.mem_nhds hpu, ht.eventually (hCnear p hp)] with z hz hnear
    rw [hAe z hz]
    exact hnear

/-- Exact factorization after the actual chart transport. The source
symbol need not be even and need not be conjugated on the reflected cap. -/
theorem actualNear_bump_amplitude_factor [HasContDiffBump E] (q : E → E) (A : E → ℝ)
    (c : ℝ) (k : E → ℝ) (a : E → ℂ)
    (β : ContDiffBump (0:E)) {r : ℝ} (hr : 0 < r) (hOut : β.rOut = 2*r)
    (hA : ∀ v ∈ ball (0:E) (3*r), A (q v) = c * β v) :
    (fun v : E => if v ∈ ball (0:E) (3*r) then k v • (A (q v) • a (q v)) else 0) =
      fun v => c • (k v • (β v • a (q v))) := by
  classical
  funext v
  by_cases hv : v ∈ ball (0:E) (3*r)
  · rw [if_pos hv,hA v hv,mul_smul,smul_comm (k v) c]
  · have hdist : β.rOut ≤ dist v 0 := by
      rw [hOut]
      have h := le_of_not_gt (show ¬dist v 0 < 3*r from hv)
      linarith
    simp [hv,β.zero_of_le_dist hdist]

end Cutoff

section HemisphereFactored
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] [CompleteSpace E]
theorem actual_morse_two_angular_cutoffs_factor [HasContDiffBump E] [HasContDiffBump A]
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
    ∃ (β : ContDiffBump (0:A)) (C : P × A → ℝ) (plus minus : P × E → ℝ),
      β.rIn = r ∧ β.rOut = 2*r ∧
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
      (∀ p ∈ ball x r, ∀ v ∈ ball (0:A) (3*r), C (shift (m.symm (p,v))) = c p * β v) ∧
      (∀ p ∈ ball x r, ∀ᶠ z in 𝓝 (p,gnomonicChart e T (b p)), plus z = c z.1 ∧ minus z = 0) ∧
      (∀ p ∈ ball x r, ∀ᶠ z in 𝓝 (p,-gnomonicChart e T (b p)), plus z = 0 ∧ minus z = c z.1) ∧
      (∀ z, z.1 ∉ tsupport c → plus z = 0 ∧ minus z = 0) := by
  dsimp only
  obtain ⟨β,C,hβ,hβout,hC,hCs,hCss,hCp,hCn⟩ := actual_morse_shifted_cutoff_factor x hr m c hc hcs hcs' hD hm hW hB b hb hparam hsec hbase
  obtain ⟨plus,minus,hp,hn,hps,hns,hrf,hp0,hn0,hpc,hnc,hpn,hProj⟩ :=
    exists_gnomonic_ambient_cutoff e T he ho C hC hCs
  refine ⟨β,C,plus,minus,hβ,hβout,hC,hCs,hCss,hp,hn,hps,hns,hrf,hp0,hn0,hpc,hnc,?_,hCp,
    fun p hp' => hpn p (b p) c (hCn p hp'),fun p hp' => ?_,?_⟩
  · intro p hp v hv
    rw [hCp p hp v (closedBall_subset_ball (by linarith) hv)]
    have hv' : v ∈ closedBall (0:A) β.rIn := by rwa [hβ]
    rw [β.one_of_mem_closedBall hv',mul_one]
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


end HemisphereFactored

section Inversion
variable {V I ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype I] [Fintype ι]

/-- Invert only the unweighted density.  The local cutoff is applied to
the final cancellation result; it is not an invertible coefficient. -/
theorem actualUnweighted_frozen_cancel (axis : I → E)
    (a : V → I → E → ℝ) (k : E → ℝ) (x : E) (basis : OrthonormalBasis ι ℝ V)
    (hk : 0 < k x) (χ : ℝ) {J n : ℕ} (hn : n < J)
    (f : SchwartzMap E ℂ) :
    χ • frozenWordEval (frozenSchwartzAxis axis)
      (PowerSeries.coeff (FrozenWord I) n
        (ShellInverse.jet J (frozenMorseSeries axis a k x basis) *
          ShellInverse.jet J (ShellInverse.inverse (frozenMorseSeries axis a k x basis)
            (frozenWordScalarUnit I (actualLeadingUnit k x))))) f =
      if n = 0 then χ • f else 0 := by
  have hne : (k x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have he : actualLeadingUnit k x = Units.mk0 _ hne := by simp [actualLeadingUnit,hne]
  rw [he, frozenMorseSeries_cancel axis a k x basis hne hn f]
  split_ifs <;> simp

/-- One local unweighted scalar leading coefficient, smooth inverse
frequency words and exact finite cancellation with arbitrary outer weight.
The smoothness assumptions are only on the chart collar. -/
theorem actualUnweighted_inverse_family (axis : I → E) {U : Set E}
    (hU : IsOpen U) {a : V → I → E → ℝ}
    (ha : ∀ v i, ContDiffOn ℝ ∞ (a v i) U)
    {k : E → ℝ} (hk : ContDiffOn ℝ ∞ k U)
    {A : Set P} {c : P → E} (hc : ContDiffOn ℝ ∞ c A) (hmap : MapsTo c A U)
    (hpos : ∀ p ∈ A, 0 < k (c p))
    (basis : OrthonormalBasis ι ℝ V) :
    let S := fun p => frozenMorseSeries axis a k (c p) basis
    let B := fun p => ShellInverse.inverse (S p)
      (frozenWordScalarUnit I (actualLeadingUnit (k ∘ c) p))
    (∀ j, SmoothFrozenFamily A (fun p => PowerSeries.coeff (FrozenWord I) j (B p))) ∧
    (∀ p j, PowerSeries.coeff (FrozenWord I) j (B p) ∈ frozenWordOrder I (2*j)) ∧
    (∀ p ∈ A, ∀ (χ : ℝ) (J n : ℕ), n < J → ∀ f : SchwartzMap E ℂ,
      χ • frozenWordEval (frozenSchwartzAxis axis)
        (PowerSeries.coeff (FrozenWord I) n (ShellInverse.jet J (S p) *
          ShellInverse.jet J (B p))) f = if n = 0 then χ • f else 0) := by
  dsimp only
  refine ⟨fun j => smoothFrozen_actualInverseSeries axis hU ha hk hc hmap
    (fun p hp => Complex.ofReal_ne_zero.mpr (hpos p hp).ne') basis j, ?_, ?_⟩
  · intro p j
    exact actualInverseSeries_local_order axis hU ha hk (c p) basis
      (actualLeadingUnit (k ∘ c) p) j
  · intro p hp χ J n hn f
    simpa only [actualLeadingUnit,Function.comp_apply] using
      actualUnweighted_frozen_cancel axis a k (c p) basis (hpos p hp) χ hn f

end Inversion
end Falconer
