import Falconer.ActualMorseCoefficient
import Falconer.MorseCollarJets
import Falconer.MorseExtendedAmplitude

/-! Jointly smooth actual near angular amplitude, with uniform scaled fiber
jets on a fixed compact target rather than a separately chosen fiber bump. -/
open Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Topology FourierTransform SchwartzMap Nat
noncomputable section
namespace Falconer
open Classical

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem actualNear_joint_cutoff_support
    (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : K ⊆ ball x r)
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    (A : P × E → ℝ)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r))))
    {z : P × E} (hz : z ∈ ball x r ×ˢ ball (0:E) (3*r))
    (hne : A (z.1,b z.1 + (m.symm z).2) ≠ 0) :
    z ∈ K ×ˢ closedBall (0:E) (2*r) := by
  obtain ⟨w,⟨t,ht,rfl⟩,heq⟩ := hA (subset_closure hne)
  have htD : t ∈ ball x r ×ˢ ball (0:E) (3*r) :=
    ⟨hK ht.1, closedBall_subset_ball (by linarith) ht.2⟩
  have hfst := congrArg Prod.fst heq
  change (m.symm t).1 = z.1 at hfst
  have hp : t.1 = z.1 := (hpres t htD).symm.trans hfst
  have hv : (m.symm t).2 = (m.symm z).2 := by
    have he := congrArg Prod.snd heq
    change b (m.symm t).1 + (m.symm t).2 = b z.1 + (m.symm z).2 at he
    rw [hpres t htD, hp] at he
    exact add_left_cancel he
  have hh : m.symm t = m.symm z := Prod.ext ((hpres t htD).trans
    (hp.trans (hpres z hz).symm)) hv
  have h' := congrArg m hh
  rw [m.right_inv (hD htD),m.right_inv (hD hz)] at h'
  exact h' ▸ ht

theorem actualNear_joint_amplitude_smooth
    (d : ℕ) (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:E) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × E)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:E) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × E → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r))))
    (a : P × E → ℂ) (ha : ContDiff ℝ ∞ a) :
    let D := ball x r ×ˢ ball (0:E) (3*r)
    let q := fun z : P × E => b z.1 + (m.symm z).2
    let F := fun z => if z ∈ D then
      (actualMorseChartDensity d q z * A (z.1,q z)) • a (z.1,q z) else 0
    ContDiff ℝ ∞ F ∧ tsupport F ⊆ K ×ˢ closedBall (0:E) (2*r) := by
  classical
  dsimp only
  let D := ball x r ×ˢ ball (0:E) (3*r)
  let L := K ×ˢ closedBall (0:E) (2*r)
  let q := fun z : P × E => b z.1 + (m.symm z).2
  let f := fun z : P × E => (actualMorseChartDensity d q z * A (z.1,q z)) • a (z.1,q z)
  have hL : IsCompact L := hK.prod (isCompact_closedBall _ _)
  have hLD : L ⊆ D := Set.prod_mono hKx (closedBall_subset_ball (by linarith))
  have hDo : IsOpen D := isOpen_ball.prod isOpen_ball
  have hq : ContDiffOn ℝ ∞ q D := (hb.comp contDiffOn_fst (fun z hz => hz.1)).add hm.snd
  have hd : ContDiffOn ℝ ∞ (actualMorseChartDensity d q) D :=
    actualMorse_translatedInverse_density_smooth d m b hDo hW hD hm hmW hforward
      hpres hb (fun z hz => hz.1)
  have hf : ContDiffOn ℝ ∞ f D :=
    (hd.mul (hAs.comp_contDiffOn (contDiffOn_fst.prodMk hq))).smul
      (ha.comp_contDiffOn (contDiffOn_fst.prodMk hq))
  have hf0 : ∀ z ∈ D \ L, f z = 0 := by
    intro z hz
    have hA0 : A (z.1,q z) = 0 := by
      by_contra hn
      exact hz.2 (actualNear_joint_cutoff_support m b x hr hKx hD hpres A hA hz.1 hn)
    simp [f,hA0]
  obtain ⟨F,hFs,_,hFD,hF0⟩ := smooth_zero_extension_inside_compact hDo hL hLD f hf hf0
  have he : F = fun z => if z ∈ D then f z else 0 := by
    funext z
    by_cases hz : z ∈ D
    · simpa only [if_pos hz] using hFD z hz
    · simpa only [if_neg hz] using hF0 z hz
  change ContDiff ℝ ∞ (fun z => if z ∈ D then f z else 0) ∧ tsupport (fun z => if z ∈ D then f z else 0) ⊆ L
  rw [← he]
  refine ⟨hFs,closure_minimal ?_ hL.isClosed⟩
  intro z hz
  by_contra h
  by_cases hu : z ∈ D
  · exact hz ((hFD z hu).trans (hf0 z ⟨hu,h⟩))
  · exact hz (hF0 z hu)

/-- Uniform constants depend only on the fixed inverse collar and actual
near cutoff, not on the symbol, the scale, or the chosen fiber. -/
theorem actualNear_scaled_fiber_budget
    (d : ℕ) (m : PartialHomeomorph (P × E) (P × E)) (b : P → E)
    (x : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0 : E) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:E) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:E) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × E)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:E) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × E → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × E => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:E) (2*r)))) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ a : E → ℂ, ContDiff ℝ ∞ a →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
        (∀ v ∈ closedBall (0:E) (2*r), ∀ j ≤ N,
          ‖iteratedFDeriv ℝ j a (b p + (m.symm (p,v)).2)‖ ≤ B * S^j) →
        let g := fun v : E => b p + (m.symm (p,v)).2
        let F := fun v => if v ∈ ball (0:E) (3*r) then
          (actualMorseChartDensity d (fun z : P × E => b z.1 + (m.symm z).2) (p,v) *
            A (p,g v)) • a (g v) else 0
        ContDiff ℝ ∞ F ∧ tsupport F ⊆ closedBall (0:E) (2*r) ∧
          ∀ j ≤ N, ∀ v : E, ‖iteratedFDeriv ℝ j F v‖ ≤ (C*B)*S^j := by
  classical
  let U := ball (0:E) (3*r)
  let L := closedBall (0:E) (2*r)
  let D := ball x r ×ˢ U
  let q := fun z : P × E => b z.1 + (m.symm z).2
  let k := fun z : P × E => actualMorseChartDensity d q z * A (z.1,q z)
  have hL : IsCompact L := isCompact_closedBall _ _
  have hLU : L ⊆ U := closedBall_subset_ball (by linarith)
  have hU : IsOpen U := isOpen_ball
  have hDo : IsOpen D := isOpen_ball.prod hU
  have hLD : K ×ˢ L ⊆ D := Set.prod_mono hKx hLU
  have hq : ContDiffOn ℝ ∞ q D := (hb.comp contDiffOn_fst (fun z hz => hz.1)).add hm.snd
  have hd : ContDiffOn ℝ ∞ (actualMorseChartDensity d q) D :=
    actualMorse_translatedInverse_density_smooth d m b hDo hW hD hm hmW hforward
      hpres hb (fun z hz => hz.1)
  have hk : ContDiffOn ℝ ∞ k D :=
    hd.mul (hAs.comp_contDiffOn (contDiffOn_fst.prodMk hq))
  obtain ⟨M,hM,hMj⟩ := exists_morseCollar_fiber_jet_bound hDo hq (hK.prod hL) hLD N
  obtain ⟨T,hT,hTj⟩ := exists_morseCollar_fiber_jet_bound hDo hk (hK.prod hL) hLD N
  refine ⟨2^N*T*(N ! : ℝ)*M^N, by positivity, ?_⟩
  intro p hp a ha S B hS hB hjet
  dsimp only
  let g : E → E := fun v => q (p,v)
  let w : E → ℝ := fun v => k (p,v)
  have hmap : MapsTo (fun v : E => (p,v)) U D := fun v hv => ⟨hKx hp,hv⟩
  have hslice : ContDiff ℝ ∞ (fun v : E => (p,v)) := contDiff_const.prodMk contDiff_id
  have hg : ContDiffOn ℝ ∞ g U := hq.comp hslice.contDiffOn hmap
  have hw : ContDiffOn ℝ ∞ w U := hk.comp hslice.contDiffOn hmap
  have hzero : ∀ v ∈ U \ L, w v • a (g v) = 0 := by
    intro v hv
    have hA0 : A (p,q (p,v)) = 0 := by
      by_contra hn
      exact hv.2 (actualNear_joint_cutoff_support m b x hr hKx hD hpres A hA
        (z := (p,v)) (hmap hv.1) hn).2
    simp [w,k,hA0]
  have hq' : ∀ v ∈ L, ∀ i, 1 ≤ i → i ≤ N →
      ‖iteratedFDerivWithin ℝ i g U v‖ ≤ M^i := by
    intro v hv i hi hiN
    have hle := hMj i hiN (p,v) ⟨hp,hv⟩
    have hix : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hg.of_le hix).contDiffAt (hU.mem_nhds (hLU hv))) (hLU hv)]
    exact hle.trans (by simpa using (pow_le_pow_right₀ hM hi : M^1 ≤ M^i))
  have hw' : ∀ v ∈ L, ∀ i ≤ N, ‖iteratedFDerivWithin ℝ i w U v‖ ≤ T := by
    intro v hv i hi
    have hix : (i : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hw.of_le hix).contDiffAt (hU.mem_nhds (hLU hv))) (hLU hv)]
    exact hTj i hi (p,v) ⟨hp,hv⟩
  obtain ⟨F,hF,hFs,hFe,hFj⟩ := exists_morse_compact_amplitude_with_jets
    (V := Set.univ) hU isOpen_univ hL hLU (fun v hv => mem_univ _) hg
    ha.contDiffOn hw hzero N hS hB hM (zero_le_one.trans hT)
    (by intro v hv i hi; rw [iteratedFDerivWithin_univ]; exact hjet v hv i hi)
    hq' hw'
  have he : F = fun v => if v ∈ U then w v • a (g v) else 0 := by
    funext v
    by_cases hv : v ∈ U
    · simpa only [if_pos hv] using hFe hv
    · rw [if_neg hv]
      by_contra hn
      exact hv (hLU (hFs (subset_closure hn)))
  change ContDiff ℝ ∞ (fun v => if v ∈ U then w v • a (g v) else 0) ∧
    tsupport (fun v => if v ∈ U then w v • a (g v) else 0) ⊆ L ∧
    ∀ j ≤ N, ∀ v : E,
      ‖iteratedFDeriv ℝ j (fun v => if v ∈ U then w v • a (g v) else 0) v‖ ≤ _
  rw [← he]
  refine ⟨hF,hFs,fun j hj v => (hFj j hj v).trans_eq ?_⟩
  ring

end Falconer
