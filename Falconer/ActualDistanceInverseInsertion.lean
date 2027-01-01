import Falconer.ActualInverseChartWords
import Falconer.ActualInverseRemainder
import Falconer.ActualPositiveCapExpansion

/-! Physical distance-frequency inversion: combine the actual local
frozen word series with the normalized sum of positive-cap errors. -/
open Classical Set Metric MeasureTheory
open scoped BigOperators PowerSeries SchwartzMap ContDiff InnerProductSpace
namespace Falconer
noncomputable section

/-- Actual distance-frequency expansion normalized by a common nonzero
phase/power factor. The amplitude scale of the j-th inverse word is
A W^(2j), which is retained in the error sum. -/
theorem distanceInverse_normalized_error
    (J d : ℕ) (hJ : 0 < J) {A W freq C D : ℝ}
    (hA : 0 ≤ A) (hW : 1 ≤ W) (hf : 0 < freq)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : W^2/freq ≤ 1)
    (G : ℂ) (hG : G ≠ 0) (I : ℕ → ℂ) (M : ℕ × ℕ → ℂ) (a : ℂ)
    (hc : ∀ m < J, (∑ p ∈ Finset.antidiagonal m, M p) = if m = 0 then a else 0)
    (hcoef : ∀ p ∈ Finset.range J ×ˢ Finset.range J, J ≤ p.1+p.2 →
      ‖M p‖ ≤ D*A*W^(2*(p.1+p.2)))
    (hexp : ∀ j < J, ‖I j - G * ∑ s ∈ Finset.range J, ((freq⁻¹:ℝ):ℂ)^s * M (s,j)‖ ≤
      ‖G‖ * (C*A*(W^2/freq)^J*W^(d+2)*W^(2*j))) :
    ‖(∑ j ∈ Finset.range J, ((freq⁻¹:ℝ):ℂ)^j * (I j/G)) - a‖ ≤
      ((J:ℝ)*C + (J:ℝ)^2*D)*A*(W^2/freq)^J*W^(d+2) := by
  let z : ℂ := (freq⁻¹:ℝ)
  refine finiteInverseInsertion_error J d (W^2/freq) W A C D
    (by positivity) hq hW hA hC hD
    (fun j => z^j*(I j/G)) (fun p => z^(p.1+p.2)*M p) a ?_ ?_ ?_
  · intro j hj
    have heq : z^j*(I j/G) - ∑ s ∈ Finset.range J, z^(s+j)*M (s,j) =
      z^j*((I j-G*∑ s ∈ Finset.range J, z^s*M (s,j))/G) := by
      rw [sub_div,mul_div_cancel_left₀ _ hG,mul_sub]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      rw [pow_add]
      ring
    rw [heq,norm_mul,norm_pow,norm_div]
    have hGn := norm_pos_iff.mpr hG
    have hdiv : ‖I j-G*∑ s ∈ Finset.range J, z^s*M (s,j)‖ / ‖G‖ ≤
        C*A*(W^2/freq)^J*W^(d+2)*W^(2*j) := by
      apply (div_le_iff₀ hGn).mpr
      rw [mul_comm _ ‖G‖]
      exact hexp j hj
    refine (mul_le_mul_of_nonneg_left hdiv (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    dsimp [z]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hf),pow_add,div_pow,pow_mul,inv_pow]
    ring
  · intro p hp hs
    exact inverseInsertion_weighted_coeff hf (by positivity) (hcoef p hp hs)
  · simpa only [if_pos hJ] using inverseInsertion_low_cancel J z M a hc

/-- Apply the low-order cancellation to genuine plateau-weighted
Gaussian words of each inverse-treated Schwartz symbol. -/
theorem distanceInverse_actual_antidiagonal
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (S : (FrozenWord (Fin (Module.finrank ℝ V)))⟦X⟧)
    (u : ℂˣ) (hu : PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _))
    (x : V) (χ : ℝ) (a : SchwartzMap V ℂ)
    (F : SchwartzMap V ℂ → V → ℂ) (h : ℝ)
    (heval : ∀ j (b : SchwartzMap V ℂ),
      actualDistanceFrozenScalar (Module.finrank ℝ V) j h *
        ∑ σ : Fin j → Fin (Module.finrank ℝ V),
          gaussianDirectionWord (F b) (j+j) (repeatedBasisDirections basis σ) 0 =
      χ • (frozenWordEval (frozenSchwartzAxis (fun i => basis i))
        (PowerSeries.coeff _ j S) b) x)
    (J n : ℕ) (hn : n < J) :
    let b := fun j => frozenWordEval (frozenSchwartzAxis (fun i => basis i))
      (PowerSeries.coeff _ j (ShellInverse.inverse S (frozenWordScalarUnit _ u))) a
    (∑ p ∈ Finset.antidiagonal n,
      actualDistanceFrozenScalar (Module.finrank ℝ V) p.1 h *
        ∑ σ : Fin p.1 → Fin (Module.finrank ℝ V),
          gaussianDirectionWord (F (b p.2)) (p.1+p.1)
            (repeatedBasisDirections basis σ) 0) = if n = 0 then χ • a x else 0 := by
  dsimp only
  let D := frozenSchwartzAxis (fun i => basis i)
  let ev : SchwartzMap V ℂ →+ ℂ :=
    { toFun := fun f => χ • f x
      map_zero' := by simp
      map_add' := by intro a b; simp [smul_add] }
  have hc := inverseInsertion_frozen_antidiagonal_cancel D a ev S
     (frozenWordScalarUnit _ u) hu J n hn
  simp_rw [heval]
  exact hc

/-- The genuine chart-local Gaussian fiber can accept an arbitrary
smooth centered angular symbol, rather than manufacturing a globally
smooth sphere extension. The existing compact collar bound applies
through exact translation by the moving center. -/
theorem actualCentered_fiber_budget {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x : P) {r : ℝ} (hr : 0 < r)
    {K : Set P} (hK : IsCompact K) (hKx : K ⊆ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (A : P × V → ℝ) (hAs : ContDiff ℝ ∞ A)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*r)))) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ a : V → ℂ, ContDiff ℝ ∞ a →
      ∀ {S B : ℝ}, 1 ≤ S → 0 ≤ B →
        (∀ v ∈ closedBall (0:V) (2*r), ∀ j ≤ N,
          ‖iteratedFDeriv ℝ j a (m.symm (p,v)).2‖ ≤ B*S^j) →
        let Q := fun v : V => (m.symm (p,v)).2
        let k := fun v : V => actualMorseChartDensity d (fun z : P × V => b z.1+(m.symm z).2) (p,v)
        let F := fun v : V => if v ∈ ball (0:V) (3*r) then
          k v • (A (p,b p+Q v) • a (Q v)) else 0
        ContDiff ℝ ∞ F ∧ tsupport F ⊆ closedBall (0:V) (2*r) ∧
          ∀ j ≤ N, ∀ v : V, ‖iteratedFDeriv ℝ j F v‖ ≤ (C*B)*S^j := by
  obtain ⟨C,hC,HC⟩ := actualNear_scaled_fiber_budget d m b x hr hK hKx hb hD hm hpres hW hmW hforward A hAs hA N
  refine ⟨C,hC,?_⟩
  intro p hp a ha S B hS hB hj
  let ashift : V → ℂ := fun u => a (u-b p)
  have hsh : ContDiff ℝ ∞ ashift := ha.comp (contDiff_id.sub contDiff_const)
  have hshj : ∀ v ∈ closedBall (0:V) (2*r), ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j ashift (b p+(m.symm (p,v)).2)‖ ≤ B*S^j := by
    intro v hv j hj'
    unfold ashift
    simp only [sub_eq_add_neg,iteratedFDeriv_comp_add_right]
    rw [show b p+(m.symm (p,v)).2 + -b p = (m.symm (p,v)).2 by abel]
    exact hj v hv j hj'
  have H := HC p hp ashift hsh hS hB hshj
  dsimp only at H ⊢
  have he : (fun v : V => if v ∈ ball (0:V) (3*r) then
      (actualMorseChartDensity d (fun z : P × V => b z.1+(m.symm z).2) (p,v) *
        A (p,b p+(m.symm (p,v)).2)) • ashift (b p+(m.symm (p,v)).2) else 0) =
      (fun v : V => if v ∈ ball (0:V) (3*r) then
        actualMorseChartDensity d (fun z : P × V => b z.1+(m.symm z).2) (p,v) •
          (A (p,b p+(m.symm (p,v)).2) • a (m.symm (p,v)).2) else 0) := by
    funext v
    by_cases hv : v ∈ ball (0:V) (3*r)
    · simp only [if_pos hv,ashift,add_sub_cancel_left,mul_smul]
    · simp [hv]
  rw [he] at H
  exact H

/-- Exact positive-cap change of variables for a centered angular symbol.
It only needs the symbol to match on the chart, not an ambient smooth
extension off the sphere. -/
theorem actualCentered_positive_integral
    {P V E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1) (ho : ∀ z, ⟪e,T z⟫_ℝ = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ V+1)
    (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x p : P) {r : ℝ} (hr : 0 < r) (hp : p ∈ ball x r)
    {K : Set P} (hK : K ⊆ ball x r)
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    (A : P × V → ℝ) (plus : P × E → ℝ)
    (hA : tsupport A ⊆ (fun z : P × V => (z.1,b z.1 + z.2)) ''
      (m.symm '' (K ×ˢ closedBall (0:V) (2*r))))
    (hplus0 : ∀ w, ⟪e,w⟫_ℝ ≤ 0 → plus (p,w) = 0)
    (hplus : ∀ u, plus (p,gnomonicChart e T u) = A (p,u))
    (phase : sphere (0:E) 1 → ℝ) (hodd : ∀ w, phase (morseAntipode w) = -phase w)
    (a : V → ℂ) (aSphere : sphere (0:E) 1 → ℂ)
    (ha : ∀ u, aSphere (gnomonicSphereChart e T he ho u) = a (u-b p))
    (c freq : ℝ)
    (hphase : ∀ v ∈ ball (0:V) (3*r),
      phase (gnomonicSphereChart e T he ho (b p+(m.symm (p,v)).2)) = c-(1/2)*‖v‖^2) :
    let Q := fun v : V => (m.symm (p,v)).2
    let k := fun v : V => actualMorseChartDensity (Module.finrank ℝ E)
      (fun z : P × V => b z.1+(m.symm z).2) (p,v)
    let F := fun v : V => if v ∈ ball (0:V) (3*r) then
      k v • (A (p,b p+Q v) • a (Q v)) else 0
    (∫ w : sphere (0:E) 1, (plus (p,w) • aSphere w)*realPhaseExp freq (phase w)
      ∂(volume : Measure E).toSphere) =
      realPhaseExp freq c * ∫ v : V, F v * gaussianWeight (((freq/2:ℝ):ℂ)*Complex.I) v := by
  let minus : P × E → ℝ := fun z => plus (z.1,-z.2)
  have hm0 : ∀ w, 0 ≤ ⟪e,w⟫_ℝ → minus (p,w) = 0 := by
    intro w hw
    apply hplus0 (-w)
    simpa using hw
  have hminus : ∀ u, minus (p,-gnomonicChart e T u) = A (p,u) := by
    intro u
    simpa [minus] using hplus u
  have H := (actualNear_fiber_integrals e T he ho hd m b x p hr hp hK hD hm hpres
    A plus minus hA hplus0 hm0 hplus hminus phase hodd aSphere c freq hphase).1
  dsimp only at *
  simp_rw [hplus,ha,add_sub_cancel_left] at H
  exact H

/-- Every centered symbol has a representative on the positive
hemisphere that agrees exactly on the entire gnomonic chart. Outside
the chart the cap selector is zero. -/
theorem exists_centeredSphere_representative
    {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [BorelSpace E]
    (e : E) (T : V →ₗᵢ[ℝ] E) (he : ‖e‖ = 1)
    (ho : ∀ z, ⟪e,T z⟫_ℝ = 0) (center : V) (a : V → ℂ) :
    ∃ aSphere : sphere (0:E) 1 → ℂ,
      ∀ u, aSphere (gnomonicSphereChart e T he ho u) = a (u-center) := by
  let g := gnomonicSphereChart e T he ho
  have hg : Function.Injective g := by
    intro u v huv
    exact gnomonicChart_injective e T he ho (congrArg Subtype.val huv)
  refine ⟨fun w => a (Function.invFun g w-center),?_⟩
  intro u
  change a (Function.invFun g (g u)-center) = a (u-center)
  rw [Function.leftInverse_invFun hg u]

/-- For the same genuine forward/inverse chart and the same cutoff,
the actual positive Gaussian coefficient of the j-th inserted word
cancels on every strictly lower antidiagonal. The inverse symbols
are frozen Schwartz words in the centered angular coordinate. -/
theorem actualCentered_inverse_coeffs
    {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x p : P) {r : ℝ} (hr : 0 < r) (hp : p ∈ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W) {h : ℝ} (hh : 0 < h)
    (A : P × V → ℝ) (χ : ℝ)
    (hplateau : ∀ v ∈ closedBall (0:V) r, A (p,b p+(m.symm (p,v)).2) = χ) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun v : V => (m.symm (p,v)).2
    let F := fun u : V => (m (p,u)).2
    let k := fun v : V => actualMorseChartDensity d (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let c := fun v (i : Fin n) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
    let S := actualDistanceFrozenSeries basis c (k ∘ F) (Q 0) h
    let weight := fun (a : SchwartzMap V ℂ) (v : V) => if v ∈ ball (0:V) (3*r) then
      k v • (A (p,b p+Q v) • a (Q v)) else 0
    ∃ u : ℂˣ,
      PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _) ∧
      (∀ j, PowerSeries.coeff _ j (ShellInverse.inverse S (frozenWordScalarUnit _ u)) ∈
        frozenWordOrder _ (2*j)) ∧
      ∀ (a : SchwartzMap V ℂ) (J t : ℕ), t < J →
        let B := fun j => frozenWordEval (frozenSchwartzAxis (fun i => basis i))
          (PowerSeries.coeff _ j (ShellInverse.inverse S (frozenWordScalarUnit _ u))) a
        (∑ q ∈ Finset.antidiagonal t,
          actualDistanceFrozenScalar n q.1 h *
            ∑ σ : Fin q.1 → Fin n, gaussianDirectionWord (weight (B q.2))
              (q.1+q.1) (repeatedBasisDirections basis σ) 0) =
        if t = 0 then χ • a (Q 0) else 0 := by
  dsimp only
  let n := Module.finrank ℝ V
  let basis := stdOrthonormalBasis ℝ V
  let Q := fun v : V => (m.symm (p,v)).2
  let F := fun u : V => (m (p,u)).2
  let k := fun v : V => actualMorseChartDensity d (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
  let c := fun v (i : Fin n) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
  let S := actualDistanceFrozenSeries basis c (k ∘ F) (Q 0) h
  let weight := fun (a : SchwartzMap V ℂ) (v : V) => if v ∈ ball (0:V) (3*r) then
      k v • (A (p,b p+Q v) • a (Q v)) else 0
  obtain ⟨u,hu,hS,hI,heval,hcancel⟩ := actual_fiber_weighted_distance_words d m b x p hr hp hb hD hm hpres hW hmW hforward hh A χ hplateau
  refine ⟨u,hu,hI,fun a J t ht => ?_⟩
  exact distanceInverse_actual_antidiagonal basis S u hu (Q 0) χ a weight h heval J t ht

/-- Combine the checked coefficient identity and genuine finite inverse
words with normalized analytic positive-cap remainder bounds. No
independent cancellation assumption is needed. -/
theorem distanceInverse_word_error
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (S : (FrozenWord (Fin (Module.finrank ℝ V)))⟦X⟧)
    (u : ℂˣ) (hu : PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _))
    (x : V) (χ : ℝ) (a : SchwartzMap V ℂ)
    (F : SchwartzMap V ℂ → V → ℂ) (h : ℝ)
    (heval : ∀ j (b : SchwartzMap V ℂ),
      actualDistanceFrozenScalar (Module.finrank ℝ V) j h *
        ∑ σ : Fin j → Fin (Module.finrank ℝ V),
          gaussianDirectionWord (F b) (j+j) (repeatedBasisDirections basis σ) 0 =
        χ • (frozenWordEval (frozenSchwartzAxis (fun i => basis i))
          (PowerSeries.coeff _ j S) b) x)
    (J d : ℕ) (hJ : 0 < J) {A W freq C D : ℝ}
    (hA : 0 ≤ A) (hW : 1 ≤ W) (hf : 0 < freq)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : W^2/freq ≤ 1)
    (G : ℂ) (hG : G ≠ 0) (I : ℕ → ℂ) :
    let B := fun j => frozenWordEval (frozenSchwartzAxis (fun i => basis i))
      (PowerSeries.coeff _ j (ShellInverse.inverse S (frozenWordScalarUnit _ u))) a
    let M := fun p : ℕ × ℕ => actualDistanceFrozenScalar (Module.finrank ℝ V) p.1 h *
      ∑ σ : Fin p.1 → Fin (Module.finrank ℝ V),
        gaussianDirectionWord (F (B p.2)) (p.1+p.1) (repeatedBasisDirections basis σ) 0
    (∀ p ∈ Finset.range J ×ˢ Finset.range J, J ≤ p.1+p.2 →
      ‖M p‖ ≤ D*A*W^(2*(p.1+p.2))) →
    (∀ j < J, ‖I j - G * ∑ s ∈ Finset.range J, ((freq⁻¹:ℝ):ℂ)^s * M (s,j)‖ ≤
      ‖G‖ * (C*A*(W^2/freq)^J*W^(d+2)*W^(2*j))) →
    ‖(∑ j ∈ Finset.range J, ((freq⁻¹:ℝ):ℂ)^j * (I j/G)) - χ • a x‖ ≤
      ((J:ℝ)*C + (J:ℝ)^2*D)*A*(W^2/freq)^J*W^(d+2) := by
  dsimp only
  intro hcoef hexp
  apply distanceInverse_normalized_error J d hJ hA hW hf hC hD hq G hG I _ (χ • a x)
    (fun m hm => distanceInverse_actual_antidiagonal basis S u hu x χ a F h heval J m hm)
    hcoef hexp

end
end Falconer
