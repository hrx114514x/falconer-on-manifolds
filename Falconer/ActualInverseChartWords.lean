import Falconer.ActualUnweightedLeading
import Falconer.FrozenMorseMoment
import Falconer.ActualNearDistancePolynomial

/-! Read the unweighted frozen word algebra from the genuine inverse chart,
without replacing the angular derivative by an unrelated smooth map.
The angular source coordinates here are centered at the moving stationary
point. Translation by that point is part of the symbol and density. -/
open Set Metric Filter
open scoped ContDiff InnerProductSpace BigOperators SchwartzMap Nat PowerSeries
namespace Falconer
open Classical
noncomputable section

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An actual fiber of the joint inverse chart, with unshifted angular
coordinate; the translation is handled separately. -/
theorem actualMorse_centered_fiber_pair
    (m : PartialHomeomorph (P × V) (P × V)) (x p : P) {r : ℝ}
    (hr : 0 < r) (hp : p ∈ ball x r)
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W) :
    let U := ball (0:V) (3*r)
    let D := (fun v : V => (p,v)) ⁻¹' (m.symm '' (ball x r ×ˢ U))
    let Q := fun v : V => (m.symm (p,v)).2
    let F := fun u : V => (m (p,u)).2
    IsOpen D ∧ ContDiffOn ℝ ∞ Q U ∧ ContDiffOn ℝ ∞ F D ∧
      MapsTo Q U D ∧ MapsTo F D U ∧ (∀ v ∈ U, F (Q v) = v) ∧
      (∀ u ∈ D, Q (F u) = u) := by
  dsimp only
  let U := ball (0:V) (3*r)
  let T := ball x r ×ˢ U
  let D := (fun v : V => (p,v)) ⁻¹' (m.symm '' T)
  let Q := fun v : V => (m.symm (p,v)).2
  let F := fun u : V => (m (p,u)).2
  have hopen : IsOpen D :=
    (m.isOpen_image_symm_of_subset_target (isOpen_ball.prod isOpen_ball) hD).preimage
      (continuous_const.prodMk continuous_id)
  have hQ : ContDiffOn ℝ ∞ Q U :=
    (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => ⟨hp,hv⟩)).snd
  have hF : ContDiffOn ℝ ∞ F D :=
    (hforward.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => hmW hv)).snd
  have hQeq (v : V) (hv : v ∈ U) : (p,Q v) = m.symm (p,v) :=
    Prod.ext (hpres (p,v) ⟨hp,hv⟩).symm rfl
  have hQmap : MapsTo Q U D := fun v hv => ⟨(p,v),⟨hp,hv⟩,(hQeq v hv).symm⟩
  have hFQ (v : V) (hv : v ∈ U) : F (Q v) = v := by
    change (m (p,Q v)).2 = v
    rw [hQeq v hv,m.right_inv (hD ⟨hp,hv⟩)]
  have hback (u : V) (hu : u ∈ D) : ∃ v ∈ U, Q v = u := by
    obtain ⟨z,hz,heq⟩ := hu
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    have hz' : z.1 = p := (hpres z hz).symm.trans h1
    refine ⟨z.2,hz.2,?_⟩
    change (m.symm (p,z.2)).2 = u
    rw [← hz']
    exact h2
  refine ⟨hopen,hQ,hF,hQmap,?_,hFQ,?_⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := hback u hu
    change F (Q v) ∈ U
    rw [hFQ v hv]
    exact hv
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := hback u hu
    change Q (F (Q v)) = Q v
    rw [hFQ v hv]

/-- A constant orthonormal coordinate basis expands the actual
transported Gaussian directions. The vector fields are only required
to be smooth on the genuine open source. -/
theorem local_frozen_morse_word {ι : Type*} [Fintype ι]
    (basis : OrthonormalBasis ι ℝ V) (Q F : V → V) {U D : Set V}
    (hU : IsOpen U) (hD : IsOpen D) (hzero : (0:V) ∈ U)
    (hQ : ContDiffOn ℝ ∞ Q U) (hF : ContDiffOn ℝ ∞ F D)
    (hQD : MapsTo Q U D) (hFU : MapsTo F D U) (hFQ : ∀ v ∈ U, F (Q v) = v)
    (k : V → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    (w : List V) (a : SchwartzMap V ℂ) :
    let axis := fun j : ι => basis j
    let c := fun v (i : ι) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
    let d := k ∘ F
    directionalWord (fun v : V => fun _ => v) w (fun v => k v • a (Q v)) 0 =
      (frozenWordEval (frozenSchwartzAxis axis)
        (freezeDirectionalTable (DirectionalWordTable.buildWeighted axis c d w) (Q 0)) a) (Q 0) := by
  dsimp only
  let axis := fun j : ι => basis j
  let c := fun v (i : ι) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
  let d := k ∘ F
  have hc (v : V) (i : ι) : ContDiffOn ℝ ∞ (c v i) D :=
    contDiffOn_const.inner ℝ ((((hQ.fderiv_of_isOpen hU (by simp)).comp hF hFU).clm_apply
      contDiffOn_const))
  have hd : ContDiffOn ℝ ∞ d D := hk.comp hF hFU
  have hf : ContDiffOn ℝ ∞ (fun u => k (F u) • a u) D :=
    hd.smul ((a.smooth ⊤).contDiffOn)
  have hrel (v u : V) :
      (∑ i, c v i u • axis i) = fderiv ℝ Q (F u) v := basis.sum_repr' _
  have hpull := directionalWord_pullback_inverse (fun v : V => v) Q F hD hU hF hQ
    hFU hQD hFQ w (fun u => k (F u) • a u) hf hzero
  have he : EqOn (fun v => k v • a (Q v))
      ((fun u => k (F u) • a u) ∘ Q) U := fun v hv => by simp [hFQ v hv]
  rw [EqOn_directionalWord _ w hU he hzero,hpull,freezeDirectionalTable_eval]
  rw [actualMorse_evaluate_weighted axis hD hc hd w (a.smooth ⊤).contDiffOn (hQD hzero)]
  rw [tableApplyWord_eq_directionalWord]
  apply directionalWord_eqOn_of_fields w hD _ _ (hQD hzero)
  intro v u hu
  exact (hrel v u).symm

/-- The actual translated density supplies the weight for the local
frozen series, with positive constant coefficient. -/
theorem actual_fiber_frozen_trace
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x p : P) {r : ℝ} (hr : 0 < r) (hp : p ∈ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W)
    (a : SchwartzMap V ℂ) (j : ℕ) :
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun v : V => (m.symm (p,v)).2
    let F := fun u : V => (m (p,u)).2
    let k := fun v : V => actualMorseChartDensity d (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let c := fun v (i : Fin (Module.finrank ℝ V)) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
    let L := frozenMorseTrace (fun i => basis i) c (k ∘ F) (Q 0) basis j
    (0 < k 0) ∧
      L ∈ frozenWordOrder (Fin (Module.finrank ℝ V)) (2*j) ∧
      (∑ σ : Fin j → Fin (Module.finrank ℝ V),
        gaussianDirectionWord (fun v => k v • a (Q v)) (j+j) (repeatedBasisDirections basis σ) 0) =
        (frozenWordEval (frozenSchwartzAxis (fun i => basis i)) L a) (Q 0) := by
  dsimp only
  let basis := stdOrthonormalBasis ℝ V
  let Q := fun v : V => (m.symm (p,v)).2
  let F := fun u : V => (m (p,u)).2
  let k := fun v : V => actualMorseChartDensity d (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
  let c := fun v (i : Fin (Module.finrank ℝ V)) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
  let U := ball (0:V) (3*r)
  let D := (fun v : V => (p,v)) ⁻¹' (m.symm '' (ball x r ×ˢ U))
  obtain ⟨hDo,hQ,hF,hQD,hFU,hFQ,_⟩ := actualMorse_centered_fiber_pair m x p hr hp hD hm hpres hW hmW hforward
  have hUo : IsOpen U := isOpen_ball
  have hzero : (0:V) ∈ U := mem_ball_self (by positivity)
  have hkJ := actualMorse_translatedInverse_density_smooth d m b
    (isOpen_ball.prod hUo) hW hD hm hmW hforward hpres hb (fun z hz => hz.1)
  have hk : ContDiffOn ℝ ∞ k U :=
    hkJ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun v hv => ⟨hp,hv⟩)
  have hpos : 0 < k 0 := by
    have hlead := actual_gnomonic_density_leading (P := P) (E := V) d m b x hr hb hD hm hpres hW hmW hforward
    exact hlead.2.1 p hp
  have hc (v : V) (i : Fin (Module.finrank ℝ V)) :
      ContDiffOn ℝ ∞ (c v i) D :=
    contDiffOn_const.inner ℝ (((hQ.fderiv_of_isOpen hUo (by simp)).comp hF hFU).clm_apply contDiffOn_const)
  have hkd : ContDiffOn ℝ ∞ (k ∘ F) D := hk.comp hF hFU
  refine ⟨hpos,?_,?_⟩
  · unfold frozenMorseTrace
    apply AddSubgroup.sum_mem
    intro σ _
    apply freezeDirectionalTable_local_order
    intro q hq
    simpa only [List.length_ofFn,two_mul] using
      (actualMorse_weighted_table_smoothOn (fun i => basis i) hDo hc hkd _ q hq).2
  · unfold frozenMorseTrace
    simp only [map_sum,LinearMap.sum_apply]
    rw [← SchwartzMap.delta_apply ℂ ℂ (Q 0),map_sum]
    simp only [SchwartzMap.delta_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [gaussianDirectionWord_list]
    exact local_frozen_morse_word basis Q F hUo hDo hzero hQ hF hQD hFU hFQ k hk _ a

/-- The unweighted operator in the positive distance-frequency convention.
The positive scalar h comes from the true normalized stationary value. -/
def actualDistanceFrozenScalar (n j : ℕ) (h : ℝ) : ℂ :=
  (h ^ ((n:ℝ)/2+j) : ℝ) *
    (((Real.pi : ℂ) / (((1/2 : ℝ) : ℂ) * Complex.I)) ^ ((n:ℝ)/2 : ℂ) *
      (((j ! : ℂ)⁻¹) * (-Complex.I/2)^j))

def actualDistanceFrozenSeries (basis : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (c : V → Fin (Module.finrank ℝ V) → V → ℝ) (k : V → ℝ) (x : V) (h : ℝ) :
    (FrozenWord (Fin (Module.finrank ℝ V)))⟦X⟧ :=
  PowerSeries.mk fun j => algebraMap ℂ (FrozenWord (Fin (Module.finrank ℝ V)))
    (actualDistanceFrozenScalar (Module.finrank ℝ V) j h) *
      frozenMorseTrace (fun i => basis i) c k x basis j

theorem actualDistanceFrozenScalar_zero_ne (n : ℕ) {h : ℝ} (hh : 0 < h) :
    actualDistanceFrozenScalar n 0 h ≠ 0 := by
  unfold actualDistanceFrozenScalar
  simp only [Nat.cast_zero,add_zero,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,mul_one]
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hh _).ne')
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num [Complex.I_ne_zero,Real.pi_ne_zero]))

/-- The distance-normalized local ring has a genuine scalar constant term
and the inverse word filtration retains order 2j. -/
theorem actualDistanceFrozen_inverse
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
    (c : V → Fin (Module.finrank ℝ V) → V → ℝ) (k : V → ℝ) (x : V) {h : ℝ}
    (hh : 0 < h) (hk : 0 < k x)
    (horder : ∀ j, frozenMorseTrace (fun i => basis i) c k x basis j ∈
      frozenWordOrder (Fin (Module.finrank ℝ V)) (2*j)) :
    let S := actualDistanceFrozenSeries basis c k x h
    ∃ u : ℂˣ, (↑u : ℂ) = actualDistanceFrozenScalar (Module.finrank ℝ V) 0 h * (k x : ℂ) ∧
      PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _) ∧
      (∀ j, PowerSeries.coeff _ j S ∈ frozenWordOrder _ (2*j)) ∧
      (∀ j, PowerSeries.coeff _ j (ShellInverse.inverse S (frozenWordScalarUnit _ u)) ∈
        frozenWordOrder _ (2*j)) ∧
      ∀ J n : ℕ, n < J → ∀ f : SchwartzMap V ℂ,
        frozenWordEval (frozenSchwartzAxis (fun i => basis i))
          (PowerSeries.coeff _ n (ShellInverse.jet J S *
            ShellInverse.jet J (ShellInverse.inverse S (frozenWordScalarUnit _ u)))) f =
          if n = 0 then f else 0 := by
  dsimp only
  let S := actualDistanceFrozenSeries basis c k x h
  let u := Units.mk0 (actualDistanceFrozenScalar (Module.finrank ℝ V) 0 h * (k x : ℂ)) (mul_ne_zero (actualDistanceFrozenScalar_zero_ne _ hh)
    (Complex.ofReal_ne_zero.mpr hk.ne'))
  have hc : PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold S actualDistanceFrozenSeries
    rw [PowerSeries.coeff_mk, frozenMorseTrace_zero, ← map_mul]
    rfl
  have hs (j : ℕ) : PowerSeries.coeff _ j S ∈ frozenWordOrder _ (2*j) := by
    unfold S actualDistanceFrozenSeries
    rw [PowerSeries.coeff_mk]
    simpa only [zero_add] using frozenWordOrder_mul (frozenWordOrder_scalar
      (ι := Fin (Module.finrank ℝ V)) _) (horder j)
  exact ⟨u,rfl,hc,hs,fun j => frozenWord_inverse_order _ _ hs j,
    fun J n hn f => frozenWord_cancel_eval _ _ _ hc hn f⟩


/-- The actual chart's local positive distance-frequency operator has an
invertible leading coefficient and all its coefficients act exactly as
the Gaussian differential words. Its inverse is taken in the fixed
original angular coordinate (not in the moving Gaussian coordinate).
This is an analytic-to-algebraic bridge for the next inverse insertion. -/
theorem actual_fiber_distance_series_eval
    (d : ℕ) (m : PartialHomeomorph (P × V) (P × V)) (b : P → V)
    (x p : P) {r : ℝ} (hr : 0 < r) (hp : p ∈ ball x r)
    (hb : ContDiffOn ℝ ∞ b (ball x r))
    (hD : ball x r ×ˢ ball (0:V) (3*r) ⊆ m.target)
    (hm : ContDiffOn ℝ ∞ m.symm (ball x r ×ˢ ball (0:V) (3*r)))
    (hpres : ∀ z ∈ ball x r ×ˢ ball (0:V) (3*r), (m.symm z).1 = z.1)
    {W : Set (P × V)} (hW : IsOpen W)
    (hmW : m.symm '' (ball x r ×ˢ ball (0:V) (3*r)) ⊆ W)
    (hforward : ContDiffOn ℝ ∞ m W) {h : ℝ} (hh : 0 < h) :
    let n := Module.finrank ℝ V
    let basis := stdOrthonormalBasis ℝ V
    let Q := fun v : V => (m.symm (p,v)).2
    let F := fun u : V => (m (p,u)).2
    let k := fun v : V => actualMorseChartDensity d (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
    let c := fun v (i : Fin n) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
    let S := actualDistanceFrozenSeries basis c (k ∘ F) (Q 0) h
    ∃ u : ℂˣ, PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _) ∧
      (∀ j, PowerSeries.coeff _ j S ∈ frozenWordOrder _ (2*j)) ∧
      (∀ j, PowerSeries.coeff _ j (ShellInverse.inverse S (frozenWordScalarUnit _ u)) ∈
        frozenWordOrder _ (2*j)) ∧
      (∀ j (a : SchwartzMap V ℂ),
        (frozenWordEval (frozenSchwartzAxis (fun i => basis i))
          (PowerSeries.coeff _ j S) a) (Q 0) =
        actualDistanceFrozenScalar n j h *
          ∑ σ : Fin j → Fin n, gaussianDirectionWord (fun v => k v • a (Q v))
            (j+j) (repeatedBasisDirections basis σ) 0) ∧
      (∀ J j : ℕ, j < J → ∀ a : SchwartzMap V ℂ,
        frozenWordEval (frozenSchwartzAxis (fun i => basis i))
          (PowerSeries.coeff _ j (ShellInverse.jet J S *
            ShellInverse.jet J (ShellInverse.inverse S (frozenWordScalarUnit _ u)))) a =
          if j = 0 then a else 0) := by
  dsimp only
  let n := Module.finrank ℝ V
  let basis := stdOrthonormalBasis ℝ V
  let Q := fun v : V => (m.symm (p,v)).2
  let F := fun u : V => (m (p,u)).2
  let k := fun v : V => actualMorseChartDensity d (fun z : P × V => b z.1 + (m.symm z).2) (p,v)
  let c := fun v (i : Fin n) u => ⟪basis i,fderiv ℝ Q (F u) v⟫_ℝ
  let S := actualDistanceFrozenSeries basis c (k ∘ F) (Q 0) h
  have ht (j : ℕ) (a : SchwartzMap V ℂ) := actual_fiber_frozen_trace d m b x p hr hp hb hD hm hpres hW hmW hforward a j
  have hk := (ht 0 0).1
  have hFQ : F (Q 0) = 0 :=
    (actualMorse_centered_fiber_pair m x p hr hp hD hm hpres hW hmW hforward).2.2.2.2.2.1 0 (mem_ball_self (by positivity))
  have hk0 : 0 < (k ∘ F) (Q 0) := by rw [Function.comp_apply,hFQ]; exact hk
  have horder (j : ℕ) : frozenMorseTrace (fun i => basis i) c (k ∘ F) (Q 0) basis j ∈
      frozenWordOrder _ (2*j) := (ht j 0).2.1
  obtain ⟨u,hu,hc,hS,hI,hcancel⟩ := actualDistanceFrozen_inverse basis c (k ∘ F) (Q 0) hh hk0 horder
  refine ⟨u,hc,hS,hI,?_,hcancel⟩
  intro j a
  change (frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (PowerSeries.coeff _ j S) a) (Q 0) = _
  unfold S actualDistanceFrozenSeries
  rw [PowerSeries.coeff_mk, map_mul, Module.End.mul_apply]
  rw [show frozenWordEval (frozenSchwartzAxis (fun i => basis i))
    (algebraMap ℂ (FrozenWord (Fin n)) (actualDistanceFrozenScalar n j h)) =
      algebraMap ℂ (Module.End ℂ (SchwartzMap V ℂ)) (actualDistanceFrozenScalar n j h) from
      (frozenWordEval (frozenSchwartzAxis (fun i => basis i))).commutes _]
  simp only [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,SchwartzMap.smul_apply,smul_eq_mul]
  rw [(ht j a).2.2]
  rfl


/-- With the actual plateau, the weighted Gaussian coefficients are the
unweighted frozen operators times the parameter weight. This uses the
centered angular symbol; the translation by b p is part of its chart.
It applies to every Schwartz symbol, in particular the inverse words. -/
theorem actual_fiber_weighted_distance_words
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
    ∃ u : ℂˣ, PowerSeries.constantCoeff _ S = (↑(frozenWordScalarUnit (Fin (Module.finrank ℝ V)) u) : FrozenWord _) ∧
      (∀ j, PowerSeries.coeff _ j S ∈ frozenWordOrder _ (2*j)) ∧
      (∀ j, PowerSeries.coeff _ j (ShellInverse.inverse S (frozenWordScalarUnit _ u)) ∈
        frozenWordOrder _ (2*j)) ∧
      (∀ j (a : SchwartzMap V ℂ),
        actualDistanceFrozenScalar n j h *
          ∑ σ : Fin j → Fin n, gaussianDirectionWord (weight a)
            (j+j) (repeatedBasisDirections basis σ) 0 =
        χ • (frozenWordEval (frozenSchwartzAxis (fun i => basis i))
          (PowerSeries.coeff _ j S) a) (Q 0)) ∧
      (∀ J j : ℕ, j < J → ∀ a : SchwartzMap V ℂ,
        χ • (frozenWordEval (frozenSchwartzAxis (fun i => basis i))
          (PowerSeries.coeff _ j (ShellInverse.jet J S *
            ShellInverse.jet J (ShellInverse.inverse S (frozenWordScalarUnit _ u)))) a) (Q 0) =
          if j = 0 then χ • a (Q 0) else 0) := by
  classical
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
  obtain ⟨u,hu,hS,hI,heval,hcancel⟩ := actual_fiber_distance_series_eval d m b x p hr hp hb hD hm hpres hW hmW hforward hh
  refine ⟨u,hu,hS,hI,?_,?_⟩
  · intro j a
    have hQ : ContDiffOn ℝ ∞ Q (ball (0:V) r) :=
      (hm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun v hv => ⟨hp,ball_subset_ball (by linarith) hv⟩)).snd
    have hkJ := actualMorse_translatedInverse_density_smooth d m b
      (isOpen_ball.prod isOpen_ball) hW hD hm hmW hforward hpres hb (fun z hz => hz.1)
    have hk : ContDiffOn ℝ ∞ k (ball (0:V) r) :=
      hkJ.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun v hv => ⟨hp,ball_subset_ball (by linarith) hv⟩)
    have hsm : ContDiffOn ℝ ∞ (fun v => k v • a (Q v)) (ball (0:V) r) :=
      hk.smul ((a.smooth ⊤).comp_contDiffOn hQ)
    have hword (σ : Fin j → Fin n) := actualNear_plateau_word_factor (E := V) Q
      (fun v => A (p,b p+v)) χ k a (weight a) hr hplateau
      (fun (v : V) hv => by
        change (if v ∈ ball (0:V) (3*r) then _ else _) = _
        rw [if_pos (ball_subset_ball (show r ≤ 3*r by linarith) hv)]) hsm (j+j) (repeatedBasisDirections basis σ)
    change actualDistanceFrozenScalar n j h *
        ∑ σ : Fin j → Fin n, gaussianDirectionWord (weight a) (j+j) (repeatedBasisDirections basis σ) 0 =
        χ • (frozenWordEval (frozenSchwartzAxis (fun i => basis i)) (PowerSeries.coeff _ j S) a) (Q 0)
    rw [heval j a]
    simp_rw [hword,← Finset.smul_sum,mul_smul_comm]
    rfl
  · intro J j hj a
    rw [hcancel J j hj a]
    split_ifs <;> simp


end
end Falconer
