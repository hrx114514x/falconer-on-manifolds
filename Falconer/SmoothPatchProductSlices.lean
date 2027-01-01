import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A coordinate selected by the frozen minor can be integrated first,
with the exact Lebesgue product measure and no dimension-loss factor. -/
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace Falconer

abbrev patchSliceBox {n : ℕ} (S : Fin n → Set ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ S

/-- Split at an arbitrary coordinate, with all remaining coordinates
first, including the empty complement when n = 0. -/
def patchSliceEquiv {n : ℕ} (i : Fin (n+1)) :
    ((Fin n → ℝ) × ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm

theorem patchSliceEquiv_apply {n : ℕ} (i : Fin (n+1)) (z : (Fin n → ℝ) × ℝ) :
    patchSliceEquiv i z = i.insertNth z.2 z.1 := rfl

theorem patchSlice_measurePreserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (patchSliceEquiv i) :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _).comp
    Measure.measurePreserving_swap

theorem patchSlice_preimage_box {n : ℕ} (i : Fin (n+1)) (S : Fin (n+1) → Set ℝ) :
    patchSliceEquiv i ⁻¹' patchSliceBox S =
      patchSliceBox (S ∘ i.succAbove) ×ˢ S i := by
  ext z
  simp only [mem_preimage, patchSliceEquiv_apply, patchSliceBox, Set.mem_pi, mem_univ,
    true_implies, mem_prod, Function.comp_apply]
  rw [i.forall_iff_succAbove]
  simp [and_comm]

theorem patchSlice_integrableOn {n : ℕ} (i : Fin (n+1)) (S : Fin (n+1) → Set ℝ)
    {f : (Fin (n+1) → ℝ) → ℂ} :
    IntegrableOn (fun z : (Fin n → ℝ) × ℝ => f (i.insertNth z.2 z.1))
      (patchSliceBox (S ∘ i.succAbove) ×ˢ S i) ((volume : Measure (Fin n → ℝ)).prod volume)
      ↔ IntegrableOn f (patchSliceBox S) volume := by
  have h := (patchSlice_measurePreserving i).integrableOn_comp_preimage
    (patchSliceEquiv i).measurableEmbedding (f := f) (s := patchSliceBox S)
  rw [patchSlice_preimage_box] at h
  simpa [Function.comp_def, patchSliceEquiv_apply, Measure.volume_eq_prod] using h

theorem patchSlice_integral_box {n : ℕ} (i : Fin (n+1)) (S : Fin (n+1) → Set ℝ)
    (f : (Fin (n+1) → ℝ) → ℂ) :
    (∫ p in patchSliceBox S, f p) =
      ∫ z in patchSliceBox (S ∘ i.succAbove) ×ˢ S i,
        f (i.insertNth z.2 z.1) ∂((volume : Measure (Fin n → ℝ)).prod volume) := by
  rw [← (patchSlice_measurePreserving i).map_eq, setIntegral_map_equiv,
    patchSlice_preimage_box, Measure.volume_eq_prod]
  simp only [patchSliceEquiv_apply]

theorem patchSlice_integral_iterated {n : ℕ} (i : Fin (n+1)) (S : Fin (n+1) → Set ℝ)
    (f : (Fin (n+1) → ℝ) → ℂ) (hf : IntegrableOn f (patchSliceBox S)) :
    (∫ p in patchSliceBox S, f p) =
      ∫ z in patchSliceBox (S ∘ i.succAbove), ∫ t in S i, f (i.insertNth t z) := by
  rw [patchSlice_integral_box i S f, setIntegral_prod]
  exact (patchSlice_integrableOn i S).mpr hf

theorem patchSlice_box_volume {n : ℕ} (S : Fin n → Set ℝ) :
    volume (patchSliceBox S) = ∏ i : Fin n, (volume : Measure ℝ) (S i) :=
  volume_pi_pi S

theorem patchSlice_empty_complement_volume (S : Fin 0 → Set ℝ) :
    volume (patchSliceBox S) = 1 := by
  rw [patchSlice_box_volume]
  simp

/-- The standard coordinate slice is the affine line used by the
frozen-minor derivative formula. -/
theorem patchSlice_insertNth_line {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℝ) (t : ℝ) :
    i.insertNth t z = i.insertNth (0:ℝ) z + t • (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) := by
  ext j
  cases j using i.succAboveCases
  · simp
  · simp [Pi.single_eq_of_ne, Fin.succAbove_ne]

theorem patchSlice_Icc_box {n : ℕ} (a b : Fin n → ℝ) :
    patchSliceBox (fun i => Icc (a i) (b i)) = Icc a b := by
  ext x
  simp [patchSliceBox, Pi.le_def, forall_and]

theorem patchSlice_Icc_integrable {n : ℕ} (a b : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℂ) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn f (patchSliceBox (fun i => Icc (a i) (b i))) := by
  rw [patchSlice_Icc_box]
  exact hf.integrableOn_compact isCompact_Icc

/-- A supported cutoff supplies endpoint vanishing in the scalar
variable even when the selected coordinate is not the first one. -/
theorem patchSlice_endpoint_eventually_zero {n : ℕ} (i : Fin (n+1))
    (z : Fin n → ℝ) (a b : ℝ) (f : (Fin (n+1) → ℝ) → ℂ)
    (hs : tsupport f ⊆ {p | p i ∈ Ioo a b}) (t : ℝ)
    (ht : t ≤ a ∨ b ≤ t) :
    (fun s => f (i.insertNth s z)) =ᶠ[𝓝 t] 0 := by
  have hcont : Continuous fun s : ℝ => (i.insertNth s z : Fin (n+1) → ℝ) := by
    rw [show (fun s : ℝ => (i.insertNth s z : Fin (n+1) → ℝ)) =
      fun s => i.insertNth (0:ℝ) z + s • (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) from
        funext (patchSlice_insertNth_line i z)]
    fun_prop
  have hout : i.insertNth t z ∈ (tsupport f)ᶜ := by
    intro h
    have hmem := hs h
    simp only [mem_setOf_eq, Fin.insertNth_apply_same, mem_Ioo] at hmem
    exact ht.elim (fun h => (not_lt_of_ge h) hmem.1)
      (fun h => (not_lt_of_ge h) hmem.2)
  have hnear := hcont.continuousAt ((isClosed_tsupport f).isOpen_compl.mem_nhds hout)
  filter_upwards [hnear] with s hz
  by_contra h
  exact hz (subset_tsupport f h)

theorem patchSlice_line_smooth {n : ℕ} (i : Fin (n+1)) (z : Fin n → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => (i.insertNth t z : Fin (n+1) → ℝ)) := by
  rw [show (fun t : ℝ => (i.insertNth t z : Fin (n+1) → ℝ)) =
    fun t => i.insertNth (0:ℝ) z + t • (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) from
      funext (patchSlice_insertNth_line i z)]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Directional amplitude jets on a joint input-output space; a fixed
coordinate and compact parameter set give one bound for every slice. -/
noncomputable def patchSliceJet {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : V → F) (d : V) : ℕ → V → F
  | 0 => g
  | k+1 => fun x => fderiv ℝ (patchSliceJet g d k) x d

theorem patchSliceJet_smooth {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F} (hg : ContDiff ℝ ∞ g)
    (d : V) (k : ℕ) : ContDiff ℝ ∞ (patchSliceJet g d k) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

theorem patchSliceJet_line {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F} (hg : ContDiff ℝ ∞ g)
    (p d : V) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => g (p+s • d)) t =
      patchSliceJet g d k (p+t • d) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun s : ℝ => g (p+s • d)) =
      fun s : ℝ => patchSliceJet g d k (p+s • d) from funext ih]
    have hd : HasDerivAt (fun s : ℝ => p+s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add p
    exact (((patchSliceJet_smooth hg d k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).deriv

theorem patchSliceJet_uniform {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F} (hg : ContDiff ℝ ∞ g)
    {K : Set V} (hK : IsCompact K) {n : ℕ} (d : Fin n → V) :
    ∃ A : ℕ → ℝ, (∀ k, 0 ≤ A k) ∧
      ∀ i k p t, p+t • d i ∈ K →
        ‖iteratedDeriv k (fun s : ℝ => g (p+s • d i)) t‖ ≤ A k := by
  have h : ∀ i : Fin n, ∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ K, ‖patchSliceJet g (d i) k x‖ ≤ C :=
    fun i k => hK.exists_bound_of_continuousOn (patchSliceJet_smooth hg (d i) k).continuous.continuousOn
  choose C hC using h
  let A k := ∑ i : Fin n, max (C i k) 0
  refine ⟨A, fun k => Finset.sum_nonneg (fun i _ => le_max_right _ _), ?_⟩
  intro i k p t ht
  rw [patchSliceJet_line hg]
  exact (hC i k _ ht).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (C i k) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i)))

theorem patchSlice_Ioc_box_subset {n : ℕ} (a b : Fin n → ℝ) :
    patchSliceBox (fun i => Ioc (a i) (b i)) ⊆ Icc a b := by
  rw [← patchSlice_Icc_box]
  intro x hx i hi
  exact Ioc_subset_Icc_self (hx i hi)

theorem patchSlice_Ioc_box_measurable {n : ℕ} (a b : Fin n → ℝ) :
    MeasurableSet (patchSliceBox (fun i => Ioc (a i) (b i))) :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioc)

theorem patchSlice_Ioc_box_finite {n : ℕ} (a b : Fin n → ℝ) :
    volume (patchSliceBox (fun i => Ioc (a i) (b i))) < ⊤ :=
  (measure_mono (patchSlice_Ioc_box_subset a b)).trans_lt isCompact_Icc.measure_lt_top

theorem patchSlice_Ioc_box_integrable {n : ℕ} (a b : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℂ) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn f (patchSliceBox (fun i => Ioc (a i) (b i))) :=
  (hf.integrableOn_compact isCompact_Icc).mono_set (patchSlice_Ioc_box_subset a b)

end Falconer
