import Falconer.FrostmanPatchNull
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Topology.Compactness.Lindelof

/-! A scalar detecting a nonzero normal derivative supplies a genuine
codimension-one local graph. The normal defining function may be the
normal projection of the actual logarithm composed with a patch chart.
The local graph is taken in coordinates with the distinguished direction
first, and its image uses the original chart. -/
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace Falconer

variable {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smoothPatch_detect_normal_derivative
    (g : ℝ × V → W) (a : ℝ × V) (D : (ℝ × V) →L[ℝ] W)
    (hd : HasFDerivAt g D a) (hne : D (1,0) ≠ 0) :
    ∃ l : W →L[ℝ] ℝ, HasFDerivAt (fun u => l (g u)) (l.comp D) a ∧
      (l.comp D) (1,0) ≠ 0 := by
  obtain ⟨l,_,h⟩ := exists_dual_vector ℝ (D (1,0)) hne
  exact ⟨l,l.hasFDerivAt.comp a hd,by simpa [h] using hne⟩

theorem smoothPatch_scalar_submersion_graph
    (g : ℝ × V → ℝ) (ψ : ℝ × V → F) (a : ℝ × V)
    (hg : ContDiffAt ℝ 1 g a) (hψ : ContDiffAt ℝ 1 ψ a)
    (D : (ℝ × V) →L[ℝ] ℝ) (hd : HasFDerivAt g D a)
    (hne : D (1,0) ≠ 0) (hz : g a = 0) :
    ∃ U : Set (ℝ × V), IsOpen U ∧ a ∈ U ∧
      ∃ r > (0 : ℝ), ∃ f : V → F,
      ContDiffOn ℝ 1 f (ball a.2 r) ∧
      ψ '' (U ∩ g ⁻¹' {0}) ⊆ f '' ball a.2 r := by
  let H : ℝ × V → ℝ × V := fun u => (g u,u.2)
  let A : (ℝ × V) →L[ℝ] (ℝ × V) := D.prod (ContinuousLinearMap.snd ℝ ℝ V)
  have hA : Function.Injective A := by
    intro u v huv
    have h₂ := congrArg Prod.snd huv
    change u.2 = v.2 at h₂
    have h₁ := congrArg Prod.fst huv
    change D u = D v at h₁
    have he : u-v = (u.1-v.1) • ((1:ℝ),(0:V)) := by
      ext <;> simp [h₂]
    have hzero : D (u-v) = 0 := by rw [map_sub,h₁,sub_self]
    rw [he,map_smul,smul_eq_mul,mul_eq_zero] at hzero
    exact Prod.ext (sub_eq_zero.mp (hzero.resolve_right hne)) h₂
  let e : (ℝ × V) ≃L[ℝ] (ℝ × V) :=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hA,LinearMap.injective_iff_surjective.mp hA⟩).toContinuousLinearEquiv
  have heA : (e : (ℝ × V) →L[ℝ] (ℝ × V)) = A := rfl
  have hH : ContDiffAt ℝ 1 H a := hg.prodMk contDiff_snd.contDiffAt
  have hD : HasFDerivAt H (e : (ℝ × V) →L[ℝ] (ℝ × V)) a := by
    rw [heA]
    exact hd.prodMk (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt
  let P := hH.toPartialHomeomorph H hD le_rfl
  have hPa : a ∈ P.source := hH.mem_toPartialHomeomorph_source hD le_rfl
  have hHa : H a = (0,a.2) := Prod.ext hz rfl
  let I := hH.localInverse hD le_rfl
  have hI : ContDiffAt ℝ 1 I (H a) := hH.to_localInverse hD le_rfl
  have hIa : I (H a) = a := hH.localInverse_apply_image hD le_rfl
  have hf : ContDiffAt ℝ 1 (fun v : V => ψ (I (0,v))) a.2 := by
    have hh : ContDiffAt ℝ 1 (fun v : V => I (0,v)) a.2 :=
      (hHa ▸ hI).comp a.2 ((contDiff_const.prodMk contDiff_id).contDiffAt)
    have hEq : I (0,a.2) = a := hHa ▸ hIa
    exact (hEq.symm ▸ hψ).comp a.2 hh
  obtain ⟨N,hN,hcd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp hN
  let U := P.source ∩ Prod.snd ⁻¹' ball a.2 r
  refine ⟨U,P.open_source.inter (isOpen_ball.preimage continuous_snd),⟨hPa,mem_ball_self hr⟩,
      r,hr,fun v => ψ (I (0,v)),hcd.mono hrN,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨u.2,hu.1.2,?_⟩
  change ψ (I (0,u.2)) = ψ u
  have hg0 : g u = 0 := hu.2
  have hEq : H u = (0,u.2) := Prod.ext hg0 rfl
  rw [←hEq]
  exact congrArg ψ (P.left_inv hu.1.1)

/-- The zero set of a vector-valued normal defining function is covered
near a regular point by a scalar level graph, mapped by the original chart. -/
theorem smoothPatch_normal_submersion_graph
    (g : ℝ × V → W) (ψ : ℝ × V → F) (a : ℝ × V)
    (hg : ContDiffAt ℝ 1 g a) (hψ : ContDiffAt ℝ 1 ψ a)
    (D : (ℝ × V) →L[ℝ] W) (hd : HasFDerivAt g D a)
    (hne : D (1,0) ≠ 0) (hz : g a = 0) :
    ∃ U : Set (ℝ × V), IsOpen U ∧ a ∈ U ∧
      ∃ r > (0 : ℝ), ∃ f : V → F,
      ContDiffOn ℝ 1 f (ball a.2 r) ∧
      ψ '' (U ∩ g ⁻¹' {0}) ⊆ f '' ball a.2 r := by
  obtain ⟨l,hl,hn⟩ := smoothPatch_detect_normal_derivative g a D hd hne
  have hlg : ContDiffAt ℝ 1 (fun u => l (g u)) a :=
    l.contDiff.contDiffAt.comp a hg
  obtain ⟨U,hU,ha,r,hr,f,hf,hsub⟩ := smoothPatch_scalar_submersion_graph
    (fun u => l (g u)) ψ a hlg hψ (l.comp D) hl hn (by change l (g a) = 0; rw [hz,map_zero])
  refine ⟨U,hU,ha,r,hr,f,hf,?_⟩
  apply Subset.trans _ hsub
  apply image_subset _ _
  intro u hu
  have hu0 : g u = 0 := hu.2
  exact ⟨hu.1,by change l (g u) = 0; rw [hu0,map_zero]⟩

/-- A fixed coordinate chart's regular normal-zero locus carries no
original Frostman mass beyond the lower parameter dimension. Lindelöf
compactness supplies the countable cover, without choosing normals
measurably as functions of the anchor. -/
theorem FrostmanBound.null_regular_normal_patch {d m : ℕ}
    {μ : Measure (Fin d → ℝ)} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (g : ℝ × (Fin m → ℝ) → W) (ψ : ℝ × (Fin m → ℝ) → (Fin d → ℝ))
    (A : Set (ℝ × (Fin m → ℝ)))
    (hA : ∀ a ∈ A, g a = 0 ∧ ContDiffAt ℝ 1 g a ∧ ContDiffAt ℝ 1 ψ a ∧
      fderiv ℝ g a (1,0) ≠ 0) : μ (ψ '' A) = 0 := by
  classical
  have he : ∀ a : A, ∃ U : Set (ℝ × (Fin m → ℝ)), IsOpen U ∧ a.val ∈ U ∧
    ∃ r > (0 : ℝ), ∃ f : (Fin m → ℝ) → (Fin d → ℝ),
      ContDiffOn ℝ 1 f (ball a.val.2 r) ∧
      ψ '' (U ∩ g ⁻¹' {0}) ⊆ f '' ball a.val.2 r := by
    intro a
    obtain ⟨hz,hg,hψ,hn⟩ := hA a a.property
    exact smoothPatch_normal_submersion_graph g ψ a hg hψ _
      (hg.differentiableAt le_rfl).hasFDerivAt hn hz
  choose U hU hUa r hr f hf hsub using he
  have hcover : A ⊆ ⋃ a : A, U a := fun a ha => mem_iUnion.mpr ⟨⟨a,ha⟩, hUa ⟨a,ha⟩⟩
  obtain ⟨J,hJ,hcov⟩ := (show IsLindelof A from IsLindelof.of_coe).elim_countable_subcover U hU hcover
  letI : Countable J := hJ.to_subtype
  have hn : ∀ a : J, μ (f a.val '' ball a.val.val.2 (r a.val)) = 0 := by
    intro a
    exact h.null_smooth_patch hm Subset.rfl (convex_ball _ _) (hf a.val)
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show ψ '' A ⊆ ⋃ a : J, f a.val '' ball a.val.val.2 (r a.val) from ?_)).trans_eq
    (measure_iUnion_null hn)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hcov hx)
  obtain ⟨haJ,hxU⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a,haJ⟩,hsub a ⟨x,⟨hxU,(hA x hx).1⟩,rfl⟩⟩

/-- Unequal tangent planes of the same dimension give a nonzero
normal derivative of the actual defining function along some patch
coordinate. Here B is the spatial derivative of Q_H Log and C is
the first patch parametrization derivative. -/
theorem smoothPatch_unequal_tangent_detect
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] W) (C : V →L[ℝ] E)
    (T : Submodule ℝ E) (hT : LinearMap.range C.toLinearMap = T)
    (hdim : Module.finrank ℝ T = Module.finrank ℝ (LinearMap.ker B.toLinearMap))
    (hne : T ≠ LinearMap.ker B.toLinearMap) :
    ∃ v : V, B (C v) ≠ 0 := by
  by_contra! h
  apply hne
  apply Submodule.eq_of_le_of_finrank_eq _ hdim
  rw [← hT]
  rintro x ⟨v,rfl⟩
  exact h v

/-- A nonzero derivative on a finite product of scalar coordinates is
nonzero on some distinguished standard coordinate vector. -/
theorem smoothPatch_detect_coordinate {m : ℕ}
    (D : (Fin (m+1) → ℝ) →L[ℝ] W) (v : Fin (m+1) → ℝ) (hv : D v ≠ 0) :
    ∃ i : Fin (m+1), D (Pi.single i 1) ≠ 0 := by
  by_contra! h
  apply hv
  have he : (∑ i : Fin (m+1), v i • (Pi.single i (1:ℝ) : Fin (m+1) → ℝ)) = v := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [←he,map_sum]
  simp [map_smul,h]

/-- Reinsert the selected scalar coordinate, keeping the other m
coordinates unchanged. The equivalence is linear, hence smooth. -/
noncomputable def smoothPatch_insertCoord {m : ℕ} (i : Fin (m+1)) :
    (ℝ × (Fin m → ℝ)) ≃L[ℝ] (Fin (m+1) → ℝ) :=
  ({ Fin.insertNthEquiv (fun _ => ℝ) i with
     map_add' := by
       intro u v; ext j
       change @Fin.insertNth m (fun _ => ℝ) i (u.1+v.1) (u.2+v.2) j = @Fin.insertNth m (fun _ => ℝ) i u.1 u.2 j + @Fin.insertNth m (fun _ => ℝ) i v.1 v.2 j
       rcases eq_or_ne j i with rfl | hne
       · simp
       · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
         simp
     map_smul' := by
       intro c u; ext j
       change @Fin.insertNth m (fun _ => ℝ) i (c • u.1) (c • u.2) j = c • @Fin.insertNth m (fun _ => ℝ) i u.1 u.2 j
       rcases eq_or_ne j i with rfl | hne
       · simp
       · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
         simp } : (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (m+1) → ℝ)).toContinuousLinearEquiv

theorem smoothPatch_insertCoord_first {m : ℕ} (i : Fin (m+1)) :
    smoothPatch_insertCoord i (1,0) = (Pi.single i (1:ℝ) : Fin (m+1) → ℝ) := by
  ext j
  change @Fin.insertNth m (fun _ => ℝ) i 1 0 j = (Pi.single i (1:ℝ) : Fin (m+1) → ℝ) j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    simp

/-- All regular normal-zero points in one ordinary Fin-indexed chart
are null. A finite union over distinguished scalar coordinates
covers the nonzero derivatives, and the same ambient chart is used. -/
theorem FrostmanBound.null_regular_normal_fin_patch {d m : ℕ}
    {μ : Measure (Fin d → ℝ)} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (g : (Fin (m+1) → ℝ) → W) (ψ : (Fin (m+1) → ℝ) → (Fin d → ℝ))
    (A : Set (Fin (m+1) → ℝ))
    (hA : ∀ a ∈ A, g a = 0 ∧ ContDiffAt ℝ 1 g a ∧ ContDiffAt ℝ 1 ψ a ∧
      ∃ v, fderiv ℝ g a v ≠ 0) : μ (ψ '' A) = 0 := by
  classical
  let S : Fin (m+1) → Set (Fin (m+1) → ℝ) := fun i =>
    {a ∈ A | fderiv ℝ g a (Pi.single i 1) ≠ 0}
  have hcov : A ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨v,hv⟩ := (hA x hx).2.2.2
    obtain ⟨i,hi⟩ := smoothPatch_detect_coordinate (fderiv ℝ g x) v hv
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have hnull : ∀ i, μ (ψ '' S i) = 0 := by
    intro i
    let e := smoothPatch_insertCoord i
    let X := e ⁻¹' S i
    have hs : ∀ a ∈ X, (g ∘ e) a = 0 ∧ ContDiffAt ℝ 1 (g ∘ e) a ∧
        ContDiffAt ℝ 1 (ψ ∘ e) a ∧ fderiv ℝ (g ∘ e) a (1,0) ≠ 0 := by
      intro a ha
      obtain ⟨haz,hag,haψ,_⟩ := hA (e a) ha.1
      refine ⟨haz,hag.comp a e.contDiff.contDiffAt,haψ.comp a e.contDiff.contDiffAt,?_⟩
      rw [((hag.differentiableAt le_rfl).hasFDerivAt.comp a e.hasFDerivAt).fderiv]
      change fderiv ℝ g (e a) (e (1,0)) ≠ 0
      rw [smoothPatch_insertCoord_first i]
      exact ha.2
    have h0 := h.null_regular_normal_patch hm (g ∘ e) (ψ ∘ e) X hs
    apply le_antisymm _ (zero_le _)
    refine (measure_mono (show ψ '' S i ⊆ (ψ ∘ e) '' X from ?_)).trans_eq h0
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨e.symm x,?_,by simp⟩
    change e (e.symm x) ∈ S i
    simpa using hx
  apply le_antisymm _ (zero_le _)
  refine (measure_mono (show ψ '' A ⊆ ⋃ i, ψ '' S i from ?_)).trans_eq
    (measure_iUnion_null hnull)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
  exact mem_iUnion.mpr ⟨i,x,hi,rfl⟩

/-- Actual composition of the smooth local logarithm's normal
projection with the first patch chart. If the first tangent differs
from the plate's tangent (the kernel of that spatial derivative),
and both have the same dimension, the original unequal-tangent
intersection is Frostman-null. -/
theorem FrostmanBound.null_unequal_tangent_log_plate {d m : ℕ}
    {μ : Measure (Fin d → ℝ)} {s : ℝ≥0}
    (h : FrostmanBound μ s) (hm : (m : ℝ≥0) < s)
    (Log : (Fin d → ℝ) → (Fin d → ℝ)) (Q : (Fin d → ℝ) →L[ℝ] W)
    (ψ : (Fin (m+1) → ℝ) → (Fin d → ℝ))
    (A : Set (Fin (m+1) → ℝ))
    (hA : ∀ a ∈ A,
      Q (Log (ψ a)) = 0 ∧ ContDiffAt ℝ 1 Log (ψ a) ∧ ContDiffAt ℝ 1 ψ a ∧
      let B := Q.comp (fderiv ℝ Log (ψ a))
      let T := LinearMap.range (fderiv ℝ ψ a).toLinearMap
      Module.finrank ℝ T = Module.finrank ℝ (LinearMap.ker B.toLinearMap) ∧
        T ≠ LinearMap.ker B.toLinearMap) : μ (ψ '' A) = 0 := by
  apply h.null_regular_normal_fin_patch hm (fun a => Q (Log (ψ a))) ψ A
  intro a ha
  obtain ⟨hz,hLog,hψ,hdim,hne⟩ := hA a ha
  refine ⟨hz,Q.contDiff.contDiffAt.comp a (hLog.comp a hψ),hψ,?_⟩
  let B := Q.comp (fderiv ℝ Log (ψ a))
  let C := fderiv ℝ ψ a
  obtain ⟨v,hv⟩ := smoothPatch_unequal_tangent_detect B C _ rfl hdim hne
  refine ⟨v,?_⟩
  have hd := Q.hasFDerivAt.comp a ((hLog.differentiableAt le_rfl).hasFDerivAt.comp a
    (hψ.differentiableAt le_rfl).hasFDerivAt)
  change fderiv ℝ (Q ∘ Log ∘ ψ) a v ≠ 0
  rw [hd.fderiv]
  exact hv

/-- Borel regular-zero locus from continuous joint normal-defining
function and its patch derivative on the actual open chart collar.
The local coordinate or detecting functional used by the null-cover
proof need not be selected measurably. -/
theorem smoothPatch_regular_zero_measurable
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (U : Set X) (hU : IsOpen U) (g : X → W) (D : X → V →L[ℝ] W)
    (hg : ContinuousOn g U) (hD : ContinuousOn D U) :
    MeasurableSet {x ∈ U | g x = 0 ∧ D x ≠ 0} := by
  have hoG : IsOpen (U ∩ g ⁻¹' ({0}ᶜ : Set W)) :=
    hg.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hoD : IsOpen (U ∩ D ⁻¹' ({0}ᶜ : Set (V →L[ℝ] W))) :=
    hD.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  convert hoD.measurableSet.diff hoG.measurableSet using 1
  ext x
  simp only [mem_setOf_eq,mem_diff,mem_inter_iff,mem_preimage,mem_compl_iff,mem_singleton_iff]
  tauto

end Falconer
