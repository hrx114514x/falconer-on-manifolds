import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Compact-uniform plate chart bounds. Smoothness of the separated joint
log collar is a genuine geometric premise. No choice of basis for a moving
plate and no compact family of planes is required for the normal jets. -/
open Set
open scoped ContDiff InnerProductSpace BigOperators
namespace Falconer

variable {Q E F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial jet is obtained by inserting zero in every pin-coordinate
slot of the joint jet. -/
theorem plateLog_spatial_jet (L : Q × E → F) (U : Set (Q × E))
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (p : Q × E) (hp : p ∈ U) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => L (p.1,y)) p.2 =
      (iteratedFDeriv ℝ k L p).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ Q E) := by
  let J := ContinuousLinearMap.inr ℝ Q E
  let A : Q × E → Q × E := fun z => (p.1,0)+z
  let S := A ⁻¹' U
  have hk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)
  have hA : ContDiff ℝ k A := contDiff_const.add contDiff_id
  have hS : IsOpen S := hU.preimage hA.continuous
  have hJ : J p.2 ∈ S := by simpa [S,A,J] using hp
  have hG : ContDiffOn ℝ k (L ∘ A) S :=
    (hL.of_le hk).comp hA.contDiffOn (fun _ h => h)
  have hSJ := hS.preimage J.continuous
  have h1 := J.iteratedFDerivWithin_comp_right hG hS.uniqueDiffOn hSJ.uniqueDiffOn hJ le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hSJ.uniqueDiffOn
      ((hG.comp J.contDiff.contDiffOn (fun _ h => h)).contDiffAt (hSJ.mem_nhds hJ)) hJ,
    iteratedFDerivWithin_eq_iteratedFDeriv hS.uniqueDiffOn
      (hG.contDiffAt (hS.mem_nhds hJ)) hJ] at h1
  have h2 : (L ∘ A) ∘ J = fun y => L (p.1,y) := by
    funext y; simp [Function.comp_def,A,J]
  rw [h2] at h1
  rw [h1]
  dsimp only [Function.comp_def,A]
  rw [iteratedFDeriv_comp_add_left]
  simp [J]

theorem plateLog_spatial_jet_continuousOn (L : Q × E → F) (U : Set (Q × E))
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) (k : ℕ) :
    ContinuousOn (fun p : Q × E => iteratedFDeriv ℝ k (fun y => L (p.1,y)) p.2) U := by
  let J := ContinuousLinearMap.inr ℝ Q E
  let D : (ContinuousMultilinearMap ℝ (fun _ : Fin k => Q × E) F) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => J)
  have hk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)
  have hd : ContinuousOn (fun p => D (iteratedFDeriv ℝ k L p)) U := by
    apply D.continuous.comp_continuousOn
    refine (hL.continuousOn_iteratedFDerivWithin hk hU.uniqueDiffOn).congr ?_
    intro p hp
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hL.of_le hk).contDiffAt (hU.mem_nhds hp)) hp).symm
  apply hd.congr
  intro p hp
  exact plateLog_spatial_jet L U hU hL p hp k

theorem plateLog_spatial_jet_bound (L : Q × E → F) (U K : Set (Q × E))
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) (hK : IsCompact K) (hKU : K ⊆ U)
    (k : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ K, ‖iteratedFDeriv ℝ k (fun y => L (p.1,y)) p.2‖ ≤ C := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    ((plateLog_spatial_jet_continuousOn L U hU hL k).mono hKU)
  exact ⟨max 0 C,le_max_left _ _,fun p hp => (hC p hp).trans (le_max_right _ _)⟩

/-- The norm bound for normal jets is uniform over every subspace because
orthogonal projection is a contraction even if the subspace varies. -/
theorem plateLog_normal_jet_bound {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : Q × E → W) (U K : Set (Q × E))
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) (hK : IsCompact K) (hKU : K ⊆ U)
    (k : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ H : Submodule ℝ W,
      ‖iteratedFDeriv ℝ k (fun y : E => (Hᗮ.orthogonalProjection (L (p.1,y)) : Hᗮ)) p.2‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := plateLog_spatial_jet_bound L U K hU hL hK hKU k
  refine ⟨C,hC,fun p hp H => ?_⟩
  have hc : ContDiffAt ℝ ∞ (fun y : E => L (p.1,y)) p.2 := by
    have ha : ContDiffAt ℝ ∞ (fun y : E => (p.1,y)) p.2 :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    exact (hL.contDiffAt (hU.mem_nhds (hKU hp))).comp p.2 ha
  have hk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top)
  rw [show (fun y : E => (Hᗮ.orthogonalProjection (L (p.1,y)) : Hᗮ)) =
    Hᗮ.orthogonalProjection ∘ (fun y => L (p.1,y)) from rfl,
    Hᗮ.orthogonalProjection.iteratedFDeriv_comp_left hc hk]
  calc
    _ ≤ ‖Hᗮ.orthogonalProjection‖ * ‖iteratedFDeriv ℝ k (fun y => L (p.1,y)) p.2‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * ‖iteratedFDeriv ℝ k (fun y => L (p.1,y)) p.2‖ :=
      mul_le_mul_of_nonneg_right (Submodule.orthogonalProjection_norm_le _) (norm_nonneg _)
    _ ≤ C := by simpa using hb p hp

/-- Compactness provides one positive lower singular bound for every
injective derivative, without assuming continuity of an inverse choice. -/
theorem plateLog_compact_lower {P : Type*} [TopologicalSpace P]
    [FiniteDimensional ℝ E]
    (K : Set P) (hK : IsCompact K) (A : P → E →L[ℝ] F)
    (hA : ContinuousOn A K) (hinj : ∀ p ∈ K, Function.Injective (A p)) :
    ∃ c > (0 : ℝ), ∀ p ∈ K, ∀ u : E, c*‖u‖ ≤ ‖A p u‖ := by
  let S : Set E := Metric.sphere 0 1
  let g : P × E → ℝ := fun p => ‖A p.1 p.2‖
  have hS : IsCompact S := isCompact_sphere _ _
  have hg : ContinuousOn g (K ×ˢ S) :=
    ((hA.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
      continuous_snd.continuousOn).norm
  have hpos : ∀ p ∈ K ×ˢ S, 0 < g p := by
    intro p hp
    have hu : ‖p.2‖ = 1 := by simpa [S,Metric.mem_sphere,dist_eq_norm] using hp.2
    apply norm_pos_iff.mpr
    intro hz
    have he : p.2 = 0 := hinj p.1 hp.1 (by simpa [g] using hz)
    simp [he] at hu
  by_cases hne : (K ×ˢ S).Nonempty
  · obtain ⟨p,hp,hm⟩ := (hK.prod hS).exists_isMinOn hne hg
    refine ⟨g p,hpos p hp,fun q hq u => ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · let n := ‖u‖⁻¹ • u
      have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hn : n ∈ S := by
        simp [n,S,Metric.mem_sphere,dist_eq_norm,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
      have h := hm (show (q,n) ∈ K ×ˢ S from ⟨hq,hn⟩)
      change g p ≤ ‖A q n‖ at h
      rw [show n = ‖u‖⁻¹ • u from rfl,map_smul,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnorm), ← div_eq_inv_mul] at h
      exact (le_div_iff₀ hnorm).mp h
  · refine ⟨1,zero_lt_one,fun q hq u => ?_⟩
    have hu : u = 0 := by
      by_contra h
      have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr h
      have hn : ‖u‖⁻¹ • u ∈ S := by
        simp [S,Metric.mem_sphere,dist_eq_norm,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
      exact hne ⟨(q,‖u‖⁻¹ • u),hq,hn⟩
    simp [hu]

/-- Invertible spatial derivatives from a smooth collar consequently have
uniform inverse operator norm. This proof uses the lower bound directly,
so it does not require selecting a continuous basis or inverse matrix. -/
theorem plateLog_compact_inverse {P : Type*} [TopologicalSpace P]
    [FiniteDimensional ℝ E]
    (K : Set P) (hK : IsCompact K) (A : P → E ≃L[ℝ] F)
    (hA : ContinuousOn (fun p => (A p).toContinuousLinearMap) K) :
    ∃ M > (0 : ℝ), ∀ p ∈ K, ‖(A p).symm.toContinuousLinearMap‖ ≤ M := by
  obtain ⟨c,hc,hlo⟩ := plateLog_compact_lower K hK
    (fun p => (A p).toContinuousLinearMap) hA (fun p _ => (A p).injective)
  refine ⟨c⁻¹,inv_pos.mpr hc,fun p hp => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro v
  have h := hlo p hp ((A p).symm v)
  change c*‖(A p).symm v‖ ≤ ‖A p ((A p).symm v)‖ at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  change ‖(A p).symm v‖ ≤ c⁻¹ * ‖v‖
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h)

theorem plateLog_spatial_fderiv_continuousOn (L : Q × E → F)
    (U : Set (Q × E)) (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) :
    ContinuousOn (fun p : Q × E => fderiv ℝ (fun y => L (p.1,y)) p.2) U := by
  let D : ((Q × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (Q × E) F).flip (ContinuousLinearMap.inr ℝ Q E)
  have hd : ContinuousOn (fun p => D (fderiv ℝ L p)) U :=
    D.continuous.comp_continuousOn (hL.continuousOn_fderiv_of_isOpen hU (by simp))
  apply hd.congr
  intro p hp
  exact (((hL.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp
      p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv

/-- Simultaneous first and second normal-plate jets, and inverse bound for
the actual spatial logarithmic derivative on the compact collar. -/
theorem plateLog_uniform_normal_inverse {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    (L : Q × E → W) (U K : Set (Q × E))
    (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U) (hK : IsCompact K) (hKU : K ⊆ U)
    (A : Q × E → E ≃L[ℝ] W)
    (hA : ∀ p ∈ K, (A p).toContinuousLinearMap = fderiv ℝ (fun y => L (p.1,y)) p.2) :
    ∃ C M : ℝ, C ≥ 0 ∧ M > 0 ∧ ∀ p ∈ K,
      ‖(A p).symm.toContinuousLinearMap‖ ≤ M ∧ ∀ H : Submodule ℝ W,
      ‖iteratedFDeriv ℝ 1 (fun y : E => (Hᗮ.orthogonalProjection (L (p.1,y)) : Hᗮ)) p.2‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (fun y : E => (Hᗮ.orthogonalProjection (L (p.1,y)) : Hᗮ)) p.2‖ ≤ C := by
  have ha : ContinuousOn (fun p => (A p).toContinuousLinearMap) K :=
    ((plateLog_spatial_fderiv_continuousOn L U hU hL).mono hKU).congr (fun p hp => hA p hp)
  obtain ⟨M,hM,hInv⟩ := plateLog_compact_inverse K hK A ha
  obtain ⟨C₁,hC₁,hb₁⟩ := plateLog_normal_jet_bound L U K hU hL hK hKU 1
  obtain ⟨C₂,_,hb₂⟩ := plateLog_normal_jet_bound L U K hU hL hK hKU 2
  exact ⟨max C₁ C₂,M,hC₁.trans (le_max_left _ _),hM,fun p hp =>
    ⟨hInv p hp,fun H => ⟨(hb₁ p hp H).trans (le_max_left _ _),
      (hb₂ p hp H).trans (le_max_right _ _)⟩⟩⟩

end Falconer
