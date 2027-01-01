import Falconer.ActualShellPairWord
import Falconer.ActualZoomInverseIntegral

/-! A compact true cell-pair test family and uniform angular truncation.
Separated cell centers give a genuine strictly positive rescaled
difference on the entire product of the two parent cells. -/
open Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace BigOperators Topology
namespace Falconer
noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem actualShellPair_diff_lower (p : ℝ×ℝ×E×E) (u v : E) {R γ : ℝ}
    (hR : 0≤R) (hu : ‖u‖≤R) (hv : ‖v‖≤R)
    (hsep : 2*R+γ≤‖p.2.2.2‖) :
    γ ≤ ‖shellLocalDiff (shellPairInput p (shellEmbedLeft u+shellEmbedRight v))‖ := by
  rw [shellPairInput_embedding]
  change γ ≤ ‖p.2.2.2+v-u‖
  let q := p.2.2.2+v-u
  have he : p.2.2.2 = q+u-v := by dsimp [q]; abel
  have h1 : ‖p.2.2.2‖ ≤ ‖q‖+‖u‖+‖v‖ := by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  linarith

theorem actualShellPair_compact_test
    {B : Set (ℝ×ℝ×E×E)} (hB : IsCompact B) {R γ M : ℝ}
    (hR : 0≤R) (hγ : 0<γ)
    (hsep : ∀ p∈B, 2*R+γ≤‖p.2.2.2‖) :
    ∃ J : Set (ShellAngularParameter E V × ShellPairSpace E), IsCompact J ∧
      (∀ p∈B, ∀ θ∈closedBall (0:V) M, ∀ u∈closedBall (0:E) R,
        ∀ v∈closedBall (0:E) R, ((p,θ),shellEmbedLeft u+shellEmbedRight v)∈J) ∧
      (∀ z∈J, γ ≤ ‖shellLocalDiff (shellAngularPairInput z)‖) ∧
      (∀ z∈J, shellLocalDiff (shellAngularPairInput z) ≠ 0) := by
  let C := closedBall (0:E) R
  let F : E×E → ShellPairSpace E := fun q => shellEmbedLeft q.1+shellEmbedRight q.2
  have hF : Continuous F :=
    (shellEmbedLeft_smooth.continuous.comp continuous_fst).add
      (shellEmbedRight_smooth.continuous.comp continuous_snd)
  let J := (B ×ˢ closedBall (0:V) M) ×ˢ (F '' (C ×ˢ C))
  have hJ : IsCompact J := (hB.prod (isCompact_closedBall _ _)).prod
    (((isCompact_closedBall (0:E) R).prod (isCompact_closedBall (0:E) R)).image hF)
  have hγJ : ∀ z∈J, γ ≤ ‖shellLocalDiff (shellAngularPairInput z)‖ := by
    rintro ⟨⟨p,θ⟩,q⟩ ⟨⟨hp,hθ⟩,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩⟩
    exact actualShellPair_diff_lower p u v hR
      (by simpa [C,mem_closedBall,dist_zero_right] using hu)
      (by simpa [C,mem_closedBall,dist_zero_right] using hv) (hsep p hp)
  refine ⟨J,hJ,?_,hγJ,fun z hz => norm_pos_iff.mp (hγ.trans_le (hγJ z hz))⟩
  intro p hp θ hθ u hu v hv
  exact ⟨⟨hp,hθ⟩,⟨(u,v),⟨hu,hv⟩,rfl⟩⟩

/-- The actual finite compact selectors give one fixed angular radius;
their inverse integrals have no contribution from its complement. -/
theorem actualShellPair_uniform_angular_support {P : Type*} [TopologicalSpace P]
    {ι : Type*} [Finite ι]
    (A : ι → P×V → ℝ) (hA : ∀ i, HasCompactSupport (A i)) :
    ∃ M>0, ∀ i p v, M<‖v‖ → A i (p,v)=0 := by
  let K := ⋃ i, tsupport (A i)
  have hK : IsCompact K := isCompact_iUnion hA
  obtain ⟨B,hB⟩ := hK.bddAbove_image
    ((continuous_norm.comp continuous_snd : Continuous (fun q : P×V => ‖q.2‖)).continuousOn)
  refine ⟨|B|+1,by positivity,?_⟩
  intro i p v hv
  by_contra hn
  have hp : (p,v)∈K := mem_iUnion.mpr ⟨i,subset_closure hn⟩
  have hb := hB ⟨(p,v),hp,rfl⟩
  change ‖v‖≤B at hb
  linarith [le_abs_self B]

theorem zoomInverseFixedIntegral_truncate
    (Ψ : ℝ×(E×E) → ℝ) (e : E) (T : V →ₗᵢ[ℝ] E)
    (A : FixedFrameMorseParameter E×V → ℝ)
    (S : ℕ → Finset (ZoomInverseWord V))
    (g : ℕ → ZoomInverseWord V → FixedFrameMorseParameter E → ℂ)
    (p : FixedFrameMorseParameter E) (a : E → ℂ) (freq M : ℝ) (t : ℕ)
    (hA : ∀ z, M<‖z‖ → A (p,z)=0) :
    zoomInverseFixedIntegral Ψ e T A S g p a freq t =
      ∫ z in closedBall (0:V) M,
        ((((Real.sqrt (1+‖z‖^2))⁻¹ ^ Module.finrank ℝ E)*A (p,z):ℝ):ℂ) *
          ((ambientWordApply (fun i => stdOrthonormalBasis ℝ V i) (S t)
            (fun w _ => g t w p) (fun v => a (gnomonicChart e T v)) z) *
            realPhaseExp freq (zoomInversePhase Ψ p (gnomonicChart e T z))) := by
  unfold zoomInverseFixedIntegral
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hz' : M<‖z‖ := by simpa [mem_closedBall,dist_zero_right] using hz
  simp [hA _ hz']

end
end Falconer
