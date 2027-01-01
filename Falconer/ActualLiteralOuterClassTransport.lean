import Falconer.ActualLiteralCanonicalSupport
import Falconer.ActualBCanonicalGridAssembly
open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}
/-- Original angular H only uses the actual phase and symbols on
the measured original class. Outside-class collar identities are
not needed for an A-chart B child transport. -/
theorem shellNamedH_congr_class
    (μ ν:Measure E) (X Y:Set E) (hX:MeasurableSet X) (hY:MeasurableSet Y)
    (M₁ M₂:ℝ) (Φ₁ Φ₂ Ψ₁ Ψ₂:E×E→ℝ) (b₁ b₂ c₁ c₂:E×E→ℂ)
    (hΦ₁:∀ q:DirectionSphere E,∀ x∈X,Φ₁ (q,x)=Ψ₁ (q,x))
    (hΦ₂:∀ q:DirectionSphere E,∀ y∈Y,Φ₂ (q,y)=Ψ₂ (q,y))
    (hb₁:∀ q:DirectionSphere E,∀ x∈X,b₁ (x,q)=c₁ (x,q))
    (hb₂:∀ q:DirectionSphere E,∀ y∈Y,b₂ (y,q)=c₂ (y,q))
    (d:ℕ) (P R:ℝ) :
    shellNamedH μ ν X Y M₁ M₂ Φ₁ Φ₂ b₁ b₂ d P R =
      shellNamedH μ ν X Y M₁ M₂ Ψ₁ Ψ₂ c₁ c₂ d P R := by
  unfold shellNamedH
  congr 1
  apply lintegral_congr
  intro r
  congr 1
  · apply lintegral_congr
    intro q
    congr 2
    unfold nearShellTransform
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hX (μ:=μ)] with x hx
    unfold nearShellIntegrand
    dsimp only
    rw [hΦ₁ q x hx,hb₁ q x hx]
  · apply lintegral_congr
    intro q
    congr 2
    unfold nearShellTransform
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hY (μ:=ν)] with x hx
    unfold nearShellIntegrand
    dsimp only
    rw [hΦ₂ q x hx,hb₂ q x hx]
/-- Canonical normalized A child equals the exact pullback of the
original physical measured class intersected with the true child.
The coordinates F include the physical scale a. -/
theorem actualLiteralOuter_normalized_child_eq
    (F Fnorm:E≃ᵐ E) (a:ℝ) (hF:∀ x,F x=a • Fnorm x)
    (K S:Set E) (hS:∀ x∈F.symm '' K,Fnorm x∈S)
    (b:OrthonormalBasis (Fin d) ℝ E) (o:E) (C:FrostmanCube d) (path:List (Fin d→Bool)) :
    shellGraphOriginalChild S Fnorm (F.symm '' K)
      (bCanonicalCell b o C a (shellGraphNormalizedParent S Fnorm (F.symm '' K)) path) =
    F.symm '' (SuffixParent b o C path∩K) := by
  rw [shellGraphOriginalChild_canonical_eq Fnorm _ hS b o C a path]
  ext x
  simp only [mem_inter_iff,mem_setOf_eq,←hF]
  constructor
  · rintro ⟨⟨y,hy,hxy⟩,hp⟩
    subst x
    refine ⟨y,⟨?_,hy⟩,rfl⟩
    rw [F.apply_symm_apply] at hp
    exact hp
  · rintro ⟨y,⟨hp,hy⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,by rw [F.apply_symm_apply]; exact hp⟩
end
end Falconer
