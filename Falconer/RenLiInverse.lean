import Falconer.RenScalarCoverBridge

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators Pointwise
open Classical

/-- Real inverse scalar goodness uses genuine radius-δ coverings under
dilation. This is the missing arithmetic inverse step in Li Lemma
2.21(iii), with an explicit polynomial loss and no sum-product premise. -/
theorem renScalarRealGood_inv {δ K a M : ℝ} {X : Set ℝ}
    (hδ : 0<δ) (hK : 1≤K) (ha0 : a≠0)
    (hX : ∀ x∈X, |x|≤M)
    (ha : renScalarRealGood δ X K a) (hinv : |a⁻¹|≤K) :
    renScalarRealGood δ X (26*K^2) a⁻¹ := by
  let E := renScalarRealEquiv '' X
  have hE : renSliceBounded E := by
    refine ⟨M,?_⟩
    rintro _ ⟨x,hx,rfl⟩ i
    simpa [renScalarRealEquiv_apply] using hX x hx
  have hE' : renSliceBounded (E+a • E) :=
    renSliceBounded_add hE (renSliceBounded_smul hE a)
  let H := ⌈K⌉₊
  have hH : K≤(H:ℝ) := Nat.le_ceil _
  have hH' : (H:ℝ)≤K+1 := (Nat.ceil_lt_add_one (show 0≤K by linarith)).le
  have Hd := renSlice_ball_dilation hδ (E+a • E) hE' a⁻¹ H (hinv.trans hH)
  have he : a⁻¹ • (E+a • E)=E+a⁻¹ • E := by
    ext z
    constructor
    · rintro ⟨_,⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      refine ⟨y,hy,a⁻¹ • x,⟨x,hx,rfl⟩,?_⟩
      change y+a⁻¹ • x=a⁻¹ • (x+a • y)
      rw [smul_add,smul_smul,inv_mul_cancel₀ ha0,one_smul,add_comm]
    · rintro ⟨y,hy,_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨x+a • y,⟨x,hx,a • y,⟨y,hy,rfl⟩,rfl⟩,?_⟩
      change a⁻¹ • (x+a • y)=y+a⁻¹ • x
      rw [smul_add,smul_smul,inv_mul_cancel₀ ha0,one_smul,add_comm]
  rw [he] at Hd
  have haE := (renScalarRealGood_iff ..).mp ha
  have hcost : renSliceDilationCost 1 H≤26*K := by
    unfold renSliceDilationCost
    push_cast
    nlinarith
  have hbudget : K≤26*K^2 := by nlinarith
  apply (renScalarRealGood_iff ..).mpr
  refine ⟨hinv.trans hbudget,?_⟩
  change (renBSGBallNum δ (E+a⁻¹ • E):ℝ)≤26*K^2*renBSGBallNum δ E
  calc
    _ ≤ _ := Hd
    _ ≤ (26*K)*(K*renBSGBallNum δ E) := by
      apply mul_le_mul hcost haE.2
      · positivity
      · positivity
    _ = _ := by ring

end
end Falconer
