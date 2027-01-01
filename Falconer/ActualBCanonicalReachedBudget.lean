import Falconer.ActualBCanonicalReachedSplit
import Falconer.ActualAnchoredAngularJets
open Set Metric MeasureTheory Filter
open scoped ContDiff BigOperators InnerProductSpace
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Nontrivial E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {d : ℕ}

/-- Every finite reached angular word has a fixed coefficient budget
once its actual base test scale and number of reached factors are
paid by W. The bound is uniform in the original child geometry, the
level, descriptor family and angular word split. -/
theorem bCanonicalReachedCoeff_word_budget (dim J : ℕ) [Fact (Module.finrank ℝ E=dim+1)] :
    ∃ Cmask≥(1:ℝ), ∃ Cword≥(0:ℝ),
      ∀ (F : FullAnchorTests (MaskDescriptor×List (Fin d→Bool)) E)
      (N n : ℕ) (r : Finset MaskDescriptor) (w₀ : DirectionSphere E)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d) (z₀ : E)
      (e : E) (T : V→ₗᵢ[ℝ] E), ‖e‖=1 → (∀ v,⟪e,T v⟫_ℝ=0) →
      ∀ {Wbase W : ℝ}, 1≤Wbase → 1≤W →
      (∀ i∈r,∀ k : List (Fin d→Bool), F.radius (i,k)≤1/2 ∧ (F.radius (i,k))⁻¹≤Wbase) →
      (max 1 (r.card:ℝ))*Cmask*Wbase≤W →
      ∀ (word : List (Fin (Module.finrank ℝ V))), word.length≤J →
      ∀ i : Fin (endpointWordSplits word).length, ∀ v : V,
      ‖star (normalizedEndpointWord (fun k=>stdOrthonormalBasis ℝ V k) ((endpointWordSplits word)[i]).1
        (fun z=>bCanonicalReachedCoeff F N n r w₀ b o C z₀ (gnomonicChart e T z)) W v)‖≤Cword := by
  obtain ⟨Cmask,hCmask,Hmask⟩ := anchoredAngularSymbol_uniform_jets (E:=E)
    (I:=MaskDescriptor) (K:=List (Fin d→Bool)) dim J
  obtain ⟨Cword,hCword,Hword⟩ := shellReachedWord_uniform_bound (E:=E) (V:=V) J
  refine ⟨Cmask,hCmask,Cword,hCword,?_⟩
  intro F N n r w₀ b o C z₀ e T he ho Wbase W hWbase hW hr hbudget word hw i v
  let c := bCanonicalReachedCoeff F N n r w₀ b o C z₀
  have hc : ContDiff ℝ ∞ c := bCanonicalReachedCoeff_smooth F N n r w₀ b o C z₀
  have hEq : c=fun q=>anchoredAngularSymbol F n r w₀
      (fun D (_:E)=>(bCanonicalAmbientAnchor b o C N D z₀).val) (fun _=>1) (0,q) := by
    funext q
    simp [c,bCanonicalReachedCoeff,anchoredAngularSymbol,FullAnchorTests.toBAnchor,FullAnchorTests.mask]
  have hjet (w:E) (hw:‖w‖=1) (k:ℕ) (hk:k≤J) : ‖iteratedFDeriv ℝ k c w‖≤1*W^k := by
    rw [hEq,one_mul]
    have H := Hmask F n r w₀
      (fun D (_:E)=>(bCanonicalAmbientAnchor b o C N D z₀).val) (fun _=>1) (fun _=>by simp)
      Wbase hWbase hr 0
      ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩ k hk
    exact H.trans (pow_le_pow_left₀ (by positivity) hbudget k)
  have hh := endpointWordSplits_order word ((endpointWordSplits word)[i]) (List.getElem_mem _)
  have hi : ((endpointWordSplits word)[i]).1.length≤J := by omega
  rw [norm_star]
  simpa only [c,mul_one] using Hword e T he ho c hc hW (zero_le_one : (0:ℝ)≤1)
    hjet _ hi v
end
end Falconer
