import Falconer.ActualShellSphereLiftSupport
import Falconer.ActualShellGlobalChartJets
import Falconer.ActualInverseWordExtension
import Falconer.ScaledChartJets

open Set Metric Filter
open scoped ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A nonzero actual lifted angular word forces a nonzero finite
ambient jet at that same unit direction, not just a topological
support statement. This distinction is needed because original
good direction sets need not be closed. -/
theorem shellActualSphereLift_nonzero_ambient_jet
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z, ⟪e,T z⟫_ℝ=0) (hL : ∀ t z, L (t,z)=t • e+T z)
    (hη : tsupport η⊆{w | 0<(L.symm w).1})
    (word : List (Fin (Module.finrank ℝ V))) (a : E×E→ℂ) (W : ℝ) (x w : E) (hw : ‖w‖=1)
    (ha : ContDiff ℝ ∞ (fun q => a (x,q)))
    (hn : shellActualSphereLift η L e T word a W (x,w)≠0) :
    ∃ k≤word.length, iteratedFDeriv ℝ k (fun q => a (x,q)) w≠0 := by
  classical
  have hηw : η w≠0 := by
    intro h
    exact hn (by simp [shellActualSphereLift,h])
  have ht := hη (subset_closure hηw)
  let y := shellAxialInverse L w
  let γ := gnomonicChart e T
  have hγ : ContDiff ℝ ∞ γ := gnomonicChart_contDiff e T
  have heq : γ y=w := shellAxialInverse_right e T he ho L hL w hw ht
  by_contra! hz
  let M := 1+∑ i∈Finset.range (word.length+1), ‖iteratedFDeriv ℝ i γ y‖
  have hM : 1≤M := by
    dsimp [M]
    linarith [Finset.sum_nonneg (s:=Finset.range (word.length+1)) (fun i _ => norm_nonneg (iteratedFDeriv ℝ i γ y))]
  have H := norm_iteratedFDeriv_scaled_comp_le ha hγ (δ:=1) (C:=0) (M:=M)
    (by norm_num) (by norm_num) y (n:=word.length)
    (fun i hi => by rw [heq,hz i hi]; simp)
    (fun i hi hin => by
      have hsum := Finset.single_le_sum (f:=fun k => ‖iteratedFDeriv ℝ k γ y‖)
        (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (show i<word.length+1 by omega))
      exact (show ‖iteratedFDeriv ℝ i γ y‖≤M by dsimp [M]; linarith).trans
        (le_self_pow₀ hM (by omega)))
  have Hzero : iteratedFDeriv ℝ word.length ((fun q => a (x,q)) ∘ γ) y=0 :=
    norm_eq_zero.mp (le_antisymm (by simpa using H) (norm_nonneg _))
  let axis := fun i => stdOrthonormalBasis ℝ V i
  have Hword := directionalWord_const_jet_le axis (ha.comp hγ) word 0 y
  rw [zero_add,Hzero,norm_zero,mul_zero,norm_iteratedFDeriv_zero] at Hword
  have hzword : directionalWord (fun i _ => axis i) word (fun q => a (x,γ q)) y=0 :=
    norm_eq_zero.mp (le_antisymm Hword (norm_nonneg _))
  apply hn
  change η w • (directionalWord (fun i _ => axis i) word (fun q => a (x,γ q)) y/((W^word.length:ℝ):ℂ))=0
  rw [hzword,zero_div,smul_zero]
end
end Falconer
