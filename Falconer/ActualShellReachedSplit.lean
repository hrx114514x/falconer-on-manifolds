import Falconer.ActualShellSpherePhysical
import Falconer.ActualWordProductBudget
import Falconer.ActualShellFiniteAssembly
import Falconer.ActualNearShellTransform

open Set MeasureTheory Metric Filter
open scoped ENNReal ContDiff InnerProductSpace BigOperators
namespace Falconer
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Exact normalized Leibniz splitting with the reached angular
factors outside the spatial integral, keeping all multiplicities. -/
theorem normalizedEndpointWord_prod_sum {I : Type} (axis : I→V) (word : List I) (f g : V→ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V) {W : ℝ} (hW : 0<W) :
    normalizedEndpointWord axis word (fun y => f y*g y) W x =
      ∑ i : Fin (endpointWordSplits word).length,
        normalizedEndpointWord axis ((endpointWordSplits word)[i]).1 f W x *
          normalizedEndpointWord axis ((endpointWordSplits word)[i]).2 g W x := by
  unfold normalizedEndpointWord
  rw [directionalWord_normalized_endpoint_product axis word f g hf hg x hW,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hW.ne'))]
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map (endpointWordSplits word)
    (fun p => normalizedEndpointWord axis p.1 f W x * normalizedEndpointWord axis p.2 g W x)).symm

/-- The first factor is independent of the spatial point on a child
cell. Differentiating before the split (as in A) is exactly a finite
sum of differentiated remaining factors, multiplied by the angular
reached coefficients (as required after B). -/
theorem shellActualSphereLift_reached_split
    (η : E→ℝ) (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (word : List (Fin (Module.finrank ℝ V))) (a b : E×E→ℂ) (c : E→ℂ)
    (x w : E) (heq : ∀ q, a (x,q)=c q*b (x,q))
    (hc : ContDiff ℝ ∞ c) (hb : ContDiff ℝ ∞ (fun q => b (x,q)))
    {W : ℝ} (hW : 0<W) :
    shellActualSphereLift η L e T word a W (x,w) =
      ∑ i : Fin (endpointWordSplits word).length,
        normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) ((endpointWordSplits word)[i]).1
          (fun v => c (gnomonicChart e T v)) W (shellAxialInverse L w) *
        shellActualSphereLift η L e T ((endpointWordSplits word)[i]).2 b W (x,w) := by
  unfold shellActualSphereLift
  simp_rw [heq]
  have H := normalizedEndpointWord_prod_sum (fun k => stdOrthonormalBasis ℝ V k) word
    (fun v => c (gnomonicChart e T v)) (fun v => b (x,gnomonicChart e T v))
    (hc.comp (gnomonicChart_contDiff e T)) (hb.comp (gnomonicChart_contDiff e T)) (shellAxialInverse L w) hW
  rw [H,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Complex.real_smul]
  ring

/-- Pointwise coefficient norm bound for a reached block of the
original mask product, after gnomonic pulling back and normalized
differentiation. No extra scale W is lost. -/
theorem shellReachedWord_uniform_bound (N : ℕ) :
    ∃ C≥(0:ℝ), ∀ (e : E) (T : V→ₗᵢ[ℝ] E), ‖e‖=1 →
      (∀ z, ⟪e,T z⟫_ℝ=0) → ∀ (c : E→ℂ), ContDiff ℝ ∞ c →
      ∀ {W B : ℝ}, 1≤W → 0≤B →
      (∀ w, ‖w‖=1 → ∀ k≤N, ‖iteratedFDeriv ℝ k c w‖≤B*W^k) →
      ∀ (word : List (Fin (Module.finrank ℝ V))), word.length≤N →
      ∀ v : V,
        ‖normalizedEndpointWord (fun k => stdOrthonormalBasis ℝ V k) word
          (fun y => c (gnomonicChart e T y)) W v‖≤C*B := by
  obtain ⟨C,hC,H⟩ := shellCell_global_ambient_mask_jets (E:=V) (V:=E) N
  refine ⟨C,hC,?_⟩
  intro e T he ho c hc W B hW hB hj word hword v
  exact normalizedEndpointWord_bound _ (fun k => (stdOrthonormalBasis ℝ V).orthonormal.1 k)
    word _ (hc.comp (gnomonicChart_contDiff e T)) v (mul_nonneg hC hB) hW (H e T he ho c hc hW hB hj v _ hword)

end
end Falconer
