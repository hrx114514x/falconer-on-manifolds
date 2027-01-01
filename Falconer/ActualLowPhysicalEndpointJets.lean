import Falconer.ActualLowPhysicalEndpointMask
import Falconer.ActualAnchoredAngularJets
open Set MeasureTheory Metric Filter
open scoped ENNReal BigOperators ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- The very same endpoint symbol in the low/high bridge satisfies
the fixed-order joint angular budget, with only polynomial descriptor
count cost. At each spatial point the ambient sum is exactly one
original leaf product (or zero), so no count of spatial leaves enters. -/
theorem actualLowPhysicalEndpointMask_uniform_jets [Nontrivial E]
    (n J : ℕ) [Fact (Module.finrank ℝ E=n+1)] :
    ∃ Cstar≥(1:ℝ),∀ {d : ℕ} (N : ℕ)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
      (A : ℕ→ℝ) (q a t i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
      (pole : DirectionSphere E) (W : ℝ) (hW : 1≤W)
      (hRad : ∀ j∈listedMaskDescriptors A q N a t, ∀ z,
        F.radius (j,z)≤1/2 ∧ (F.radius (j,z))⁻¹≤W)
      (x : E) (w : DirectionSphere E) (j : ℕ) (hj : j≤J),
      ‖iteratedFDeriv ℝ j (fun z => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (x,z):ℂ)) (w:E)‖ ≤
        ((max 1 ((listedMaskDescriptors A q N a t).card:ℝ))*Cstar*W)^j := by
  classical
  -- Choose the derivative-order constants uniformly before d, the
  -- original class, or the finite list is introduced.
  choose D hD HD using fun j=>fixedVolumeDirectionMask_uniform_jets (V:=E) n j
  let Cstar := 1+∑ j∈Finset.range (J+1),D j
  have hCstar : 1≤Cstar := by
    dsimp [Cstar]
    linarith [Finset.sum_nonneg (s:=Finset.range (J+1)) (fun j _=>hD j)]
  refine ⟨Cstar,hCstar,?_⟩
  intro d N b o C₀ A q a t i F pole W hW hRad x w j hj
  by_cases hx:x∈suffixPhysicalCube b o C₀
  · obtain ⟨l,hl,hxl⟩ := C₀.exists_descend hx N
    let f := fun desc => F.mask i (desc,l.take desc.1) pole
    let g := fun z : E => ∏ desc∈listedMaskDescriptors A q N a t,f desc z
    have hg : ContDiff ℝ ∞ g := contDiff_prod (fun desc _=>F.mask_smooth i (desc,l.take desc.1) pole)
    have he : (fun z => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (x,z):ℂ)) =
        (fun z => (g z:ℂ)) := by
      funext z
      rw [actualLowPhysicalEndpointMask_leaf N b o C₀ A q a t i F pole x z ⟨l,hl⟩ hxl]
    have hvalue (desc) (hdesc:desc∈listedMaskDescriptors A q N a t) : ‖f desc (w:E)‖≤1 := by
      have H := F.mask_bounds i (desc,l.take desc.1) pole w
      simpa only [f,Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
    have hjet (desc) (hdesc:desc∈listedMaskDescriptors A q N a t) (k) (hk:k≤j) (_:0<k) :
        ‖iteratedFDeriv ℝ k (f desc) (w:E)‖≤Cstar*W^k := by
      have hDk : D k≤Cstar := by
        have hs := Finset.single_le_sum (f:=D) (fun j _=>hD j)
          (Finset.mem_range.mpr (show k<J+1 by omega))
        dsimp [Cstar]
        linarith
      exact (HD k _ _ (F.radius_pos (desc,l.take desc.1)) (hRad desc hdesc _).1 pole w).trans
        (mul_le_mul hDk (pow_le_pow_left₀ (inv_nonneg.mpr (F.radius_pos (desc,l.take desc.1)).le)
          (hRad desc hdesc _).2 _) (pow_nonneg (inv_nonneg.mpr (F.radius_pos (desc,l.take desc.1)).le) _) (zero_le_one.trans hCstar))
    have hb := maskProduct_polynomialCount (listedMaskDescriptors A q N a t) f
      (fun desc _=>F.mask_smooth i (desc,l.take desc.1) pole) hCstar (by linarith : 0≤W)
      (w:E) j hvalue hjet
    rw [he,show ‖iteratedFDeriv ℝ j (fun z=>(g z:ℂ)) (w:E)‖=‖iteratedFDeriv ℝ j g (w:E)‖ from
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    exact hb.trans (pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_right _ _) _)
  · have he : (fun z => (actualLowPhysicalEndpointMask N b o C₀ A q a t i F pole (x,z):ℂ)) = fun _=>0 := by
      funext z
      unfold actualLowPhysicalEndpointMask
      rw [Finset.sum_eq_zero (fun l _=>if_neg (fun h=>hx (C₀.descend_subset l.val h)))]
      simp
    rw [he,iteratedFDeriv_zero_fun]
    simp only [Pi.zero_apply,norm_zero]
    positivity
end
end Falconer
