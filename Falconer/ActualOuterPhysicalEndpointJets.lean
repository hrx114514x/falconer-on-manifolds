import Falconer.ActualOuterPhysicalEndpointMask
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
theorem actualOuterPhysicalEndpointMask_uniform_jets [Nontrivial E]
    (n J : ℕ) [Fact (Module.finrank ℝ E=n+1)] :
    ∃ Cstar≥(1:ℝ),∀ {d : ℕ} (N : ℕ)
      (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
      (A : ℕ→ℝ) (q c i : ℕ) (F : FullAnchorTests (SuffixAnchorIndex d) E)
      (pole : DirectionSphere E) (W : ℝ) (hW : 1≤W)
      (hRad : ∀ j∈outerMaskDescriptors A q N c, ∀ z,
        F.radius (j,z)≤1/2 ∧ (F.radius (j,z))⁻¹≤W)
      (x : E) (w : DirectionSphere E) (j : ℕ) (hj : j≤J),
      ‖iteratedFDeriv ℝ j (fun z => (actualOuterPhysicalEndpointMask N b o C₀ A q c i F pole (x,z):ℂ)) (w:E)‖ ≤
        ((max 1 ((outerMaskDescriptors A q N c).card:ℝ))*Cstar*W)^j := by
  classical
  -- Choose the derivative-order constants uniformly before d, the
  -- original class, or the finite list is introduced.
  choose D hD HD using fun j=>fixedVolumeDirectionMask_uniform_jets (V:=E) n j
  let Cstar := 1+∑ j∈Finset.range (J+1),D j
  have hCstar : 1≤Cstar := by
    dsimp [Cstar]
    linarith [Finset.sum_nonneg (s:=Finset.range (J+1)) (fun j _=>hD j)]
  refine ⟨Cstar,hCstar,?_⟩
  intro d N b o C₀ A q c i F pole W hW hRad x w j hj
  by_cases hx:x∈suffixPhysicalCube b o C₀
  · obtain ⟨l,hl,hxl⟩ := C₀.exists_descend hx N
    let f := fun desc => F.mask i (desc,l.take desc.1) pole
    let g := fun z : E => ∏ desc∈outerMaskDescriptors A q N c,f desc z
    have hg : ContDiff ℝ ∞ g := contDiff_prod (fun desc _=>F.mask_smooth i (desc,l.take desc.1) pole)
    have he : (fun z => (actualOuterPhysicalEndpointMask N b o C₀ A q c i F pole (x,z):ℂ)) =
        (fun z => (g z:ℂ)) := by
      funext z
      rw [actualOuterPhysicalEndpointMask_leaf N b o C₀ A q c i F pole x z ⟨l,hl⟩ hxl]
    have hvalue (desc) (hdesc:desc∈outerMaskDescriptors A q N c) : ‖f desc (w:E)‖≤1 := by
      have H := F.mask_bounds i (desc,l.take desc.1) pole w
      simpa only [f,Real.norm_eq_abs,abs_of_nonneg H.1] using H.2
    have hjet (desc) (hdesc:desc∈outerMaskDescriptors A q N c) (k) (hk:k≤j) (_:0<k) :
        ‖iteratedFDeriv ℝ k (f desc) (w:E)‖≤Cstar*W^k := by
      have hDk : D k≤Cstar := by
        have hs := Finset.single_le_sum (f:=D) (fun j _=>hD j)
          (Finset.mem_range.mpr (show k<J+1 by omega))
        dsimp [Cstar]
        linarith
      exact (HD k _ _ (F.radius_pos (desc,l.take desc.1)) (hRad desc hdesc _).1 pole w).trans
        (mul_le_mul hDk (pow_le_pow_left₀ (inv_nonneg.mpr (F.radius_pos (desc,l.take desc.1)).le)
          (hRad desc hdesc _).2 _) (pow_nonneg (inv_nonneg.mpr (F.radius_pos (desc,l.take desc.1)).le) _) (zero_le_one.trans hCstar))
    have hb := maskProduct_polynomialCount (outerMaskDescriptors A q N c) f
      (fun desc _=>F.mask_smooth i (desc,l.take desc.1) pole) hCstar (by linarith : 0≤W)
      (w:E) j hvalue hjet
    rw [he,show ‖iteratedFDeriv ℝ j (fun z=>(g z:ℂ)) (w:E)‖=‖iteratedFDeriv ℝ j g (w:E)‖ from
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hg.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    exact hb.trans (pow_le_pow_left₀ (by positivity) (by gcongr; exact le_max_right _ _) _)
  · have he : (fun z => (actualOuterPhysicalEndpointMask N b o C₀ A q c i F pole (x,z):ℂ)) = fun _=>0 := by
      funext z
      unfold actualOuterPhysicalEndpointMask
      rw [Finset.sum_eq_zero (fun l _=>if_neg (fun h=>hx (C₀.descend_subset l.val h)))]
      simp
    rw [he,iteratedFDeriv_zero_fun]
    simp only [Pi.zero_apply,norm_zero]
    positivity
/-- The actual [0,c] and tail mask list has usable derivative scale
from the schedule itself, not an independently chosen angular width.
All lengths are ≤(N-c)/2 and the R^{-50σ} angular smoothing is kept. -/
theorem outer_mask_actual_radius_schedule {d : ℕ} (A : ℕ→ℝ)
    {q N c : ℕ} (hq : 0<q) (hc : c≤N) (hc4 : 4*c≤N)
    {σ r₀ : ℝ} (hr₀ : 0<r₀) (hrsmall : r₀≤1/2)
    (hscale : 0≤((N:ℝ)-c)/2-50*σ*N)
    (F : FullAnchorTests (SuffixAnchorIndex d) E)
    (hF : ∀ desc z,F.radius (desc,z)=r₀/directionTestScale ((2:ℝ)^N) σ desc.2.1) :
    let W := r₀⁻¹*(2:ℝ)^(((N:ℝ)-c)/2-50*σ*N)
    1≤W ∧ ∀ j∈outerMaskDescriptors A q N c,∀ z,
      F.radius (j,z)≤1/2 ∧ (F.radius (j,z))⁻¹≤W := by
  dsimp only
  let W := (2:ℝ)^(((N:ℝ)-c)/2-50*σ*N)
  have hW : 1≤W := Real.one_le_rpow (by norm_num) hscale
  have hrinv : 1≤r₀⁻¹ := (one_le_inv₀ hr₀).mpr (by linarith)
  refine ⟨by exact one_le_mul_of_one_le_of_one_le hrinv hW,?_⟩
  intro j hj z
  obtain ⟨hanchor,hlen⟩ := outerMaskDescriptors_length A hq hc hc4 j hj
  have hS : 1≤directionTestScale ((2:ℝ)^N) σ j.2.1 := le_max_left _ _
  have hpos : 0<directionTestScale ((2:ℝ)^N) σ j.2.1 := zero_lt_one.trans_le hS
  rw [hF]
  constructor
  · exact (div_le_self hr₀.le hS).trans hrsmall
  · have H : directionTestScale ((2:ℝ)^N) σ j.2.1≤W := by
      unfold directionTestScale
      apply max_le hW
      rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
      dsimp [W]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hlenR : (2:ℝ)*(j.2.1:ℝ)≤(N:ℝ)-c := by
        have he : (2:ℝ)*(j.2.1:ℝ)+c≤(N:ℝ) := by exact_mod_cast (show 2*j.2.1+c≤N by omega)
        linarith
      nlinarith
    rw [inv_div,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hr₀.le)

end
end Falconer
