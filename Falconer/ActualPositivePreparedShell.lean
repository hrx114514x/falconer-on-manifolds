import Falconer.ActualChargedOriginalLp
import Falconer.ActualChargedTransfer
open Set MeasureTheory Filter
open scoped ENNReal NNReal symmDiff
namespace Falconer
noncomputable section
/-- Explicit fixed original relation and prepared shell data. Γ_N
may have mass outside Γ, exactly as in the odd coarse filter; the
original weighted cutoff law is not replaced by the retained-set
indicator. This packages the already proved analytic transfer's
mass and shell conditions, not its conclusion. -/
def ActualPositivePreparedShell {X : Type*} [MeasurableSpace X]
    (m : Measure X) (D : X→ℝ) (rel : Set X) : Prop :=
  ∃ Γ : Set X,MeasurableSet Γ ∧ 0 < m (Γ ∩ rel) ∧
  ∃ ΓN G : ℕ→Set X,(∀ N,MeasurableSet (ΓN N) ∧ MeasurableSet (G N) ∧ G N⊆ΓN N) ∧
  ∃ w : ℝ→ℝ,Measurable w ∧
  ∃ wmin wmax : ℝ,0<wmin ∧ (∀ y,wmin≤w y) ∧ (∀ y,w y≤wmax) ∧
  ∃ mask : ℕ→X→ℝ≥0∞,(∀ N,Measurable (mask N)) ∧ (∀ N x,mask N x≤1) ∧
    (∀ N x,x∈G N→mask N x=1) ∧
  ∃ c d A B e γ : ℝ,0≤A ∧ 0≤B ∧ 0<e ∧ 0<γ ∧
    (∀ᵐ x ∂m.restrict Γ,D x∈Icc c d) ∧
    (∀ n : ℕ,m (Γ∆ΓN (n+1))+m (ΓN (n+1)\G (n+1))≤
       ENNReal.ofReal (A*((2:ℝ)^(n+1))^(-e))) ∧
    (∀ n : ℕ,let R := (2:ℝ)^(n+1)
      let τ := (m.withDensity ((ΓN (n+1)).indicator
        (fun x=>ENNReal.ofReal (w (D x))*mask (n+1) x))).map D
      (∫⁻ r in Icc (R/2) (2*R),ENNReal.ofReal (‖spatialMeasureFourier τ r‖^2))≤
        ENNReal.ofReal (B*R^(-γ)))

theorem actual_positive_prepared_shell_AC
    {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (D : X→ℝ) (hD : Measurable D) (rel : Set X)
    (h : ActualPositivePreparedShell m D rel) :
    ∃ Γ : Set X,MeasurableSet Γ ∧ 0 < m (rel ∩ Γ) ∧ (m.restrict Γ).map D≪volume := by
  obtain ⟨Γ,hΓ,hΓpos,ΓN,G,hG,w,hw,wmin,wmax,hmin,hwmin,hwmax,
    mask,hmask,hmask1,hplateau,c,d,A,B,e,γ,hA,hB,he,hγ,hSupp,hRate,hShell⟩ := h
  haveI : IsFiniteMeasure (m.withDensity (Γ.indicator (fun x=>ENNReal.ofReal (w (D x))))) :=
    charged_bounded_density_finite _ _ _ ENNReal.ofReal_lt_top
      (fun x=>(indicator_le_self _ _ x).trans (ENNReal.ofReal_le_ofReal (hwmax _)))
  haveI : ∀ n,IsFiniteMeasure (m.withDensity ((ΓN n).indicator
    (fun x=>ENNReal.ofReal (w (D x))*mask n x))) :=
    fun n=>charged_bounded_density_finite _ _ _ ENNReal.ofReal_lt_top
      (fun x=>(indicator_le_self _ _ x).trans ( (mul_le_of_le_one_right (zero_le _) (hmask1 n x)).trans
        (ENNReal.ofReal_le_ofReal (hwmax _))))
  obtain ⟨p,hp,f,hfm,hfn,hfi,hfp,hEq⟩ :=
    charged_masked_original_fixed_law_Lp m D hD Γ hΓ ΓN G (fun N=>(hG N).1)
      (fun N=>(hG N).2.1) (fun N=>(hG N).2.2) w hw wmin wmax hmin hwmin hwmax mask hmask hmask1 hplateau
      c d A B e γ hA hB he hγ hSupp hRate hShell
  refine ⟨Γ,hΓ,by rwa [inter_comm],?_⟩
  rw [hEq]
  exact withDensity_absolutelyContinuous _ _
end
end Falconer
