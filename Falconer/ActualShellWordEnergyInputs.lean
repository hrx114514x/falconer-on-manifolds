import Falconer.ActualShellWordEnvelope
import Falconer.ActualShellPhysicalWord
import Falconer.ActualSeparatedDerivativeAssembly

/-! These are the concrete analytic inputs for a finite inverse-word
shell: measurable normalized directional derivatives, actual signed
endpoint phases, and a uniformly bounded radial coefficient. -/
open Set MeasureTheory Filter
open scoped ContDiff ENNReal BigOperators Topology
namespace Falconer
noncomputable section

theorem shellWordTag_sum {I : Type*} {N J : ℕ} (S : Fin N → ℕ → Finset (FreeMonoid I))
    (f : Fin N → ℕ → FreeMonoid I → List I×List I → ℂ) :
    (∑ z : ShellWordTag S J, f z.1 z.2.1 z.2.2.1
      (endpointWordSplits z.2.2.1.1.toList)[z.2.2.2]) =
      ∑ i : Fin N, ∑ t ∈ Finset.range J, ∑ w∈ S i t,
        ((endpointWordSplits w.toList).map (f i t w)).sum := by
  classical
  unfold ShellWordTag
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.sum_univ_eq_sum_range (fun t =>
    ∑ w : S i t, ∑ s : Fin (endpointWordSplits w.1.toList).length,
      f i t w.1 (endpointWordSplits w.1.toList)[s]) J]
  apply Finset.sum_congr rfl
  intro t ht
  calc
    _ = ∑ w : S i t, ((endpointWordSplits w.1.toList).map (f i t w.1)).sum := by
      apply Finset.sum_congr rfl
      intro w hw
      exact Fin.sum_univ_fun_getElem (endpointWordSplits w.1.toList) (f i t w.1)
    _ = _ := by
      rw [Finset.univ_eq_attach (S i t)]
      exact Finset.sum_attach (S i t) (fun w => ((endpointWordSplits w.toList).map (f i t w)).sum)

section Endpoint
variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

def shellSignedEndpointMask {I : Type*} (axis : I → V) (w : List I)
    (f : X×V → ℂ) (phase : (ℝ×V)×X → ℂ) (W : ℝ) (z : (ℝ×V)×X) : ℂ :=
  normalizedEndpointWord axis w (fun u => f (z.2,u)) W z.1.2 * phase z

theorem shellSignedEndpointMask_measurable {I : Type*} (axis : I → V) (w : List I)
    (f : X×V → ℂ) (phase : (ℝ×V)×X → ℂ) (W : ℝ)
    (hf : Measurable f) (hfs : ∀ x, ContDiff ℝ ∞ (fun u => f (x,u)))
    (hp : Measurable phase) :
    Measurable (shellSignedEndpointMask axis w f phase W) := by
  unfold shellSignedEndpointMask
  exact ((measurable_fiber_normalizedWord axis f hf hfs w W).comp
    (measurable_snd.prodMk measurable_fst.snd)).mul hp

theorem shellSignedEndpointMask_bound {I : Type*} (axis : I → V) (haxis : ∀ i, ‖axis i‖=1)
    (w : List I) (f : X×V → ℂ) (phase : (ℝ×V)×X → ℂ) {A W : ℝ}
    (hA : 0≤A) (hW : 1≤W)
    (hfs : ∀ x, ContDiff ℝ ∞ (fun u => f (x,u)))
    (hjet : ∀ x u, ‖iteratedFDeriv ℝ w.length (fun v => f (x,v)) u‖≤A*W^w.length)
    (hp : ∀ z, ‖phase z‖≤1) (z : (ℝ×V)×X) :
    ‖shellSignedEndpointMask axis w f phase W z‖≤A := by
  unfold shellSignedEndpointMask
  rw [norm_mul]
  exact (mul_le_mul (normalizedEndpointWord_bound axis haxis w _ (hfs z.2)
      z.1.2 hA hW (hjet z.2 z.1.2)) (hp z) (norm_nonneg _) hA).trans_eq (mul_one _)

end Endpoint

def shellTruncatedRadialWord (P V W : ℝ) (t l : ℕ) (r : ℝ) : ℂ :=
  if r ∈ Icc (V/2) (2*V) then (((r*P)⁻¹)^t * W^l:ℝ) else 0

theorem shellTruncatedRadialWord_measurable (P V W : ℝ) (t l : ℕ) :
    Measurable (shellTruncatedRadialWord P V W t l) := by
  unfold shellTruncatedRadialWord
  exact (Complex.continuous_ofReal.measurable.comp (((measurable_id.mul_const P).inv.pow_const t).mul_const (W^l))).ite
    measurableSet_Icc measurable_const

theorem shellTruncatedRadialWord_bound {P V W : ℝ} (hP : 0<P) (hV : 0<V) (hW : 1≤W)
    {t l : ℕ} (hl : l≤2*t) (hq : W^2/((V/2)*P)≤1) (r : ℝ) :
    ‖shellTruncatedRadialWord P V W t l r‖≤1 := by
  unfold shellTruncatedRadialWord
  split_ifs with hr
  · have hr0 : 0<r := (by positivity : 0<V/2).trans_le hr.1
    have hq' : W^2/(r*P)≤1 := by
      apply (div_le_iff₀ (mul_pos hr0 hP)).mpr
      have hh := (div_le_iff₀ (by positivity : 0<(V/2)*P)).mp hq
      have he := mul_le_mul_of_nonneg_right hr.1 hP.le
      linarith
    exact shellParent_radial_word_budget hr0 hP hW hl hq'
  · simp

end
end Falconer
