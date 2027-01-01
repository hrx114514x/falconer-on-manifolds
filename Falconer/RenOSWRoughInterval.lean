import Falconer.RenOSWIterate
import Falconer.RenOSWDenseGeneratedInterval
import Falconer.RenOSWFourierOne
import Falconer.RenScalarRectHomogeneous
import Falconer.RenScalarGeneratedUnitRough

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators
set_option maxHeartbeats 500000

/-- Only the elementary finite Marstrand input of the new OSW proof
is required by the scalar stage. Its precise interface is a fixed
dimension and positive mesh entropy density, with genuinely original
product points, not a sum-product/projection theorem. -/
def renOSWFiniteMarstrand : Prop :=
  ∀ κ C : ℝ, 0 < κ  →  0 < C  →
    ∃ n : ℕ, 0 < n ∧ ∃ lam : ℝ, 0 < lam ∧
      ∀ (h : ℝ), 0 < h  →  h ≤ 1  →
      ∀ (ι : Type) [Fintype ι] (w x : ι → ℝ),
      (∀i,0 ≤ w i)  →  (∑i,w i=1)  →  (∀i,|x i| ≤ C)  →
      (∀r≥h,∀c,renFiniteBallMass w x r c ≤ C*r^κ)  →
      ∃ v : Fin n → ℝ, (∀i,(1/2:ℝ) ≤ v i ∧ v i ≤ 1) ∧
        ∃ P : Finset ℝ,
          (P:Set ℝ)⊆Set.range (fun f : Fin n → ι=>∑i,v i*x (f i)) ∧
          (∀a∈P,∀b∈P,a≠b → h ≤ |a-b|) ∧ lam ≤ h*(P.card:ℝ)

/-- From the elementary finite Marstrand theorem, the OSW elimination
and dense interval argument provide unit scalar generation at rough
precision, unconditionally as soon as that elementary input is proved. -/
theorem renOSW_rough_interval {α : ℝ} (hα : 0 < α) (hM : renOSWFiniteMarstrand) :
    ∃ J : ℕ,∀ᶠ R : ℝ in atTop,
      ∀ B : Finset ℝ,∀ w : ℝ → ℝ,
      0∈B  →  1∈B  →  (∀ y∈B,0 ≤ y ∧ y ≤ 1)  →  (∀ y∈B,0 ≤ w y)  →
      (∑ y∈B,w y)=1  →
      (∀c r,R⁻¹ ≤ r  →  r ≤ 1  →  renSliceScalarMass B w c r ≤ 2*(2*r)^α)  →
      ∀t : ℝ, |t| ≤ 1  →  ∃ a∈renScalarGenerated (B:Set ℝ) J,|t-a| ≤ R^(-1/16:ℝ) := by
  let C₀ := 2*(2:ℝ)^α
  have hC₀ : 2 ≤ C₀ := by unfold C₀; linarith [Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hα.le]
  obtain ⟨n,hn,lam,hlam,H⟩ := hM α C₀ hα (by linarith)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst n
  obtain ⟨J,C,hC,Hit⟩ := renOSW_iterate.{0,0} m (by norm_num : (0:ℝ) ≤ 1) hlam
  obtain ⟨J',Hint⟩ := renOSW_dense_generated_interval hlam hC renRealProductFourierDecay_one
  refine ⟨J+J',?_⟩
  filter_upwards [Hint,eventually_ge_atTop (2:ℝ)] with R HR hR
  intro B w h₀ h₁ hB hw ht hf t htarg
  have hR0 : 0 < R := by linarith
  let h:=R⁻¹
  have hh : 0 < h := inv_pos.mpr hR0
  have hh1 : h ≤ 1 := (inv_le_one₀ hR0).2 (by linarith)
  let W := fun i : ↥B=>w i
  let X := fun i : ↥B=>(i:ℝ)
  have hW : ∀i,0 ≤ W i := fun i=>hw i i.property
  have hWt : ∑i,W i=1 := by
    rw [←Finset.sum_subtype B (fun _=>Iff.rfl)]
    exact ht
  have hX : ∀i,|X i| ≤ 1 := fun i=>by
    unfold X
    rw [abs_of_nonneg (hB i i.property).1]
    exact (hB i i.property).2
  have hb (r c : ℝ) (hr : h ≤ r) : renFiniteBallMass W X r c ≤ C₀*r^α := by
    by_cases hr1 : r ≤ 1
    · have he : renFiniteBallMass W X r c=renSliceScalarMass B w c r := by
        unfold renFiniteBallMass renSliceScalarMass
        rw [Finset.sum_filter]
        exact (Finset.sum_subtype B (fun _=>Iff.rfl) (fun a : ℝ=>if |a-c| ≤ r then w a else 0)).symm
      rw [he]
      apply (hf c r hr hr1).trans_eq
      unfold C₀
      rw [Real.mul_rpow (by norm_num) (hh.le.trans hr)]
      ring
    · apply (renFiniteBallMass_le_one W X hW hWt r c).trans
      have H' : 1 ≤ r^α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hr1)) hα.le
      nlinarith only [mul_le_mul (by linarith : (1:ℝ) ≤ C₀) H' zero_le_one (by linarith : 0 ≤ C₀)]
  obtain ⟨v,hv,P,hP,hsep,hmass⟩ := H h hh hh1 (↥B) W X hW hWt
    (fun i=>(hX i).trans (by linarith)) (fun r hr c=>hb r c hr)
  have hfib (a : ↥P) : ∃ f : Fin (m+1) → ↥B, (∑i,v i*X (f i))=(a:ℝ) := hP a.property
  choose f hf' using hfib
  let Y := fun (a : ↥P) (i : Fin (m+1))=>X (f a i)
  have hmass' : lam ≤ h*(Fintype.card ↥P:ℝ) := by simpa using hmass
  have hsep' : ∀a b : ↥P,a≠b → h ≤ |(∑i∈(Finset.univ : Finset (Fin (m+1))),v i*Y a i)-
      (∑i∈(Finset.univ : Finset (Fin (m+1))),v i*Y b i)| := by
    intro a b hab
    simp only [Y]
    rw [hf',hf']
    exact hsep a a.property b b.property (fun h=>hab (Subtype.ext h))
  obtain ⟨y,hyg,hyb,hys⟩ := Hit (Fin (m+1)) (↥P) Finset.univ v Y (B:Set ℝ) 0 h
    (by simp) (fun i _=>hv i) h₀ h₁ hh hh1 hmass'
    (fun a i=>(f a i).property) (fun a i=>hX (f a i)) hsep'
  obtain ⟨u,hu,he⟩ := HR (↥P) y (B:Set ℝ) J h₀ h₁ hmass'
    (fun a=>by simpa using hyg a) hyb hys t htarg
  exact ⟨u,hu,he⟩

end
end Falconer
