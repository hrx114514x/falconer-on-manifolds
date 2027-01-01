import Falconer.ActualLiteralNamedFullCoeff
import Falconer.ActualBCanonicalModulation
import Falconer.ActualBCanonicalPersistentCarrier

open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace ENNReal ComplexConjugate
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [HasContDiffBump E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d N : ℕ}

/-- Uniform lifted endpoint admissibility on every later active mask
subset, with unchanged Wnorm and modulation. The fixed amp envelope
pays every word up to mOrder. Thus exact child word splits preserve
the original angular symbol bounds without new assumptions. -/
theorem actualLiteralLifted_current_jet_budget_uniformN (dim J mOrder : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)]
    (η : E→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (L : (ℝ×V)≃L[ℝ] E) (e : E) (T : V→ₗᵢ[ℝ] E)
    (he : ‖e‖=1) (ho : ∀ z,⟪e,T z⟫_ℝ=0)
    (hsupp : tsupport η⊆{q | 0<(L.symm q).1}) :
    ∃ Cmask≥(1:ℝ), ∃ Camp≥(1:ℝ), ∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N)
      (a₀ t₀ a b i : ℕ) (hab : a≤b)
      (word : List (Fin (Module.finrank ℝ V))) (hword : word.length ≤ mOrder)
      (W Wjet Dscale amp : ℝ) (hDscale : 1≤Dscale) (hW : 1≤W) (hWjet : 1≤Wjet) (hamp : Camp≤amp)
      (hr : ∀ D∈actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a,
        ∀ k : List (Fin d→Bool), ctx.tests.radius (D,k)≤1/2 ∧ (ctx.tests.radius (D,k))⁻¹≤Dscale)
      (hp : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card:ℝ)*Cmask*Dscale≤W)
      (hpjet : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ b).card:ℝ)*Cmask*Dscale≤Wjet)
      (m c : E→ℂ) (hm : Measurable m) (hc : Measurable c) (hmB : ∀ x,‖m x‖≤1) (hcB : ∀ x,‖c x‖≤amp⁻¹),
      let u : ActualLiteralLiftedEndpoint E V := ⟨η,L,e,T,word,W,m,c⟩
      Measurable (u.symbol ctx a₀ t₀ b i) ∧
      (∀ x,ContDiff ℝ ∞ (fun q=>u.symbol ctx a₀ t₀ b i (x,q))) ∧
      (∀ x (q : DirectionSphere E),‖u.symbol ctx a₀ t₀ b i (x,q)‖≤1) ∧
      (∀ x (w:E),‖w‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun q=>u.symbol ctx a₀ t₀ b i (x,q)) w‖≤Wjet^j) := by
  obtain ⟨Cmask,hCmask,Camp,hCamp,H⟩ := bCanonicalCarrier_budget_persistent (E:=E) (V:=V) (H:=E) (d:=d)
    dim J mOrder η hη hηc L e T he ho hsupp
  refine ⟨Cmask,hCmask,Camp,hCamp,?_⟩
  intro N ctx a₀ t₀ a b i hab word hword W Wjet Dscale amp hDscale hW hWjet hamp hr hp hpjet m c hm hc hmB hcB
  dsimp only
  let u : ActualLiteralLiftedEndpoint E V := ⟨η,L,e,T,word,W,m,c⟩
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let r := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ b
  have hsub : r⊆s := actualNamedActiveDescriptors_antitone ctx.profile ctx.q N a₀ t₀ a b hab
  have hcard : (r.card:ℝ)≤s.card := by exact_mod_cast Finset.card_le_card hsub
  have hp' : max 1 (r.card:ℝ)*Cmask*Dscale≤W := by
    refine le_trans ?_ hp
    gcongr
  have hdesc : ∀ D∈r,D.1≤N := by
    intro D hD
    obtain ⟨b',u',hb',hu',ho',hproj⟩ := (mem_listedMaskDescriptors_iff ctx.profile ctx.q N a₀ t₀ D).mp (Finset.mem_filter.mp hD).1
    exact ho'.1.2.2.1.1
  let m' := fun x=>(amp:ℂ)*star (c x)*m x
  have hm' : Measurable m' := (measurable_const.mul (Complex.continuous_conj.measurable.comp hc)).mul hm
  have hamp' : 0<amp := by linarith
  have hmB' : ∀ x,‖m' x‖≤1 := bCanonicalCarrier_modulation_mul_bound m c hamp' hmB hcB
  have HB := H ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube 1 (MeasurableEquiv.refl E)
    m' hm' hmB' hdesc word hword W Wjet Dscale hDscale hp' hW hpjet hWjet
    (fun D hD k=>hr D (hsub hD) k.val) (fun _=>0) measurable_const 0 amp hamp
  have heq : bCanonicalCarrier ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube 1
      (MeasurableEquiv.refl E) m' η L e T word W (fun _=>(0:E)) 0 amp=
      u.symbol ctx a₀ t₀ b i := by
    rw [bCanonicalCarrier_of_modulation ctx.tests N i r ctx.pole ctx.basis ctx.origin ctx.cube 1
      (MeasurableEquiv.refl E) m c η L e T word W hamp']
    funext z
    unfold ActualLiteralLiftedEndpoint.symbol
    dsimp only [u,ActualLiteralNamedContext.angularSymbol,r]
    simp
  dsimp only at HB
  rw [heq] at HB
  exact HB

end
end Falconer
