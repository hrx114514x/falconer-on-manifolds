import Falconer.ActualBCanonicalLiftBudget
import Falconer.ActualLiteralNamedNearReached
import Falconer.ActualDescriptorSymbolBudget
import Falconer.ActualNamedFarSupport
import Falconer.ActualLiteralDirectConversion
open Set MeasureTheory Metric Filter
open scoped ContDiff ENNReal BigOperators InnerProductSpace
namespace Falconer
noncomputable section
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {d : ℕ}

/-- The original raw angular state has a true unit-amplitude smooth
and measurable full-sphere mask, with uniform current derivative
budget. This does not impose any common cap on the independent angles. -/
theorem actualLiteralRaw_endpoint_budget_uniformN (dim J : ℕ)
    [Fact (Module.finrank ℝ E=dim+1)] :
    ∃ Cmask≥(1:ℝ),∀ {N : ℕ} (ctx : ActualLiteralNamedContext E d N)
      (a₀ t₀ a i : ℕ) (m : E→ℂ) (hm:Measurable m) (hmB:∀ x,‖m x‖≤1)
      (Dscale W : ℝ) (hDscale:1≤Dscale)
      (hr : ∀ D∈actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a,
        ∀ k : List (Fin d→Bool),ctx.tests.radius (D,k)≤1/2 ∧ (ctx.tests.radius (D,k))⁻¹≤Dscale)
      (hW : max 1 ((actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a).card:ℝ)*Cmask*Dscale≤W),
      Measurable (ctx.angularSymbol a₀ t₀ a i m) ∧
      (∀ x,ContDiff ℝ ∞ (fun q=>ctx.angularSymbol a₀ t₀ a i m (x,q))) ∧
      (∀ x (q:DirectionSphere E),‖ctx.angularSymbol a₀ t₀ a i m (x,q)‖≤1) ∧
      (∀ x (w:E),‖w‖=1→∀ j≤J,‖iteratedFDeriv ℝ j (fun q=>ctx.angularSymbol a₀ t₀ a i m (x,q)) w‖≤W^j) := by
  obtain ⟨Cmask,hCmask,H⟩ := bCanonicalAnchoredSymbol_uniform_jets (E:=E) (d:=d) dim J
  refine ⟨Cmask,hCmask,?_⟩
  intro N ctx a₀ t₀ a i m hm hmB Dscale W hDscale hr hW
  let s := actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a
  let anc := bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N
  have hdesc (D:MaskDescriptor) (hD:D∈s) : D.1≤N := by
    obtain ⟨b',u',hb',hu',ho',hproj⟩ := (mem_listedMaskDescriptors_iff ctx.profile ctx.q N a₀ t₀ D).mp (Finset.mem_filter.mp hD).1
    exact ho'.1.2.2.1.1
  have hA (D:MaskDescriptor) (hD:D∈s) (k:BCanonicalAnchor d N) : MeasurableSet {x | anc D x=k} :=
    bCanonicalAmbientAnchor_fibre_measurable ctx.basis ctx.origin ctx.cube N D (hdesc D hD) k
  have hm' : Measurable (ctx.angularSymbol a₀ t₀ a i m) :=
    anchoredAngularSymbol_measurable (ctx.tests.toBAnchor N) i s ctx.pole anc m hm hA
  have hs (x:E) : ContDiff ℝ ∞ (fun q=>ctx.angularSymbol a₀ t₀ a i m (x,q)) :=
    anchoredAngularSymbol_smooth (ctx.tests.toBAnchor N) i s ctx.pole anc m x
  have hj (x w:E) (hw:‖w‖=1) (j:ℕ) (hj:j≤J) :
      ‖iteratedFDeriv ℝ j (fun q=>ctx.angularSymbol a₀ t₀ a i m (x,q)) w‖≤W^j :=
    (H N (ctx.tests.toBAnchor N) i s ctx.pole anc m hmB Dscale hDscale
      (fun D hD k=>hr D hD k.val) x ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩ j hj).trans
      (pow_le_pow_left₀ (by positivity) hW _)
  refine ⟨hm',hs,?_,hj⟩
  intro x q
  simpa using hj x q (mem_sphere_zero_iff_norm.mp q.property) 0 (Nat.zero_le J)

/-- The actual raw nonzero mask passes the same original parallel
test at the true child's physical anchor. No cap or word lift is
introduced. -/
theorem actualLiteralRaw_original_test
    (ctx : ActualLiteralNamedContext E d N) (a₀ t₀ a i p g : ℕ) (hp:p≤N)
    (hmem:(p,p-g,false)∈actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a)
    (path : List (Fin d→Bool)) (hlen:path.length=p)
    (x:E) (hx:x∈SuffixParent ctx.basis ctx.origin ctx.cube path)
    (m:E→ℂ) (q:DirectionSphere E)
    (hnz:ctx.angularSymbol a₀ t₀ a i m (x,q)≠0) :
    q∈ctx.tests.good (i+1) ((p,p-g,false),path) := by
  have HH := anchoredAngularSymbol_tsupport_tests (ctx.tests.toBAnchor N) i
    (actualNamedActiveDescriptors ctx.profile ctx.q N a₀ t₀ a) ctx.pole q
    (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N) m x (subset_closure hnz) (p,p-g,false) hmem
  have heq : (bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N (p,p-g,false) x).val=path := by
    rw [bCanonicalAmbientAnchor_at_child ctx.basis ctx.origin ctx.cube N p hp path hlen (p,p-g,false) le_rfl hx,
      List.take_of_length_le (by rw [hlen])]
  have HH' := HH.1
  change q∈ctx.tests.good (i+1) ((p,p-g,false),(bCanonicalAmbientAnchor ctx.basis ctx.origin ctx.cube N (p,p-g,false) x).val) at HH'
  simpa [heq] using HH'
end
end Falconer
