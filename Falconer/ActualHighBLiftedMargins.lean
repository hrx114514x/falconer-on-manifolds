import Falconer.ActualHighDirectDescriptorData
import Falconer.ActualLiteralNamedFullCarrier
open Set
namespace Falconer
noncomputable section

/-- The actual high branch uses the unmodified full original list at its
base depth. The same longest active descriptor bound therefore pays
both the high Gaussian inverse contraction and the first B descent. -/
theorem actual_high_B_lifted_margins (A : ℕ→ℝ)
    {q N a t p v s : ℕ} (hq : 0<q) (hs : s≤q)
    (htN : t≤N) (hwidth : a+100*q<t)
    (hp : IsSelectedRepresentative A q N a t p)
    (hhalf : 2*p≤a+t) (hpv : p≤v) (hvt : v≤t) (hnear : t-v<s) :
    let L := actualDescentActiveLength A q N a t a
    a<p ∧ (p,p-a,false)∈actualNamedActiveDescriptors A q N a t a ∧
      20*s≤v-a ∧ 10*s≤v-p ∧ p-a≤v-p+2*s ∧
      L≤v-p+2*s ∧ 2*L≤v-a+2*s ∧
      ∀ D∈actualNamedActiveDescriptors A q N a t a, D.2.1≤L := by
  dsimp only
  obtain ⟨hmem,hva,hvp,hpa,hbound⟩ :=
    actual_high_descriptor_B_data A hq hs htN hwidth hp hhalf hpv hvt hnear
  have ha : a<p := by
    have H := selecting_inner_margins hq hp.1
    omega
  let L := actualDescentActiveLength A q N a t a
  have hmax : ∀ D∈actualNamedActiveDescriptors A q N a t a,D.2.1≤L := by
    intro D hD
    exact actualDescentActiveLength_bound A D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2
  have hL : L≤v-p+2*s := by
    unfold L actualDescentActiveLength
    apply Finset.sup_le
    intro D hD
    exact (hbound D (Finset.mem_filter.mp hD).1).2
  have h2L : 2*L≤v-a+2*s := by
    have H : L≤(v-a+2*s)/2 := by
      unfold L actualDescentActiveLength
      apply Finset.sup_le
      intro D hD
      have := (hbound D (Finset.mem_filter.mp hD).1).1
      omega
    omega
  exact ⟨ha,Finset.mem_filter.mpr ⟨hmem,ha⟩,hva,hvp,hpa,hL,h2L,hmax⟩
end
end Falconer
