import Falconer.ActualNamedDescentFrames
import Falconer.ActualBScaleBudget
import Falconer.ActualDirectionBuffer
open Set
namespace Falconer
noncomputable section

/-- The exact original high-frequency branch supplies [a,p] and
all actual B dyadic margins, with the full original descriptor
lengths bounded before any reached masks are dropped. -/
theorem actual_high_descriptor_B_data (A : ℕ→ℝ)
    {q N a t p v s : ℕ} (hq : 0<q) (hs : s≤q)
    (htN : t≤N) (hwidth : a+100*q<t) (hp : IsSelectedRepresentative A q N a t p)
    (hhalf : 2*p≤a+t) (hpv : p≤v) (hvt : v≤t) (hnear : t-v<s) :
    (p,p-a,false)∈listedMaskDescriptors A q N a t ∧
      20*s≤v-a ∧ 10*s≤v-p ∧ p-a≤v-p+2*s ∧
      (∀ D∈listedMaskDescriptors A q N a t,2*D.2.1≤v-a+2*s ∧ D.2.1≤v-p+2*s) := by
  have ham := selecting_inner_margins hq hp.1
  have hpa : a≤p := by omega
  have hlen : p-a≤t-p := by omega
  have hD := (selected_full_descriptor hq htN hwidth hp).1
  rw [min_eq_left hlen] at hD
  refine ⟨(mem_listedMaskDescriptors_iff A q N a t _).mpr hD,by omega,by omega,by omega,?_⟩
  intro D hD'
  obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff A q N a t D).mp hD'
  have hspan := descriptor_origin_span hq ho.1
  omega

/-- The literal direct frame uses the true longest remaining original
descriptor. Its parallel test at g=max(a,p-L) is still in the same
active original list and supplies the required B interval margins. -/
theorem actual_direct_descriptor_B_data (A : ℕ→ℝ)
    {q N a₀ t₀ a v s : ℕ} (hq : 0<q) (hs : s≤q)
    (hwidth : a+100*q<v) (hbase : t₀-v≤s) (hvt : v≤t₀)
    (hSplit : actualDescentSplit A q N s a₀ t₀ a v≤a)
    (desc : MaskDescriptor) (hd : desc∈listedMaskDescriptors A q N a₀ t₀)
    (had : a<desc.1) (hdv : desc.1≤v)
    (hL : desc.2.1=actualDescentActiveLength A q N a₀ t₀ a) :
    let p := desc.1
    let L := desc.2.1
    let g := max a (p-L)
    10*s≤L ∧ v≤a+2*L ∧ a≤g ∧ g<p ∧ g≤a+s ∧ 10*s≤v-p ∧
      p-a≤v-p+2*s ∧ L≤v-p+2*s ∧
      (p,p-g,false)∈(listedMaskDescriptors A q N a₀ t₀).filter (fun d=>a<d.1) ∧
      (∀ D∈(listedMaskDescriptors A q N a₀ t₀).filter (fun d=>a<d.1),D.2.1≤L) := by
  dsimp only
  have hh : v-2*max desc.2.1 (10*s)≤a := by
    simpa [actualDescentSplit,←hL] using hSplit
  have hLm : 10*s≤desc.2.1 := by
    by_contra! h
    rw [max_eq_right h.le] at hh
    omega
  rw [max_eq_left hLm] at hh
  have hnear : v≤a+2*desc.2.1 := by omega
  have hdesc := (mem_listedMaskDescriptors_iff A q N a₀ t₀ desc).mp hd
  obtain ⟨b,u,hb,hu,ho,_⟩ := hdesc
  have hmargin := direct_anchor_margins hq ho.1 hnear (show u≤v+s by omega)
  have hspan := descriptor_origin_span hq ho.1
  have hg : desc.1-desc.2.1≤ max a (desc.1-desc.2.1) := le_max_right _ _
  have hgp : max a (desc.1-desc.2.1)<desc.1 := by omega
  have hpar := profile_descriptor_supplies_parallel
    ((mem_listedMaskDescriptors_iff A q N a₀ t₀ desc).mp hd) hg hgp
  refine ⟨hLm,hnear,le_max_left _ _,hgp,hmargin.1,by omega,by omega,by omega,
    Finset.mem_filter.mpr ⟨(mem_listedMaskDescriptors_iff A q N a₀ t₀ _).mpr hpar,had⟩,?_⟩
  intro D hD
  rw [hL]
  exact actualDescentActiveLength_bound A D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2
end
end Falconer
