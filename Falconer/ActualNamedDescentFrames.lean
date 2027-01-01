import Falconer.ActualPaidDescentGlobal

open Set
namespace Falconer
noncomputable section

/-- A positive state carries just its interval; an angular state
also keeps the actual original base descriptor interval. -/
inductive ActualDescentFrame
  | positive (a t i : ℕ)
  | angular (a₀ t₀ a v i : ℕ)
  deriving DecidableEq

def ActualDescentFrame.start : ActualDescentFrame→ℕ
  | .positive a _ _ => a
  | .angular _ _ a _ _ => a

def ActualDescentFrame.finish : ActualDescentFrame→ℕ
  | .positive _ t _ => t
  | .angular _ _ _ v _ => v

def ActualDescentFrame.isAngular : ActualDescentFrame→Bool
  | .positive .. => false
  | .angular .. => true

def ActualDescentFrame.rank (N : ℕ) (f : ActualDescentFrame) : ℕ :=
  N-f.start+f.finish

/-- The longest remaining descriptor is computed from the actual
fixed base list after removing exactly the reached anchors. -/
def actualDescentActiveLength (A : ℕ→ℝ) (q N a₀ t₀ a : ℕ) : ℕ :=
  ((listedMaskDescriptors A q N a₀ t₀).filter (fun desc => a<desc.1)).sup
    (fun desc => desc.2.1)

theorem actualDescentActiveLength_bound (A : ℕ→ℝ) {q N a₀ t₀ a : ℕ}
    (desc : MaskDescriptor) (hd : desc∈listedMaskDescriptors A q N a₀ t₀) (ha : a<desc.1) :
    desc.2.1≤actualDescentActiveLength A q N a₀ t₀ a := by
  unfold actualDescentActiveLength
  exact Finset.le_sup (f:=fun d : MaskDescriptor => d.2.1) (Finset.mem_filter.mpr ⟨hd,ha⟩)

theorem actualDescentActiveLength_antitone (A : ℕ→ℝ) {q N a₀ t₀ a a' : ℕ}
    (haa : a≤a') : actualDescentActiveLength A q N a₀ t₀ a'≤
      actualDescentActiveLength A q N a₀ t₀ a := by
  apply Finset.sup_le
  intro desc hd
  exact actualDescentActiveLength_bound A desc (Finset.mem_filter.mp hd).1
    (lt_of_le_of_lt haa (Finset.mem_filter.mp hd).2)

theorem actualDescentActiveLength_witness (A : ℕ→ℝ) {q N a₀ t₀ a : ℕ}
    (h : 0<actualDescentActiveLength A q N a₀ t₀ a) :
    ∃ desc∈listedMaskDescriptors A q N a₀ t₀, a<desc.1 ∧
      desc.2.1=actualDescentActiveLength A q N a₀ t₀ a := by
  let S := (listedMaskDescriptors A q N a₀ t₀).filter (fun desc => a<desc.1)
  have hn : S.Nonempty := by
    by_contra! H
    change 0<S.sup (fun desc => desc.2.1) at h
    rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sup_empty] at h
    exact (not_lt_of_ge (by rfl : (⊥:ℕ)≤0)) h
  obtain ⟨d,hd,hmax⟩ := S.exists_max_image (fun desc => desc.2.1) hn
  exact ⟨d,(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2,
    (Finset.le_sup hd).antisymm (Finset.sup_le hmax)⟩

def actualDescentSplit (A : ℕ→ℝ) (q N s a₀ t₀ a v : ℕ) : ℕ :=
  v-2*max (actualDescentActiveLength A q N a₀ t₀ a) (10*s)

/-- The exact frame transitions of the manuscript. Analytic edge
bounds are not fields of this structural relation. Every outgoing
frame is nonterminal, and every direct step uses the true longest
active descriptor from the unchanged original base list. -/
inductive ActualNamedStep (A : ℕ→ℝ) (q s N : ℕ) :
    ActualDescentFrame→ActualDescentFrame→FalconerStep→Prop
  | suffix {a t i p : ℕ} : a+100*q<t → t≤N →
      IsSelectedRepresentative A q N a t p → a+t<2*p →
      ActualNamedStep A q s N (.positive a t i) (.positive a p (i+1)) .suffix
  | low {a t i p v : ℕ} : a+100*q<t → t≤N →
      IsSelectedRepresentative A q N a t p → 2*p≤a+t → a≤v → v+s≤t →
      ActualNamedStep A q s N (.positive a t i) (.positive a v (i+1)) .low
  | high {a t i p v : ℕ} : a+100*q<t → t≤N →
      IsSelectedRepresentative A q N a t p → 2*p≤a+t → p≤v → v≤t → t-v<s →
      ActualNamedStep A q s N (.positive a t i) (.angular a t p v i) .high
  | direct {a₀ t₀ a v i : ℕ} {desc : MaskDescriptor} :
      a+100*q<v → v≤N → a₀≤a → v≤t₀ → t₀-v≤s →
      actualDescentSplit A q N s a₀ t₀ a v≤a →
      desc∈listedMaskDescriptors A q N a₀ t₀ → a<desc.1 → desc.1≤v →
      desc.2.1=actualDescentActiveLength A q N a₀ t₀ a →
      ActualNamedStep A q s N (.angular a₀ t₀ a v i) (.angular a₀ t₀ desc.1 v i) .direct
  | near {a₀ t₀ a v i : ℕ} :
      a+100*q<v → v≤N → a₀≤a → v≤t₀ → t₀-v≤s →
      a<actualDescentSplit A q N s a₀ t₀ a v →
      ActualNamedStep A q s N (.angular a₀ t₀ a v i)
        (.angular a₀ t₀ (actualDescentSplit A q N s a₀ t₀ a v) v i) .near
  | far {a₀ t₀ a v i b : ℕ} :
      a+100*q<v → v≤N → a₀≤a → v≤t₀ → t₀-v≤s →
      a<actualDescentSplit A q N s a₀ t₀ a v → a<b → b<v →
      ActualNamedStep A q s N (.angular a₀ t₀ a v i) (.positive b v (i+1)) .far

theorem ActualNamedStep.depths {A : ℕ→ℝ} {q s N : ℕ} (hq : 0<q) (hs : 0<s)
    {x y : ActualDescentFrame} {k : FalconerStep} (h : ActualNamedStep A q s N x y k) :
    x.start≤y.start ∧ y.finish≤x.finish ∧ y.start≤y.finish ∧ y.finish≤N ∧
      y.rank N<x.rank N := by
  cases h with
  | suffix hw ht hp hS =>
    have H := selecting_inner_margins hq hp.1
    simp [ActualDescentFrame.start,ActualDescentFrame.finish,ActualDescentFrame.rank]
    omega
  | low hw ht hp hS hav hvt =>
    simp [ActualDescentFrame.start,ActualDescentFrame.finish,ActualDescentFrame.rank]
    omega
  | high hw ht hp hS hpv hvt hslack =>
    have H := selecting_inner_margins hq hp.1
    simp [ActualDescentFrame.start,ActualDescentFrame.finish,ActualDescentFrame.rank]
    omega
  | direct hw hv h₁ h₂ h₃ hsplit hdesc ha hpv hL =>
    simp [ActualDescentFrame.start,ActualDescentFrame.finish,ActualDescentFrame.rank]
    omega
  | @near a₀ t₀ a v i hw hv h₁ h₂ h₃ hsplit =>
    have H : actualDescentSplit A q N s a₀ t₀ a v≤v := Nat.sub_le _ _
    simp [ActualDescentFrame.start,ActualDescentFrame.finish,ActualDescentFrame.rank]
    omega
  | far hw hv h₁ h₂ h₃ hsplit hab hbv =>
    simp [ActualDescentFrame.start,ActualDescentFrame.finish,ActualDescentFrame.rank]
    omega

theorem ActualNamedStep.suffix_drop {A : ℕ→ℝ} {q s N : ℕ} (hq : 0<q)
    {x y : ActualDescentFrame} (h : ActualNamedStep A q s N x y .suffix) :
    y.finish+q≤x.finish := by
  cases h with
  | suffix hw ht hp hS =>
    have H := selecting_inner_margins hq hp.1
    exact H.2

theorem ActualNamedStep.low_drop {A : ℕ→ℝ} {q s N : ℕ}
    {x y : ActualDescentFrame} (h : ActualNamedStep A q s N x y .low) :
    y.finish+s≤x.finish := by
  cases h
  assumption

theorem ActualNamedStep.HD_rep {A : ℕ→ℝ} {q s N : ℕ} (hq : 0<q)
    {x y : ActualDescentFrame} {k : FalconerStep} (h : ActualNamedStep A q s N x y k)
    (hk : k=.high ∨ k=.direct) :
    x.start<y.start ∧ y.start∈actualDescentRepresentatives A q N := by
  cases h <;> simp at hk
  case high hw ht hp hS hpv hvt hslack =>
    have H := selecting_inner_margins hq hp.1
    have HR := selected_is_block_representative hp
    simp only [ActualDescentFrame.start]
    exact ⟨by omega,(actualDescentRepresentatives_mem A q N _).2 ⟨HR.1,HR⟩⟩
  case direct hw hv h₁ h₂ h₃ hsplit hdesc ha hpv hL =>
    exact ⟨ha,actualDescent_descriptor_representative A hq _ hdesc⟩

theorem ActualNamedStep.high_switch {A : ℕ→ℝ} {q s N : ℕ}
    {x y : ActualDescentFrame} (h : ActualNamedStep A q s N x y .high) :
    x.isAngular=false ∧ y.isAngular=true := by cases h; exact ⟨rfl,rfl⟩

theorem ActualNamedStep.far_switch {A : ℕ→ℝ} {q s N : ℕ}
    {x y : ActualDescentFrame} (h : ActualNamedStep A q s N x y .far) :
    x.isAngular=true ∧ y.isAngular=false := by cases h; exact ⟨rfl,rfl⟩

theorem ActualNamedStep.other_switch {A : ℕ→ℝ} {q s N : ℕ}
    {x y : ActualDescentFrame} {k : FalconerStep} (h : ActualNamedStep A q s N x y k)
    (hh : k≠.high) (hf : k≠.far) : y.isAngular=x.isAngular := by
  cases h <;> simp_all [ActualDescentFrame.isAngular]


theorem ActualNamedStep.nonterminal {A : ℕ→ℝ} {q s N : ℕ}
    {x y : ActualDescentFrame} {k : FalconerStep} (h : ActualNamedStep A q s N x y k) :
    x.start+100*q<x.finish := by
  cases h <;> assumption

/-- On literal consecutive actual frames the near-step charge
condition is a theorem, not a separate path hypothesis. If the
longest original descriptor shrinks, an actual representative
was reached. Otherwise the next permitted step is exactly direct. -/
theorem ActualNamedStep.near_next_charge
    {A : ℕ→ℝ} {q s N : ℕ} (hq : 0<q) (hscale : 20*s≤100*q)
    {x y z : ActualDescentFrame} {k : FalconerStep}
    (h : ActualNamedStep A q s N x y .near) (hnext : ActualNamedStep A q s N y z k) :
    (∃ p∈actualDescentRepresentatives A q N, x.start<p ∧ p≤y.start) ∨ k=.direct := by
  cases h with
  | @near a₀ t₀ a v i hw hv h₁ h₂ h₃ hsplit =>
    let a' := actualDescentSplit A q N s a₀ t₀ a v
    let L := actualDescentActiveLength A q N a₀ t₀ a
    let L' := actualDescentActiveLength A q N a₀ t₀ a'
    have hmono : L'≤L := actualDescentActiveLength_antitone A hsplit.le
    by_cases hdrop : L'<L
    · exact Or.inl (actualDescent_near_drop_charge A hq
        (actualDescentActiveLength_witness A (by omega : 0<L))
        (fun d hd ha => actualDescentActiveLength_bound A d hd ha) hdrop)
    · have hneq : L'=L := by omega
      have hnonterminal : a'+100*q<v := hnext.nonterminal
      have hdepth : actualDescentSplit A q N s a₀ t₀ a' v=a' :=
        (actualDescent_near_unchanged_direct_depth hscale hsplit rfl hnonterminal hneq).1
      change actualDescentSplit A q N s a₀ t₀ (actualDescentSplit A q N s a₀ t₀ a v) v =
        actualDescentSplit A q N s a₀ t₀ a v at hdepth
      right
      cases hnext with
      | direct => rfl
      | near hw' hv' h₁' h₂' h₃' hsplit' => omega
      | far hw' hv' h₁' h₂' h₃' hsplit' hab hbv => omega

/-- The actual cost in each frame rule, not an independent assigned
number. Zero-cost low/near/far use only potential monotonicity. -/
def actualNamedStepCost (A : ℕ→ℝ) (x y : ActualDescentFrame) : FalconerStep→ℝ
  | .suffix => profileIntervalCost A y.finish y.finish x.finish
  | .high | .direct => profileIntervalCost A y.start x.start y.start
  | _ => 0

def actualFramePotential (A : ℕ→ℝ) (l : ℝ) (q : ℕ) (x : ActualDescentFrame) : ℝ :=
  intervalPotential A l (10*q) x.start x.finish

/-- The actual selected suffix, high and direct rules pay their exact
profile costs. The other three rules only restrict the same interval.
No independent payment inequality remains in the literal frame. -/
theorem ActualNamedStep.cost_paid
    {A : ℕ→ℝ} {l : ℝ} (hLip : ∀ m n : ℕ, m≤n → |A n-A m|≤l*((n:ℝ)-m))
    {q s N : ℕ} (hq : 0<q) (hs : 0<s) (hsq : s≤q)
    {x y : ActualDescentFrame} {k : FalconerStep} (h : ActualNamedStep A q s N x y k) :
    actualNamedStepCost A x y k≤actualFramePotential A l q y-actualFramePotential A l q x := by
  have H := h.depths hq hs
  cases h with
  | suffix hw ht hp hS =>
    exact selected_suffix_profile_cost A l hLip hq ht hw hp hS
  | @high a t i p v hw ht hp hS hpv hvt hslack =>
    have hshort : t≤v+q := by omega
    exact selected_high_profile_cost A l hLip hq ht hw hp hS hshort hvt
  | @direct a₀ t₀ a v i desc hw hv h₁ h₂ h₃ hsplit hd ha hpv hL =>
    let L := actualDescentActiveLength A q N a₀ t₀ a
    have hmax : 10*s≤L := by
      by_cases hm : 10*s≤L
      · exact hm
      · have hn : L≤10*s := by omega
        change v-2*max L (10*s)≤a at hsplit
        rw [max_eq_right hn] at hsplit
        omega
    have hnear : v≤a+2*desc.2.1 := by
      change v-2*max L (10*s)≤a at hsplit
      rw [max_eq_left hmax] at hsplit
      change desc.2.1=L at hL
      omega
    obtain ⟨b,u,hb,hu,horient,_⟩ := (mem_listedMaskDescriptors_iff A q N a₀ t₀ desc).mp hd
    have hbase : u≤v+s := hu.trans (by omega)
    exact selected_direct_profile_cost A l hLip hq horient hw hnear hbase hsq ha.le
  | low =>
    exact sub_nonneg.mpr (intervalPotential_restrict A l _ H.1 H.2.2.1 H.2.1)
  | near =>
    exact sub_nonneg.mpr (intervalPotential_restrict A l _ H.1 H.2.2.1 H.2.1)
  | far =>
    exact sub_nonneg.mpr (intervalPotential_restrict A l _ H.1 H.2.2.1 H.2.1)

end
end Falconer
