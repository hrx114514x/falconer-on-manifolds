import Falconer.ActualDescentPathCounts

open scoped BigOperators
namespace Falconer
noncomputable section

/-- The actual profile-length near rule: if a nonterminal near child
does not remove a longest descriptor, the next angular rule has
its near split depth equal to the child's start, so it is direct. -/
theorem actualDescent_near_unchanged_direct_depth
    {q s a v L a' L' : ℕ}
    (hscale : 20*s≤100*q)
    (hnear : a<v-2*max L (10*s))
    (hchild : a'=v-2*max L (10*s))
    (hnonterminal : a'+100*q<v)
    (hunchanged : L'=L) :
    v-2*max L' (10*s)=a' ∧ 10*s≤L := by
  have hmax : 10*s≤L := by
    by_contra! h
    rw [max_eq_right h.le] at hnear hchild
    omega
  exact ⟨by rw [hunchanged,hchild],hmax⟩

/-- Every actual near step either reaches a fixed original
representative or must next be direct (unless terminal).
The length decrease is proved using the unchanged actual base list. -/
theorem actualDescent_near_charge_or_direct
    (A : ℕ→ℝ) {q N a₀ t₀ a a' v L L' s : ℕ} (hq : 0<q)
    (hscale : 20*s≤100*q)
    (hnear : a<v-2*max L (10*s))
    (hchild : a'=v-2*max L (10*s))
    (hnonterminal : a'+100*q<v)
    (hLa : ∃ desc∈listedMaskDescriptors A q N a₀ t₀, a<desc.1 ∧ desc.2.1=L)
    (hL' : ∀ desc∈listedMaskDescriptors A q N a₀ t₀, a'<desc.1 → desc.2.1≤L')
    (hlength : L'≤L) :
    (∃ p∈actualDescentRepresentatives A q N, a<p ∧ p≤a') ∨
      v-2*max L' (10*s)=a' := by
  by_cases h : L'<L
  · exact Or.inl (actualDescent_near_drop_charge A hq hLa hL' h)
  · exact Or.inr (actualDescent_near_unchanged_direct_depth hscale hnear hchild hnonterminal (by omega)).1

/-- The full expensive and low-step counts on the actual schedule.
High/direct steps strictly reach true fixed original representatives.
Far steps switch back to positive states. Near steps either reach an
actual representative or pair with the next direct step.
No count is paid by the total dyadic depth for expensive steps. -/
theorem actualDescent_schedule_count
    (A : ℕ→ℝ) (q s N n : ℕ) (hq : 0<q) (hs : 0<s)
    (a t : ℕ→ℕ) (kind : ℕ→FalconerStep) (angular : ℕ→Bool)
    (ht0 : t 0≤N)
    (hamono : ∀ j<n, a j≤a (j+1)) (htmono : ∀ j<n, t (j+1)≤t j)
    (hsuffix : ∀ j<n, kind j=.suffix → t (j+1)+q≤t j)
    (hlow : ∀ j<n, kind j=.low → t (j+1)+s≤t j)
    (hHD : ∀ j<n, kind j=.high ∨ kind j=.direct →
      a j<a (j+1) ∧ a (j+1)∈actualDescentRepresentatives A q N)
    (hhigh : ∀ j<n, kind j=.high → angular j=false ∧ angular (j+1)=true)
    (hfar : ∀ j<n, kind j=.far → angular j=true ∧ angular (j+1)=false)
    (hother : ∀ j<n, kind j≠.high → kind j≠.far → angular (j+1)=angular j)
    (hnear : ∀ j<n, kind j=.near →
      (∃ p∈actualDescentRepresentatives A q N, a j<p ∧ p≤a (j+1)) ∨
      (j+1<n ∧ kind (j+1)=.direct) ∨ j+1=n) :
    ((Finset.range n).filter (fun j => kind j≠.low)).card ≤ 4*(N/q)+5 ∧
    ((Finset.range n).filter (fun j => kind j=.low)).card ≤ N/s ∧
    n≤4*(N/q)+5+N/s := by
  classical
  let T := actualDescentRepresentatives A q N
  let HD := (Finset.range n).filter (fun j => kind j=.high ∨ kind j=.direct)
  let low := (Finset.range n).filter (fun j => kind j=.low)
  let nonlow := (Finset.range n).filter (fun j => kind j≠.low)
  have hT := actualDescentRepresentatives_card A (N:=N) hq
  have hsubHD : HD⊆Finset.range n := fun j hj => (Finset.mem_filter.mp hj).1
  have hHDcard : HD.card≤T.card := descent_representative_count HD T (fun j => a (j+1))
    (fun j hj => (hHD j (Finset.mem_range.mp (hsubHD hj)) (Finset.mem_filter.mp hj).2).2)
    (actualDescent_charges_injective a n hamono HD hsubHD _ (fun j hj =>
      ⟨(hHD j (Finset.mem_range.mp (hsubHD hj)) (Finset.mem_filter.mp hj).2).1,le_rfl⟩))
  have hS := descent_decrease_count t n q
    ((Finset.range n).filter (fun j => kind j=.suffix))
    (Finset.filter_subset _ _) htmono (fun j hj => hsuffix j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      (Finset.mem_filter.mp hj).2)
  have hL := descent_decrease_count t n s low (Finset.filter_subset _ _) htmono
    (fun j hj => hlow j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2)
  have hScard : ((Finset.range n).filter (fun j => kind j=.suffix)).card*q≤N :=
    hS.trans ((Nat.sub_le _ _).trans ht0)
  have hLcard : low.card≤N/s := (Nat.le_div_iff_mul_le hs).mpr (hL.trans ((Nat.sub_le _ _).trans ht0))
  have hFar := actualDescent_far_episode_count kind angular n hhigh hfar hother
  have hNear := actualDescent_near_count A q N n a kind hamono hnear
  have H := descent_nonlow_count_bound kind n q N T.card hq hScard hHDcard hFar hNear
  have hNonlow : nonlow.card≤4*(N/q)+5 := by
    change nonlow.card≤_ at H
    change T.card≤_ at hT
    omega
  have hsum : nonlow.card+low.card=n := by
    have hdis : Disjoint nonlow low := by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
    rw [← Finset.card_union_of_disjoint hdis]
    dsimp [nonlow,low]
    have he : (Finset.range n).filter (fun j => kind j≠.low)∪
        (Finset.range n).filter (fun j => kind j=.low)=Finset.range n := by
      ext j
      simp
      tauto
    rw [he,Finset.card_range]
  exact ⟨hNonlow,hLcard,by omega⟩
end
end Falconer
