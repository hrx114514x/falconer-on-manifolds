import Falconer.IntervalPotentialPayment

/-! Selecting intervals of depth blocks and the endpoint margins needed for
the three positive-payment transitions in §5–6 of geo_eikonal/geodesic.md.
All arithmetic is on integer-valued (natural-number) depths. No analytic
transition estimates are asserted here. -/

namespace Falconer

/-- First depth of the block containing x. -/
def selectingBlockStart (q x : Nat) : Nat := q * (x / q)

/-- Last depth of that block, clipped at the maximum depth N. -/
def selectingBlockEnd (q N x : Nat) : Nat :=
  min N (selectingBlockStart q x + (q - 1))

/-- The union of blocks wholly contained in [a+q,t-q], including a possibly
short final block. -/
def SelectingInner (q N a t x : Nat) : Prop :=
  x ≤ N ∧ a + q ≤ selectingBlockStart q x ∧
    selectingBlockEnd q N x + q ≤ t

theorem selecting_block_start_le (q x : Nat) :
    selectingBlockStart q x ≤ x := by
  exact Nat.mul_div_le _ _

theorem selecting_block_start_close {q : Nat} (hq : 0 < q) (x : Nat) :
    x < selectingBlockStart q x + q := by
  have h := Nat.mod_lt x hq
  have hd := Nat.div_add_mod x q
  unfold selectingBlockStart
  omega

theorem selecting_block_start_mono {q x y : Nat} (hq : 0 < q) (hxy : x ≤ y) :
    selectingBlockStart q x ≤ selectingBlockStart q y := by
  apply Nat.mul_le_mul_left
  apply (Nat.le_div_iff_mul_le hq).2
  exact Nat.le_trans (Nat.div_mul_le_self x q) hxy

theorem selecting_block_end_mono {q N x y : Nat} (hq : 0 < q) (hxy : x ≤ y) :
    selectingBlockEnd q N x ≤ selectingBlockEnd q N y := by
  have hm := selecting_block_start_mono hq hxy
  unfold selectingBlockEnd
  omega

theorem selecting_block_end_ge {q N x : Nat} (hq : 0 < q) (hx : x ≤ N) :
    x ≤ selectingBlockEnd q N x := by
  have h := selecting_block_start_close hq x
  unfold selectingBlockEnd
  omega

theorem selecting_block_end_close (q N x : Nat) :
    selectingBlockEnd q N x ≤ x + q := by
  have h := selecting_block_start_le q x
  unfold selectingBlockEnd
  omega

theorem selecting_inner_margins {q N a t x : Nat}
    (hq : 0 < q) (hx : SelectingInner q N a t x) :
    a + q ≤ x ∧ x + q ≤ t := by
  have hlo := selecting_block_start_le q x
  have hhi := selecting_block_end_ge hq hx.1
  have hlow := hx.2.1
  have hhigh := hx.2.2
  omega

/-- The inner interval contains every depth at distance at least 2q
from both endpoints. -/
theorem selecting_inner_contains_core {q N a t x : Nat}
    (hq : 0 < q) (ht : t ≤ N) (hl : a + 2*q ≤ x)
    (hr : x + 2*q ≤ t) : SelectingInner q N a t x := by
  have hlo := selecting_block_start_close hq x
  have hhi := selecting_block_end_close q N x
  unfold SelectingInner
  omega

/-- A nonterminal interval always has a whole-block depth from which a
representative may be chosen. -/
theorem selecting_inner_nonempty {q N a t : Nat}
    (hq : 0 < q) (ht : t ≤ N) (hwidth : a + 100*q < t) :
    ∃ x, SelectingInner q N a t x :=
  ⟨a + 2*q, selecting_inner_contains_core hq ht (by omega) (by omega)⟩

/-- Between any two inner depths, all depths belong to the inner interval. -/
theorem selecting_inner_convex {q N a t x y z : Nat} (hq : 0 < q)
    (hx : SelectingInner q N a t x) (hz : SelectingInner q N a t z)
    (hxy : x ≤ y) (hyz : y ≤ z) : SelectingInner q N a t y := by
  have hlo := selecting_block_start_mono hq hxy
  have hhi := selecting_block_end_mono (N := N) hq hyz
  unfold SelectingInner at *
  omega

/-- A block stays eligible throughout its own set of depths. -/
theorem selecting_inner_of_same_block {q N a t x y : Nat}
    (hx : SelectingInner q N a t x) (hy : y ≤ N)
    (hblock : x / q = y / q) : SelectingInner q N a t y := by
  have hstart : selectingBlockStart q x = selectingBlockStart q y := by
    unfold selectingBlockStart
    rw [hblock]
  have hend : selectingBlockEnd q N x = selectingBlockEnd q N y := by
    unfold selectingBlockEnd
    rw [hstart]
  exact ⟨hy, hstart ▸ hx.2.1, hend ▸ hx.2.2⟩

/-- Every eligible representative is separated from each origin endpoint
by at least q. -/
theorem selecting_anchor_length {q N b u p : Nat}
    (hq : 0 < q) (hp : SelectingInner q N b u p) :
    q ≤ min (p-b) (u-p) := by
  have hm := selecting_inner_margins hq hp
  omega

/-- A left test descriptor with anchor p, length L, and an origin's
selected representative p, supplies every shorter parallel test. -/
def OriginDescriptor (q N b u p L : Nat) : Prop :=
  b + 100*q < u ∧ u ≤ N ∧ SelectingInner q N b u p ∧
    0 < L ∧ L ≤ min (p-b) (u-p)

theorem descriptor_origin_span {q N b u p L : Nat}
    (hq : 0 < q) (h : OriginDescriptor q N b u p L) :
    b + L ≤ p ∧ p + L ≤ u ∧ b + 2*L ≤ u := by
  have hmargin := selecting_inner_margins hq h.2.2.1
  have hlen := h.2.2.2.2
  omega

theorem descriptor_origin_shorter {q N b u p L g : Nat}
    (hp : OriginDescriptor q N b u p L) (hg : p - L ≤ g) (hgp : g < p) :
    OriginDescriptor q N b u p (p - g) := by
  exact ⟨hp.1, hp.2.1, hp.2.2.1, by omega, by have := hp.2.2.2.2; omega⟩

/-- Descriptors collected from all nonterminal subintervals of a base.
This existential union automatically removes repetitions; it includes
both orientations at anchor p. The projection orientation can only
occur when p is right of the midpoint and L=u-p. -/
def ListedDescriptor (q N a t p L : Nat) (projection : Bool) : Prop :=
  ∃ b u, a ≤ b ∧ u ≤ t ∧ OriginDescriptor q N b u p L ∧
    (projection = true → 2*p > b+u ∧ L = u-p)

theorem descriptor_lists_nested {q N a t a' t' p L : Nat} {proj : Bool}
    (ha : a ≤ a') (ht : t' ≤ t)
    (hd : ListedDescriptor q N a' t' p L proj) :
    ListedDescriptor q N a t p L proj := by
  obtain ⟨b,u,hb,hu,ho,hp⟩ := hd
  exact ⟨b,u, by omega, by omega, ho,hp⟩

theorem descriptor_supplies_parallel {q N a t p L g : Nat} {proj : Bool}
    (hd : ListedDescriptor q N a t p L proj) (hg : p-L ≤ g) (hgp : g < p) :
    ListedDescriptor q N a t p (p-g) false := by
  obtain ⟨b,u,hb,hu,ho,_⟩ := hd
  exact ⟨b,u,hb,hu,descriptor_origin_shorter ho hg hgp, by simp⟩

/-- Suffix: the larger member j of a gap-10q pair in [a,p]
belongs to the actual selecting inner interval of [a,t]. -/
theorem suffix_payment_inner {q N a t p i j : Nat}
    (hq : 0 < q) (hp : SelectingInner q N a t p)
    (hai : a ≤ i) (hgap : i + 10*q ≤ j) (hjp : j ≤ p) :
    SelectingInner q N a t j := by
  have hlo := selecting_block_start_close hq j
  have hhi := selecting_block_end_mono (N := N) hq hjp
  unfold SelectingInner at *
  omega

/-- High: the smaller member i of a gap-10q pair in [p,v]
belongs to the selecting inner interval of [a,t]. -/
theorem high_payment_inner {q N a t p v i j : Nat}
    (hq : 0 < q) (hp : SelectingInner q N a t p)
    (hpi : p ≤ i) (hgap : i + 10*q ≤ j) (hjv : j ≤ v) (hvt : v ≤ t)
    (htN : t ≤ N) : SelectingInner q N a t i := by
  have hlo := selecting_block_start_mono hq hpi
  have hhi := selecting_block_end_close q N i
  unfold SelectingInner at *
  omega

/-- A low-profile depth i0 not in the origin's selecting interval, on the
left of its anchor, lies strictly before b+2q. -/
theorem excluded_left_of_anchor {q N b u p i0 : Nat}
    (hq : 0 < q) (hp : SelectingInner q N b u p)
    (hi0p : i0 ≤ p) (hex : ¬ SelectingInner q N b u i0) : i0 < b+2*q := by
  have hlo := selecting_block_start_close hq i0
  have hhi := selecting_block_end_mono (N := N) hq hi0p
  unfold SelectingInner at *
  omega

/-- Direct: if a left minimizer is not selecting, the smaller member of the
child pair necessarily is selecting for the chosen longest descriptor origin.
Only the origin descriptor span and the direct-case width are required. -/
theorem direct_payment_inner {q N b u p L a v i0 i j : Nat}
    (hq : 0 < q) (hd : OriginDescriptor q N b u p L)
    (hai0 : a ≤ i0) (hi0p : i0 ≤ p)
    (hex : ¬ SelectingInner q N b u i0) (hwidth : v ≤ a+2*L)
    (hpi : p ≤ i) (hgap : i+10*q ≤ j) (hjv : j ≤ v) :
    SelectingInner q N b u i := by
  have hp := hd.2.2.1
  have hbefore := excluded_left_of_anchor hq hp hi0p hex
  have hspan := descriptor_origin_span hq hd
  have hlo := selecting_block_start_mono hq hpi
  have hhi := selecting_block_end_close q N i
  have huN := hd.2.1
  unfold SelectingInner at *
  omega

theorem suffix_child_width {q a t p : Nat}
    (hwidth : a+100*q < t) (hmid : a+t < 2*p) : a+10*q ≤ p := by omega

theorem high_child_width {q a t p v : Nat}
    (hwidth : a+100*q < t) (hmid : 2*p ≤ a+t)
    (hnear : t ≤ v+q) : p+10*q ≤ v := by omega

/-- The actual direct-case midpoint and truncation bounds, using the
origin's right endpoint margin. s denotes the available retained-base
terminal-depth allowance (at most q in the payment). -/
theorem direct_anchor_margins {q N b u p L a v s : Nat}
    (hq : 0 < q) (hd : OriginDescriptor q N b u p L)
    (hwidth : v ≤ a+2*L) (hbase : u ≤ v+s) :
    max a (p-L) ≤ a+s ∧
    2*p ≤ a+v+2*s ∧
    p+L ≤ v+s := by
  have hspan := descriptor_origin_span hq hd

  omega

theorem direct_child_width {q N b u p L a v s : Nat}
    (hq : 0 < q) (hd : OriginDescriptor q N b u p L)
    (hwidth : v ≤ a+2*L) (hbase : u ≤ v+s)
    (hnonterminal : a+100*q < v) (hs : s ≤ q) :
    p+10*q ≤ v := by
  have hspan := descriptor_origin_span hq hd
  omega


/-- The finite inner union is an interval with endpoint margins ≤2q. -/
theorem selecting_inner_interval {q N a t p : Nat}
    (hq : 0 < q) (ht : t ≤ N) (hwidth : a+100*q < t)
    (hp : SelectingInner q N a t p) :
    ∃ lo hi, lo ≤ a+2*q ∧ t ≤ hi+2*q ∧ lo ≤ p ∧ p ≤ hi ∧
      ∀ x, SelectingInner q N a t x ↔ lo ≤ x ∧ x ≤ hi := by
  classical
  let S := (Finset.range (N+1)).filter (SelectingInner q N a t)
  have hmem (x : Nat) : x ∈ S ↔ SelectingInner q N a t x := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      exact ⟨by have := h.1; omega, h⟩
  have hne : S.Nonempty := ⟨p, (hmem p).2 hp⟩
  let lo := S.min' hne
  let hi := S.max' hne
  have hlo : SelectingInner q N a t lo := (hmem lo).1 (S.min'_mem hne)
  have hhi : SelectingInner q N a t hi := (hmem hi).1 (S.max'_mem hne)
  have hcore₁ := selecting_inner_contains_core hq ht (x:=a+2*q) (a:=a) (by omega) (by omega)
  have hcore₂ := selecting_inner_contains_core hq ht (x:=t-2*q) (a:=a) (by omega) (by omega)
  have hl := S.min'_le _ ((hmem _).2 hcore₁)
  have hh := S.le_max' _ ((hmem _).2 hcore₂)
  refine ⟨lo, hi, hl, ?_, S.min'_le _ ((hmem _).2 hp),
    S.le_max' _ ((hmem _).2 hp), ?_⟩
  · dsimp [hi]
    omega
  · intro x
    constructor
    · intro hx
      exact ⟨S.min'_le _ ((hmem _).2 hx), S.le_max' _ ((hmem _).2 hx)⟩
    · rintro ⟨hlx,hxh⟩
      exact selecting_inner_convex hq hlo hhi hlx hxh

/-- The canonical representative of a whole block minimizes A on its
depths, with ties broken by the least depth. -/
def IsBlockRepresentative (A : Nat → ℝ) (q N p : Nat) : Prop :=
  p ≤ N ∧ ∀ x, x ≤ N → x/q = p/q →
    A p ≤ A x ∧ (A p = A x → p ≤ x)

/-- The selected anchor minimizes A in the entire inner interval.
The canonical tie-break ensures it is also the fixed block representative,
so selecting among representatives gives exactly this rule. -/
def IsSelectedRepresentative (A : Nat → ℝ) (q N a t p : Nat) : Prop :=
  SelectingInner q N a t p ∧
    ∀ x, SelectingInner q N a t x → A p ≤ A x ∧ (A p = A x → p ≤ x)

theorem selected_is_block_representative {A : Nat → ℝ} {q N a t p : Nat}
    (hp : IsSelectedRepresentative A q N a t p) :
    IsBlockRepresentative A q N p := by
  refine ⟨hp.1.1, fun x hx hblock => hp.2 x ?_⟩
  exact selecting_inner_of_same_block hp.1 hx hblock.symm

theorem exists_selected_representative (A : Nat → ℝ) {q N a t : Nat}
    (hq : 0 < q) (ht : t ≤ N) (hwidth : a+100*q < t) :
    ∃ p, IsSelectedRepresentative A q N a t p := by
  classical
  let S := (Finset.range (N+1)).filter (SelectingInner q N a t)
  have hmem (x : Nat) : x ∈ S ↔ SelectingInner q N a t x := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      exact ⟨by have := h.1; omega, h⟩
  obtain ⟨x,hx⟩ := selecting_inner_nonempty hq ht hwidth
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image A ⟨x,(hmem x).2 hx⟩
  let T := S.filter (fun y => A y = A m)
  have hT : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  let p := T.min' hT
  have hp := Finset.mem_filter.mp (T.min'_mem hT)
  refine ⟨p, (hmem p).1 hp.1, fun y hy => ⟨?_,?_⟩⟩
  · rw [hp.2]
    exact hmin y ((hmem y).2 hy)
  · intro heq
    exact T.min'_le y (Finset.mem_filter.mpr ⟨(hmem y).2 hy, heq.symm.trans hp.2⟩)

theorem selected_representative_unique {A : Nat → ℝ} {q N a t p r : Nat}
    (hp : IsSelectedRepresentative A q N a t p)
    (hr : IsSelectedRepresentative A q N a t r) : p = r := by
  have hp' := hp.2 r hr.1
  have hr' := hr.2 p hp.1
  have heq := le_antisymm hp'.1 hr'.1
  exact le_antisymm (hp'.2 heq) (hr'.2 heq.symm)

/-- The original interval of an actual descriptor with the selected
anchor, including the profile-minimizing property. -/
def ProfileOriginDescriptor (A : Nat → ℝ) (q N b u p L : Nat) : Prop :=
  OriginDescriptor q N b u p L ∧ IsSelectedRepresentative A q N b u p

/-- The descriptor list for the actual fixed representatives. -/
def ProfileListedDescriptor (A : Nat → ℝ) (q N a t p L : Nat) (projection : Bool) : Prop :=
  ∃ b u, a ≤ b ∧ u ≤ t ∧ ProfileOriginDescriptor A q N b u p L ∧
    (projection = true → 2*p > b+u ∧ L = u-p)

theorem profile_descriptor_lists_nested {A : Nat → ℝ} {q N a t a' t' p L : Nat}
    {proj : Bool} (ha : a ≤ a') (ht : t' ≤ t)
    (hd : ProfileListedDescriptor A q N a' t' p L proj) :
    ProfileListedDescriptor A q N a t p L proj := by
  obtain ⟨b,u,hb,hu,ho,hp⟩ := hd
  exact ⟨b,u, by omega, by omega, ho,hp⟩

theorem profile_descriptor_supplies_parallel {A : Nat → ℝ} {q N a t p L g : Nat}
    {proj : Bool} (hd : ProfileListedDescriptor A q N a t p L proj)
    (hg : p-L ≤ g) (hgp : g < p) :
    ProfileListedDescriptor A q N a t p (p-g) false := by
  obtain ⟨b,u,hb,hu,ho,_⟩ := hd
  exact ⟨b,u,hb,hu,⟨descriptor_origin_shorter ho.1 hg hgp, ho.2⟩, by simp⟩

/-- The longest possible descriptor of a selected anchor is supplied
by the originating interval; the right projection is present exactly
when the anchor is to the right of its midpoint. -/
theorem selected_full_descriptor {A : Nat → ℝ} {q N b u p : Nat}
    (hq : 0 < q) (hu : u ≤ N) (hwidth : b+100*q < u)
    (hp : IsSelectedRepresentative A q N b u p) :
    ProfileListedDescriptor A q N b u p (min (p-b) (u-p)) false ∧
    (b+u < 2*p → ProfileListedDescriptor A q N b u p (u-p) true) := by
  have hlen := selecting_anchor_length hq hp.1
  have hmar := selecting_inner_margins hq hp.1
  refine ⟨⟨b,u,le_rfl,le_rfl,⟨⟨hwidth,hu,hp.1,by omega,le_rfl⟩, hp⟩,by simp⟩,?_⟩
  intro hh
  exact ⟨b,u,le_rfl,le_rfl,⟨⟨hwidth,hu,hp.1,by omega,by omega⟩,hp⟩,by simp [hh]⟩

/-- Compose actual block selection with the suffix payment, rather than
leaving the interval or anchor minimum as an abstract supplied premise. -/
theorem selected_suffix_payment (A : Nat → ℝ) (l : ℝ)
    (hLip : ∀ m n : Nat, m ≤ n → |A n-A m| ≤ l*((n:ℝ)-m))
    {q N a t p m : Nat} (hq : 0 < q) (ht : t ≤ N)
    (hwidth : a+100*q < t) (hp : IsSelectedRepresentative A q N a t p)
    (hsuffix : a+t < 2*p) (hm : IsDepthMinimum A p t m) :
    A p - A m ≤ intervalPotential A l (10*q) a p -
      intervalPotential A l (10*q) a t := by
  obtain ⟨lo,hi,hlo,hhi,hlop,hphi,hinterval⟩ :=
    selecting_inner_interval hq ht hwidth hp.1
  exact intervalPotential_suffix_payment A l hLip hwidth hsuffix hlo hphi
    (fun n h₁ h₂ => (hp.2 n ((hinterval n).2 ⟨h₁,h₂⟩)).1) hm

theorem selected_high_payment (A : Nat → ℝ) (l : ℝ)
    (hLip : ∀ m n : Nat, m ≤ n → |A n-A m| ≤ l*((n:ℝ)-m))
    {q N a t p v m : Nat} (hq : 0 < q) (ht : t ≤ N)
    (hwidth : a+100*q < t) (hp : IsSelectedRepresentative A q N a t p)
    (hhalf : 2*p ≤ a+t) (hshort : t ≤ v+q) (hvt : v ≤ t)
    (hm : IsDepthMinimum A a p m) :
    A p - A m ≤ intervalPotential A l (10*q) p v -
      intervalPotential A l (10*q) a t := by
  obtain ⟨lo,hi,hlo,hhi,hlop,hphi,hinterval⟩ :=
    selecting_inner_interval hq ht hwidth hp.1
  exact intervalPotential_high_payment A l hLip hwidth hhalf hshort hvt hlop hhi
    (fun n h₁ h₂ => (hp.2 n ((hinterval n).2 ⟨h₁,h₂⟩)).1) hm

/-- Actual direct-descriptor payment with retained-base tolerance s≤q. -/
theorem selected_direct_payment (A : Nat → ℝ) (l : ℝ)
    (hLip : ∀ m n : Nat, m ≤ n → |A n-A m| ≤ l*((n:ℝ)-m))
    {q N b u p L a v s m : Nat} (hq : 0 < q)
    (hd : ProfileOriginDescriptor A q N b u p L)
    (hwidth : a+100*q < v) (hnear : v ≤ a+2*L)
    (hbase : u ≤ v+s) (hs : s ≤ q) (hm : IsDepthMinimum A a p m) :
    A p - A m ≤ intervalPotential A l (10*q) p v -
      intervalPotential A l (10*q) a v := by
  obtain ⟨lo,hi,hlo,hhi,hlop,hphi,hinterval⟩ :=
    selecting_inner_interval hq hd.1.2.1 hd.1.1 hd.2.1
  have hspan := descriptor_origin_span hq hd.1
  have hmargin := direct_anchor_margins hq hd.1 hnear hbase
  exact intervalPotential_direct_payment A l hLip hwidth hnear hspan.2.2
    (by omega) hlop hphi hlo hhi
    (fun n h₁ h₂ => (hd.2.2 n ((hinterval n).2 ⟨h₁,h₂⟩)).1) hm


theorem block_representative_unique {A : Nat → ℝ} {q N p r : Nat}
    (hp : IsBlockRepresentative A q N p) (hr : IsBlockRepresentative A q N r)
    (hblock : p/q = r/q) : p = r := by
  have hp' := hp.2 r hr.1 hblock.symm
  have hr' := hr.2 p hp.1 hblock
  have heq := le_antisymm hp'.1 hr'.1
  exact le_antisymm (hp'.2 heq) (hr'.2 heq.symm)

/-- Every actual block has a representative, including a clipped last block. -/
theorem exists_block_representative (A : Nat → ℝ) {q N x : Nat} (hx : x ≤ N) :
    ∃ p, IsBlockRepresentative A q N p ∧ p/q = x/q := by
  classical
  let S := (Finset.range (N+1)).filter (fun y : Nat => y/q = x/q)
  have hmem (y : Nat) : y ∈ S ↔ y ≤ N ∧ y/q = x/q := by
    simp [S, Nat.lt_succ_iff]
  obtain ⟨m,hm,hmin⟩ := S.exists_min_image A ⟨x,(hmem x).2 ⟨hx,rfl⟩⟩
  let T := S.filter (fun y => A y = A m)
  have hT : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  let p := T.min' hT
  have hp := Finset.mem_filter.mp (T.min'_mem hT)
  have hpS := (hmem p).1 hp.1
  refine ⟨p,⟨hpS.1,fun y hy hyq => ⟨?_,?_⟩⟩,hpS.2⟩
  · rw [hp.2]
    exact hmin y ((hmem y).2 ⟨hy,hyq.trans hpS.2⟩)
  · intro heq
    exact T.min'_le y (Finset.mem_filter.mpr
      ⟨(hmem y).2 ⟨hy,hyq.trans hpS.2⟩, heq.symm.trans hp.2⟩)

/-- Every least-profile eligible representative is the minimizer on all
of the eligible depths, using the minimum of the block containing each
tested point. The tie-break agrees with the unique canonical anchor. -/
theorem selected_from_block_representatives {A : Nat → ℝ} {q N a t p : Nat}
    (hp : SelectingInner q N a t p) (_hrep : IsBlockRepresentative A q N p)
    (hmin : ∀ r, SelectingInner q N a t r → IsBlockRepresentative A q N r →
      A p ≤ A r ∧ (A p = A r → p ≤ r)) :
    IsSelectedRepresentative A q N a t p := by
  refine ⟨hp,fun x hx => ?_⟩
  obtain ⟨r,hr,hrx⟩ := exists_block_representative A hx.1
  have hrInner := selecting_inner_of_same_block hx hr.1 hrx.symm
  have hpr := hmin r hrInner hr
  have hrxA := hr.2 x hx.1 hrx.symm
  refine ⟨hpr.1.trans hrxA.1,fun hpx => ?_⟩
  have hEqpr : A p = A r := by linarith [hpr.1,hrxA.1]
  have hEqrx : A r = A x := hEqpr.symm.trans hpx
  exact (hpr.2 hEqpr).trans (hrxA.2 hEqrx)

/-- Active descriptors are bounded finite triples; choose the actual
longest length (with either orientation) and retain its origin. -/
theorem exists_longest_active_descriptor (A : Nat → ℝ) {q N a₀ t₀ a : Nat}
    (hq : 0 < q)
    (hne : ∃ p L proj, a < p ∧ ProfileListedDescriptor A q N a₀ t₀ p L proj) :
    ∃ p L proj b u, a < p ∧ a₀ ≤ b ∧ u ≤ t₀ ∧
      ProfileOriginDescriptor A q N b u p L ∧
      (proj = true → 2*p > b+u ∧ L = u-p) ∧
      ∀ r M orient, a < r → ProfileListedDescriptor A q N a₀ t₀ r M orient → M ≤ L := by
  classical
  let S := (((Finset.range (N+1)).product (Finset.range (N+1))).product
    (Finset.univ : Finset Bool)).filter
      (fun x : (Nat × Nat) × Bool => a < x.1.1 ∧
        ProfileListedDescriptor A q N a₀ t₀ x.1.1 x.1.2 x.2)
  have hmem (p L : Nat) (proj : Bool) :
      ((p,L),proj) ∈ S ↔ a < p ∧ ProfileListedDescriptor A q N a₀ t₀ p L proj := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨b,u,hb,hu,ho,_⟩ := h.2
      have hs := descriptor_origin_span hq ho.1
      have hN := ho.1.2.1
      apply Finset.mem_filter.mpr
      refine ⟨?_,h⟩
      apply Finset.mem_product.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_range.mpr (by change p < N+1; omega), Finset.mem_range.mpr (by change L < N+1; omega)⟩
  obtain ⟨p,L,proj,hact,hlist⟩ := hne
  obtain ⟨⟨⟨p',L'⟩,proj'⟩,hm,hmax⟩ :=
    S.exists_max_image (fun x => x.1.2) ⟨((p,L),proj),(hmem p L proj).2 ⟨hact,hlist⟩⟩
  obtain ⟨hpAct,b,u,hb,hu,ho,hproj⟩ := (hmem p' L' proj').1 hm
  exact ⟨p',L',proj',b,u,hpAct,hb,hu,ho,hproj,
    fun r M orient hact' hlist' => hmax ((r,M),orient) ((hmem r M orient).2 ⟨hact',hlist'⟩)⟩

/-- Actual costs k, not merely a supplied comparison against a depth value. -/
theorem selected_suffix_profile_cost (A : Nat → ℝ) (l : ℝ)
    (hLip : ∀ m n : Nat, m ≤ n → |A n-A m| ≤ l*((n:ℝ)-m))
    {q N a t p : Nat} (hq : 0 < q) (ht : t ≤ N)
    (hwidth : a+100*q < t) (hp : IsSelectedRepresentative A q N a t p)
    (hsuffix : a+t < 2*p) :
    profileIntervalCost A p p t ≤ intervalPotential A l (10*q) a p -
      intervalPotential A l (10*q) a t := by
  have hmargin := selecting_inner_margins hq hp.1
  obtain ⟨m,hm,heq⟩ := depthMinimumValue_spec A (a:=p) (t:=t) (by omega)
  unfold profileIntervalCost
  rw [heq]
  exact selected_suffix_payment A l hLip hq ht hwidth hp hsuffix hm

theorem selected_high_profile_cost (A : Nat → ℝ) (l : ℝ)
    (hLip : ∀ m n : Nat, m ≤ n → |A n-A m| ≤ l*((n:ℝ)-m))
    {q N a t p v : Nat} (hq : 0 < q) (ht : t ≤ N)
    (hwidth : a+100*q < t) (hp : IsSelectedRepresentative A q N a t p)
    (hhalf : 2*p ≤ a+t) (hshort : t ≤ v+q) (hvt : v ≤ t) :
    profileIntervalCost A p a p ≤ intervalPotential A l (10*q) p v -
      intervalPotential A l (10*q) a t := by
  have hmargin := selecting_inner_margins hq hp.1
  obtain ⟨m,hm,heq⟩ := depthMinimumValue_spec A (a:=a) (t:=p) (by omega)
  unfold profileIntervalCost
  rw [heq]
  exact selected_high_payment A l hLip hq ht hwidth hp hhalf hshort hvt hm

theorem selected_direct_profile_cost (A : Nat → ℝ) (l : ℝ)
    (hLip : ∀ m n : Nat, m ≤ n → |A n-A m| ≤ l*((n:ℝ)-m))
    {q N b u p L a v s : Nat} (hq : 0 < q)
    (hd : ProfileOriginDescriptor A q N b u p L)
    (hwidth : a+100*q < v) (hnear : v ≤ a+2*L)
    (hbase : u ≤ v+s) (hs : s ≤ q) (hap : a ≤ p) :
    profileIntervalCost A p a p ≤ intervalPotential A l (10*q) p v -
      intervalPotential A l (10*q) a v := by
  obtain ⟨m,hm,heq⟩ := depthMinimumValue_spec A hap
  unfold profileIntervalCost
  rw [heq]
  exact selected_direct_payment A l hLip hq hd hwidth hnear hbase hs hm

end Falconer
