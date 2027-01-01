import Falconer.RenActualCanonical

/-! Actual separated canonical tube family from the original sampled
direction labels and the original finite selected anchor lists. Axis
opposites and anchor translations along the axis no longer cause
spurious duplicate tubes. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Canonical net for the original selected lists. The image map of a
list has at most that list's original cardinality, the radius grows by
only O(δ), and the global distinct family retains true perpendicular
anchors and sign-separated axis directions. -/
theorem ren_actual_canonical_family {n : ℕ} (hn : 0 < n)
    (α : Measure E) (G : Finset E) (m : ℕ) (width R A : ℝ)
    {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (l : Fin n → E)
    (hl : ∀ i, l i ∈ renBadDirections α G m width (ENNReal.ofReal c))
    (hunit : ∀ i, ‖l i‖ = 1) (hG : ∀ a ∈ G, ‖a‖ ≤ A)
    (X : Finset E) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hrich : ∀ x ∈ X, x ∈ renRichRegion
      (renBadSelectedRelation α G m width (ENNReal.ofReal c)) l c) :
    ∃ lists : Fin n → Finset (E × E), ∃ inc : E → Finset (Fin n),
    ∃ chooseTube : E → Fin n → E × E,
      (∀ i, (lists i).card ≤ m) ∧
      (∀ t ∈ Finset.univ.biUnion lists, ‖t.1‖ = 1 ∧ ⟪t.2,t.1⟫ = 0) ∧
      (∀ t ∈ Finset.univ.biUnion lists, ∀ s ∈ Finset.univ.biUnion lists,
        t ≠ s → (δ < dist t.1 s.1 ∧ δ < dist t.1 (-s.1)) ∨
          (t.1 = s.1 ∧ δ < dist t.2 s.2)) ∧
      (∀ x ∈ X, (n:ℝ)*c/4 ≤ (inc x).card) ∧
      (∀ x ∈ X, ∀ i ∈ inc x, chooseTube x i ∈ lists i ∧
        (dist (l i) (chooseTube x i).1 ≤ δ ∨ dist (l i) (-(chooseTube x i).1) ≤ δ) ∧
        x ∈ renAnchorTube (chooseTube x i).1 (chooseTube x i).2 (width+2*(R+A)*δ+2*δ)) ∧
      ((Finset.univ.biUnion lists).card ≤ n*m) := by
  classical
  obtain ⟨S,hS,hSep,hCov⟩ := ren_actual_unoriented_net (Finset.univ.image l) hδ
  have hv (i : Fin n) := hCov (l i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  choose v hvS hvnear using hv
  have hSnorm (z : E) (hz : z ∈ S) : ‖z‖ = 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hS hz)
    exact hunit i
  have hvnorm (i : Fin n) : ‖v i‖ = 1 := hSnorm _ (hvS i)
  have hExists (z : E) (hz : z ∈ S) := ren_actual_perp_anchor_net G z hδ (hSnorm z hz)
  let anchors : E → Finset E := fun z => if hz : z ∈ S then Classical.choose (hExists z hz) else ∅
  have hASpec (z : E) (hz : z ∈ S) :
      (∀ a ∈ anchors z, ⟪a,z⟫ = 0 ∧ ∃ b ∈ G, a = renPerpendicular z b) ∧
      (∀ a ∈ anchors z, ∀ b ∈ anchors z, a ≠ b → δ < dist a b) ∧
      (∀ b ∈ G, ∃ a ∈ anchors z, ‖renPerpendicular z b-a‖ ≤ δ) := by
    simp only [anchors,dif_pos hz]
    exact Classical.choose_spec (hExists z hz)
  let f : Fin n → E → E × E := fun i a => if ha : a ∈ G then
    (v i,Classical.choose ((hASpec (v i) (hvS i)).2.2 a ha)) else (v i,0)
  have hf (i : Fin n) (a : E) (ha : a ∈ G) :
      (f i a).1 = v i ∧ (f i a).2 ∈ anchors (v i) ∧
      ‖renPerpendicular (v i) a-(f i a).2‖ ≤ δ := by
    simp only [f,dif_pos ha]
    exact ⟨trivial,Classical.choose_spec ((hASpec (v i) (hvS i)).2.2 a ha)⟩
  have htube (i : Fin n) (a : E) (ha : a ∈ G) (x : E) (hx : ‖x‖ ≤ R)
      (hit : x ∈ renAnchorTube (l i) a width) :
      x ∈ renAnchorTube (f i a).1 (f i a).2 (width+2*(R+A)*δ+2*δ) := by
    have he : x ∈ renAnchorTube (v i) a (width+2*(R+A)*δ) := by
      rcases hvnear i with h|h
      · exact renAnchorTube_round_direction _ _ _ _ (hunit i).le (hvnorm i).le
          (by simpa [dist_eq_norm] using h) hx (hG a ha) hit
      · have hh := renAnchorTube_round_direction (l i) (-v i) a x (hunit i).le
          (by rw [norm_neg,hvnorm]) (by simpa [dist_eq_norm] using h) hx (hG a ha) hit
        rwa [renAnchorTube_neg_axis] at hh
    have hp : x ∈ renAnchorTube (v i) (renPerpendicular (v i) a)
        (width+2*(R+A)*δ) := by
      rwa [renAnchorTube_canonical_anchor _ _ _ (hvnorm i)]
    rw [(hf i a ha).1]
    exact renAnchorTube_round (hvnorm i).le (hf i a ha).2.2 hp
  obtain ⟨B,hB,hiff,hcount⟩ := ren_actual_anchor_lists hn α G m width hc l hl
  let inc : E → Finset (Fin n) := fun x =>
    Finset.univ.filter (fun i => ∃ a ∈ B i, x ∈ renAnchorTube (l i) a width)
  let lists : Fin n → Finset (E × E) := fun i => (B i).image (f i)
  have hglobal (t : E × E) (ht : t ∈ Finset.univ.biUnion lists) :
      t.1 ∈ S ∧ t.2 ∈ anchors t.1 := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    rw [(hf i a ((hB i).1 ha)).1]
    exact ⟨hvS i,(hf i a ((hB i).1 ha)).2.1⟩
  have hh (x : E) (i : Fin n) (hi : i ∈ inc x) :
      ∃ a ∈ B i, x ∈ renAnchorTube (l i) a width := (Finset.mem_filter.mp hi).2
  let chooseTube : E → Fin n → E × E := fun x i => if hi : i ∈ inc x then
    f i (Classical.choose (hh x i hi)) else (0,0)
  refine ⟨lists,inc,chooseTube,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact Finset.card_image_le.trans (hB i).2.1
  · intro t ht
    have h := hglobal t ht
    exact ⟨hSnorm _ h.1,((hASpec _ h.1).1 _ h.2).1⟩
  · intro t ht s hs hne
    have h := hglobal t ht
    have h' := hglobal s hs
    by_cases he : t.1 = s.1
    · right
      have hne' : t.2 ≠ s.2 := fun hEq => hne (Prod.ext he hEq)
      exact ⟨he,(hASpec t.1 h.1).2.1 t.2 h.2 s.2 (by rw [he]; exact h'.2) hne'⟩
    · exact Or.inl (hSep _ h.1 _ h'.1 he)
  · intro x hx
    exact hcount x (hrich x hx)
  · intro x hx i hi
    have h := Classical.choose_spec (hh x i hi)
    let a := Classical.choose (hh x i hi)
    have hGa : a ∈ G := (hB i).1 h.1
    have he : chooseTube x i = f i a := by simp only [chooseTube,dif_pos hi,a]
    rw [he]
    refine ⟨Finset.mem_image.mpr ⟨a,h.1,rfl⟩,?_,htube i a hGa x (hX x hx) h.2⟩
    rw [(hf i a hGa).1]
    exact hvnear i
  · simpa using ren_total_family_bound (Finset.univ : Finset (Fin n)) lists m
      (fun i _ => Finset.card_image_le.trans (hB i).2.1)

end
end Falconer
