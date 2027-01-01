import Falconer.RenExhaustion
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Actual finite projection-image bad events and the exhaustion step
of Ren §3.5. The weak gain for each sufficiently large residual is
an explicit input. Projection count measurability is obtained from
finite representative subsets and coordinate equality tests. -/
namespace Falconer
noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal BigOperators
variable {X Z Ω : Type*} [DecidableEq X] [DecidableEq Z] [MeasurableSpace Ω]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]

def renProjectionBad (F : Finset X) (π : Ω → X → Z) (a : ℝ) (L : ℕ) : Set Ω :=
    {ω | ∃ W ⊆ F, a*(F.card:ℝ) ≤ W.card ∧ (W.image (π ω)).card ≤ L}

theorem renProjectionImage_le_iff (W : Finset X) (f : X → Z) (L : ℕ) :
    (W.image f).card ≤ L ↔ ∃ V ⊆ W, V.card ≤ L ∧ ∀ x ∈ W, ∃ y ∈ V, f x = f y := by
  classical
  constructor
  · intro h
    -- Empty W has an empty representative set without requiring a point of X.
    by_cases hw : W.Nonempty
    · haveI := hw.to_subtype
      let g : Z → X := fun z => if hz : z ∈ W.image f then Classical.choose (mem_image.mp hz) else hw.choose
      have hg (z : Z) (hz : z ∈ W.image f) : g z ∈ W ∧ f (g z) = z := by
        simp only [g,dif_pos hz]
        exact Classical.choose_spec (mem_image.mp hz)
      refine ⟨(W.image f).image g,?_,card_image_le.trans h,?_⟩
      · rintro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        exact (hg z hz).1
      · intro x hx
        have hz := Finset.mem_image_of_mem f hx
        exact ⟨g (f x),Finset.mem_image_of_mem g hz,(hg _ hz).2.symm⟩
    · have he : W = ∅ := not_nonempty_iff_eq_empty.mp hw
      subst W
      simp
  · rintro ⟨V,hV,hc,hf⟩
    have hsub : W.image f ⊆ V.image f := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨y,hy,he⟩ := hf x hx
      exact mem_image.mpr ⟨y,hy,he.symm⟩
    exact (card_le_card hsub).trans (card_image_le.trans hc)

theorem renProjectionImage_measurable (W : Finset X) (π : Ω → X → Z)
    (hπ : ∀ x, Measurable (fun ω => π ω x)) (L : ℕ) :
    MeasurableSet {ω | (W.image (π ω)).card ≤ L} := by
  classical
  have hset : {ω | (W.image (π ω)).card ≤ L} =
      ⋃ V ∈ W.powerset.filter (fun V => V.card ≤ L),
        ⋂ x ∈ W, ⋃ y ∈ V, {ω | π ω x = π ω y} := by
    ext ω
    simp only [mem_setOf_eq,mem_iUnion,mem_iInter,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · intro h
      obtain ⟨V,hV,hc,hf⟩ := (renProjectionImage_le_iff W (π ω) L).mp h
      refine ⟨V,⟨hV,hc⟩,?_⟩
      intro x hx
      obtain ⟨y,hy,he⟩ := hf x hx
      exact ⟨y,hy,he⟩
    · rintro ⟨V,⟨hV,hc⟩,hf⟩
      refine (renProjectionImage_le_iff W (π ω) L).mpr ⟨V,hV,hc,?_⟩
      intro x hx
      obtain ⟨y,hy,he⟩ := hf x hx
      exact ⟨y,hy,he⟩
  rw [hset]
  apply Finset.measurableSet_biUnion
  intro V hV
  apply Finset.measurableSet_biInter
  intro x hx
  apply Finset.measurableSet_biUnion
  exact fun y hy => measurableSet_eq_fun_of_countable (hπ x) (hπ y)

theorem renProjectionBad_measurable (F : Finset X) (π : Ω → X → Z)
    (hπ : ∀ x, Measurable (fun ω => π ω x)) (a : ℝ) (L : ℕ) :
    MeasurableSet (renProjectionBad F π a L) := by
  classical
  have he : renProjectionBad F π a L =
      ⋃ W ∈ F.powerset.filter (fun W => a*(F.card:ℝ) ≤ W.card),
        {ω | (W.image (π ω)).card ≤ L} := by
    ext ω
    simp only [renProjectionBad,mem_setOf_eq,mem_iUnion,Finset.mem_filter,Finset.mem_powerset]
    tauto
  rw [he]
  exact Finset.measurableSet_biUnion _ (fun W _ => renProjectionImage_measurable W π hπ L)

/-- Upgrade a weak finite projection gain on residuals to the strong
bad-event bound. The projection image cardinal of intersections is
monotone; no separate measurable witness selection is required. -/
theorem renProjection_exhaustion (T : Finset X) (hT : T.Nonempty)
    (π : Ω → X → Z) (hπ : ∀ x, Measurable (fun ω => π ω x))
    (μ : Measure Ω) (β : ℝ≥0∞) {η γ θ a : ℝ} (hγ : 0 < γ)
    (hθ : 0 ≤ θ) (hslack : θ < a-η-γ) (L L' : ℕ) (hLL : L' ≤ L)
    (hweak : ∀ F ⊆ T, η*(T.card:ℝ) < F.card →
      ∃ G ⊆ F, G.Nonempty ∧ μ (renProjectionBad G π θ L) ≤ β) :
    μ (renProjectionBad T π a L') ≤ β / ENNReal.ofReal γ := by
  classical
  obtain ⟨P,E,hE,hmeasure,hsub,hdis,hres,hout⟩ := renExhaustion_actual T hT
    (fun G => renProjectionBad G π θ L) μ β hγ
    (fun F hF hη => by
      obtain ⟨G,hG,hGn,hGμ⟩ := hweak F hF hη
      exact ⟨G,hG,hGn,renProjectionBad_measurable G π hπ θ L,hGμ⟩)
  apply (measure_mono (show renProjectionBad T π a L' ⊆ E from ?_)).trans hmeasure
  intro ω hω
  by_contra hnot
  obtain ⟨W,hW,ha,hWimg⟩ := hω
  have hbound (G : Finset X) (hG : G ∈ P.filter (fun G => ω ∉ renProjectionBad G π θ L)) :
      ((W ∩ G).card:ℝ) ≤ θ*G.card := by
    by_contra! hn
    have hcard : ((W ∩ G).image (π ω)).card ≤ L :=
      (Finset.card_le_card (Finset.image_subset_image Finset.inter_subset_left)).trans (hWimg.trans hLL)
    exact (mem_filter.mp hG).2 ⟨W ∩ G,inter_subset_right,hn.le,hcard⟩
  have hsum := Finset.sum_le_sum hbound
  have hPcard : (∑ G ∈ P.filter (fun G => ω ∉ renProjectionBad G π θ L), (G.card:ℝ)) ≤ T.card := by
    have hmono := sum_le_sum_of_subset_of_nonneg (filter_subset (fun G => ω ∉ renProjectionBad G π θ L) P)
      (fun G _ _ => Nat.cast_nonneg (α:=ℝ) G.card)
    have he : (∑ G ∈ P, G.card) = (P.biUnion id).card :=
      (card_biUnion (fun G hG H hH hne => hdis G hG H hH hne)).symm
    have hh : (P.biUnion id).card ≤ T.card := card_le_card (by
      intro x hx
      obtain ⟨G,hG,hxG⟩ := mem_biUnion.mp hx
      exact (hsub G hG).1 hxG)
    have he' : (∑ G ∈ P, (G.card:ℝ)) = ((P.biUnion id).card:ℝ) := by exact_mod_cast he
    exact hmono.trans (he'.le.trans (by exact_mod_cast hh))
  rw [← Finset.mul_sum] at hsum
  have hh := (hout ω hnot W hW a ha).trans (hsum.trans (mul_le_mul_of_nonneg_left hPcard hθ))
  have hp : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hslack hp)) hh

end
end Falconer
