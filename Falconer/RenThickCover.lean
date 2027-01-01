import Falconer.RenBSGBallTheorem
import Mathlib.Data.Nat.Find

/-! Thick Ruzsa covering for actual bounded sets. Strict pointwise separation
is used, not distance between closed sets, so no compactness is needed. -/
open Set Metric Finset
open scoped Pointwise
namespace Falconer
noncomputable section

variable {E : Type*} [SeminormedAddCommGroup E]

def renThickSeparated (δ : ℝ) (X : Set E) (T : Finset E) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∀ x ∈ X, ∀ z ∈ X, 2*δ < dist (x+t) (z+u)

theorem renThick_cover_charge {δ : ℝ} (X Y : Set E)
    (C : Finset E) (hC : renBSGFiniteBallCover δ (X+Y) C)
    (T : Finset E) (hT : (↑T : Set E) ⊆ Y) (hsep : renThickSeparated δ X T) :
    T.card * renBSGBallNum δ X ≤ C.card := by
  classical
  let hit (t : E) : Finset E := C.filter fun c => ∃ x ∈ X, dist (x+t) c ≤ δ
  have hhit (t : E) (ht : t ∈ T) : renBSGBallNum δ X ≤ (hit t).card := by
    let D := (hit t).image fun c => c-t
    apply (renBSGBallNum_le δ X D ?_).trans card_image_le
    intro x hx
    obtain ⟨c,hc,hd⟩ := hC (x+t) (Set.add_mem_add hx (hT ht))
    refine ⟨c-t,mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,x,hx,hd⟩,rfl⟩,?_⟩
    have he : x - (c-t) = (x+t)-c := by abel
    simpa only [dist_eq_norm,he] using hd
  have hdis (t : E) (ht : t ∈ T) (u : E) (hu : u ∈ T) (hne : t ≠ u) :
      Disjoint (hit t) (hit u) := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    obtain ⟨_,x,hx,hxc⟩ := mem_filter.mp hc
    obtain ⟨_,z,hz,hzc⟩ := mem_filter.mp hd
    have htri := dist_triangle (x+t) c (z+u)
    rw [dist_comm c (z+u)] at htri
    linarith [hsep t ht u hu hne x hx z hz]
  have hsub : T.biUnion hit ⊆ C := by
    intro c hc
    obtain ⟨t,ht,hct⟩ := mem_biUnion.mp hc
    exact (mem_filter.mp hct).1
  calc
    T.card * renBSGBallNum δ X = ∑ t ∈ T, renBSGBallNum δ X := by simp
    _ ≤ ∑ t ∈ T, (hit t).card := sum_le_sum hhit
    _ = (T.biUnion hit).card := (card_biUnion hdis).symm
    _ ≤ C.card := card_le_card hsub

theorem renBSGBallNum_pos {δ : ℝ} (X : Set E) (hX : X.Nonempty)
    (hcover : ∃ C : Finset E, renBSGFiniteBallCover δ X C) :
    0 < renBSGBallNum δ X := by
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ X hcover
  obtain ⟨x,hx⟩ := hX
  obtain ⟨c,hc,_⟩ := hC x hx
  rw [← hcard]
  exact card_pos.mpr ⟨c,hc⟩

/-- Maximal families of strictly separated translates of a nonempty X
give actual witnesses in Y for the entire thick difference cover. -/
theorem renThickCover {δ : ℝ} (hδ : 0 ≤ δ) (X Y : Set E)
    (hX : X.Nonempty) (hcover : ∃ C : Finset E, renBSGFiniteBallCover δ (X+Y) C) :
    ∃ T : Finset E, (↑T : Set E) ⊆ Y ∧
      T.card * renBSGBallNum δ X ≤ renBSGBallNum δ (X+Y) ∧
      ∀ y ∈ Y, ∃ t ∈ T, ∃ x ∈ X, ∃ z ∈ X, dist (x+y) (z+t) ≤ 2*δ := by
  classical
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ (X+Y) hcover
  by_cases hY : Y.Nonempty
  · obtain ⟨u,hu⟩ := hY
    have hcoverX : ∃ D : Finset E, renBSGFiniteBallCover δ X D := by
      refine ⟨C.image (fun c => c-u),?_⟩
      intro x hx
      obtain ⟨c,hc,hd⟩ := hC (x+u) (Set.add_mem_add hx hu)
      refine ⟨c-u,mem_image.mpr ⟨c,hc,rfl⟩,?_⟩
      have he : x - (c-u) = (x+u)-c := by abel
      simpa only [dist_eq_norm,he] using hd
    have hn : 0 < renBSGBallNum δ X := renBSGBallNum_pos X hX hcoverX
    let P (n : ℕ) : Prop := ∃ T : Finset E, (↑T : Set E) ⊆ Y ∧
      renThickSeparated δ X T ∧ T.card = n
    have hP0 : P 0 := ⟨∅,by simp,by simp [renThickSeparated],rfl⟩
    obtain ⟨T,hT,hsep,hTcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le C.card) hP0
    have hbound (S : Finset E) (hS : (↑S : Set E) ⊆ Y) (hs : renThickSeparated δ X S) :
        S.card ≤ C.card := by
      calc
        S.card = S.card * 1 := by simp
        _ ≤ S.card * renBSGBallNum δ X := Nat.mul_le_mul_left _ hn
        _ ≤ C.card := renThick_cover_charge X Y C hC S hS hs
    refine ⟨T,hT,by rw [← hcard]; exact renThick_cover_charge X Y C hC T hT hsep,?_⟩
    intro y hy
    by_contra! hbad
    have hyn : y ∉ T := by
      intro hyT
      obtain ⟨x,hx⟩ := hX
      have h := hbad y hyT x hx x hx
      simp only [dist_self] at h
      linarith
    let S := insert y T
    have hS : (↑S : Set E) ⊆ Y := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact hy
      · exact hT ht
    have hs : renThickSeparated δ X S := by
      intro t ht u hu hne x hx z hz
      change t ∈ insert y T at ht
      change u ∈ insert y T at hu
      rcases mem_insert.mp ht with rfl|htT
      · rcases mem_insert.mp hu with rfl|huT
        · exact (hne rfl).elim
        · exact hbad u huT x hx z hz
      · rcases mem_insert.mp hu with rfl|huT
        · rw [dist_comm]
          exact hbad t htT z hz x hx
        · exact hsep t htT u huT hne x hx z hz
    have hSle := Nat.le_findGreatest (P := P) (hbound S hS hs) ⟨S,hS,hs,rfl⟩
    rw [← hTcard] at hSle
    simp only [S,card_insert_of_not_mem hyn] at hSle
    omega
  · refine ⟨∅,by simp,by simp,?_⟩
    intro y hy
    exact (hY ⟨y,hy⟩).elim

theorem renThick_cover_norm {δ : ℝ} (hδ : 0 ≤ δ) (X Y : Set E)
    (hX : X.Nonempty) (hcover : ∃ C : Finset E, renBSGFiniteBallCover δ (X+Y) C) :
    ∃ T : Finset E, (↑T : Set E) ⊆ Y ∧
      T.card * renBSGBallNum δ X ≤ renBSGBallNum δ (X+Y) ∧
      ∀ y ∈ Y, ∃ t ∈ T, ∃ x ∈ X, ∃ z ∈ X, ∃ r : E,
        ‖r‖ ≤ 2*δ ∧ y = t+z-x+r := by
  obtain ⟨T,hT,hcard,h⟩ := renThickCover hδ X Y hX hcover
  refine ⟨T,hT,hcard,?_⟩
  intro y hy
  obtain ⟨t,ht,x,hx,z,hz,hd⟩ := h y hy
  exact ⟨t,ht,x,hx,z,hz,(x+y)-(z+t),by simpa only [dist_eq_norm] using hd,by abel⟩

theorem renThick_cover_real_budget {δ K : ℝ} (hδ : 0 ≤ δ) (X Y : Set E)
    (hX : X.Nonempty) (hcoverX : ∃ C : Finset E, renBSGFiniteBallCover δ X C)
    (hcover : ∃ C : Finset E, renBSGFiniteBallCover δ (X+Y) C)
    (hK : (renBSGBallNum δ (X+Y) : ℝ) ≤ K * renBSGBallNum δ X) :
    ∃ T : Finset E, (↑T : Set E) ⊆ Y ∧ (T.card : ℝ) ≤ K ∧
      ∀ y ∈ Y, ∃ t ∈ T, ∃ x ∈ X, ∃ z ∈ X,
        ‖y-(t+(x-z))‖ ≤ 2*δ := by
  obtain ⟨T,hT,hcard,h⟩ := renThickCover hδ X Y hX hcover
  have hn : 0 < (renBSGBallNum δ X : ℝ) := by
    exact_mod_cast renBSGBallNum_pos X hX hcoverX
  have hh : (T.card : ℝ) * renBSGBallNum δ X ≤ (renBSGBallNum δ (X+Y) : ℝ) := by
    exact_mod_cast hcard
  refine ⟨T,hT,(mul_le_mul_right hn).mp (hh.trans hK),?_⟩
  intro y hy
  obtain ⟨t,ht,x,hx,z,hz,hd⟩ := h y hy
  refine ⟨t,ht,z,hz,x,hx,?_⟩
  rw [dist_eq_norm] at hd
  have he : y-(t+(z-x)) = (x+y)-(z+t) := by abel
  rwa [he]
end
end Falconer
