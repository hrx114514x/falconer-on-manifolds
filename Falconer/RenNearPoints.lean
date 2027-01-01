import Falconer.RenNearActual

/-! Actual point assignment to closed R-adic child boxes; boundary
points may be counted multiple times, which is harmless for upper bounds. -/
namespace Falconer
noncomputable section
open Set
open scoped ENNReal BigOperators
open Classical
set_option maxHeartbeats 2000000

variable {n l R : ℕ} {ι : Type*}

theorem renNearChild_index {y : ℝ} (hy : 0≤y) {R : ℕ} (hR : 1≤R) (hY : y≤R) :
    ∃ u : Fin R, (u.val:ℝ)≤y ∧ y≤u.val+1 := by
  by_cases h : y=(R:ℝ)
  · let u : Fin R := ⟨R-1,by omega⟩
    have he : u.val+1=R := by dsimp [u]; omega
    have he' : (u.val:ℝ)+1=R := by exact_mod_cast he
    exact ⟨u,by linarith,by linarith⟩
  · have hf : ⌊y⌋₊<R := (Nat.floor_lt hy).mpr (lt_of_le_of_ne hY h)
    exact ⟨⟨⌊y⌋₊,hf⟩,Nat.floor_le hy,(Nat.lt_floor_add_one y).le⟩

theorem renNearBox_child_cover (o : RenNearCoord n l → ℝ) {β : ℝ} (hβ : 0<β)
    {h : ℕ} (hR : 1≤R) (path : RenNearPath n l R) (hp : path.length<h)
    {x : RenNearCoord n l → ℝ}
    (hx : x∈renNearBox (renNearOrigin o β h path) (renNearSide β h R path.length)) :
    ∃ u : RenGridAddress n (Fin R) (Fin l → Fin R), x∈
      renNearBox (renNearOrigin o β h (u::path)) (renNearSide β h R (path.length+1)) := by
  let b := renNearSide β h R (path.length+1)
  let p := renNearOrigin o β h path
  have hb : 0<b := renNearSide_pos hβ hR _ _
  have he : b*(R:ℝ)=renNearSide β h R path.length := renNearSide_succ hp
  have hi (j : RenNearCoord n l) : ∃ u : Fin R, (u.val:ℝ)≤(x j-p j)/b ∧ (x j-p j)/b≤u.val+1 := by
    have hh := hx j
    apply renNearChild_index (div_nonneg (sub_nonneg.mpr hh.1) hb.le) hR
    apply (div_le_iff₀ hb).mpr
    change _ ≤ _
    linarith [hh.2,he]
  choose u hu using hi
  let U : RenGridAddress n (Fin R) (Fin l → Fin R) := (fun i=>u (Sum.inl i),fun j=>u (Sum.inr j))
  refine ⟨U,?_⟩
  rw [renNearBox_child_eq]
  intro j
  have hh := hu j
  have hU : renNearAddress U j = u j := by cases j <;> rfl
  rw [hU]
  constructor
  · have h := (le_div_iff₀ hb).mp hh.1
    change p j+b*(u j).val ≤ x j
    linarith
  · have h := (div_le_iff₀ hb).mp hh.2
    change x j≤p j+b*((u j).val+1)
    linarith

def renNearPoints (P : Finset (RenNearCoord n l → ℝ)) (o : RenNearCoord n l → ℝ)
    (β : ℝ) (h : ℕ) (path : RenNearPath n l R) : Finset (RenNearCoord n l → ℝ) :=
  P.filter (fun x => x∈renNearBox (renNearOrigin o β h path) (renNearSide β h R path.length))

theorem renNearPointCount (P : Finset (RenNearCoord n l → ℝ))
    (o : RenNearCoord n l → ℝ) (β w : ℝ) (h : ℕ)
    (T : Fin (n+2) → Finset ι) (a v : ι → RenNearCoord n l → ℝ)
    (hβ : 0<β) (hR : 1≤R)
    (hvalid : ∀ x∈P, ∀ i, ∃ t∈T i, x∈renNearTube (a t) (v t) w)
    (M : ℕ) (hpack : ∀ path : RenNearPath n l R, path.length=h →
      (renNearPoints P o β h path).card≤M)
    (H : ℕ) (path : RenNearPath n l R) (hp : path.length+H=h) :
    ((renNearPoints P o β h path).card:ℝ≥0∞) ≤
      M*renGridLeafHits (renNearActualFamilies o β w h T a v) H path := by
  induction H generalizing path with
  | zero =>
    have hlen : path.length=h := by omega
    by_cases hn : (renNearPoints P o β h path).Nonempty
    · obtain ⟨x,hx⟩ := hn
      have hxm := Finset.mem_filter.mp hx
      have hf (i : Fin (n+2)) : (renNearActualFamilies o β w h T a v path i).Nonempty := by
        obtain ⟨t,ht,hxt⟩ := hvalid x hxm.1 i
        refine ⟨t,?_⟩
        unfold renNearActualFamilies
        rw [if_pos (by omega)]
        exact Finset.mem_filter.mpr ⟨ht,x,hxm.2,hxt⟩
      rw [renGridLeafHits,if_pos hf,mul_one]
      exact_mod_cast hpack path hlen
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp
  | succ H ih =>
    have hlt : path.length<h := by omega
    have hcover : renNearPoints P o β h path ⊆
        Finset.univ.biUnion (fun u : RenGridAddress n (Fin R) (Fin l → Fin R) => renNearPoints P o β h (u::path)) := by
      intro x hx
      have hxm := Finset.mem_filter.mp hx
      obtain ⟨u,hu⟩ := renNearBox_child_cover o hβ hR path hlt hxm.2
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hxm.1,hu⟩⟩
    have hcard : (renNearPoints P o β h path).card ≤
        ∑ u : RenGridAddress n (Fin R) (Fin l → Fin R), (renNearPoints P o β h (u::path)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [renGridLeafHits,Finset.mul_sum]
    calc
      _ ≤ ∑ u : RenGridAddress n (Fin R) (Fin l → Fin R), ((renNearPoints P o β h (u::path)).card:ℝ≥0∞) := by exact_mod_cast hcard
      _ ≤ _ := Finset.sum_le_sum fun u _ => ih (u::path) (by simp; omega)

end
end Falconer
