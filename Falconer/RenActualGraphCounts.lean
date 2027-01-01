import Falconer.RenActualGraphLists
import Falconer.RenActualSignedCounts

/-! Directional counting for the literal graph-tag images of the original
sample labels. Local richness, actual cap tests and actual plane tests
are extracted from the very same incidence and chosen tube map. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators

variable {d n : ℕ}
local notation "H" => RenGraphSampleSpace d

/-- A filtered finite label count is bounded by the original sample
occupancy of a test, including repeated direction labels. -/
theorem renGraph_label_test_count (l : Fin n → H) (inc : Finset (Fin n))
    (B : Set H) :
    (inc.filter (fun i => l i ∈ B)).card ≤ renSampleOccupancy B l := by
  rw [renSampleOccupancy_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

/-- Exact cap fiber estimate on graph labels, not on their potentially
coincident Hilbert axis/anchor images. -/
theorem renGraph_signed_fiber (l : Fin n → H)
    (inc : Finset (Fin n)) (f : Fin n → RenGraphNetTube d)
    (axis : RenGraphNetTube d → H) (δ L : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:H) 1)
    (haxis : ∀ t ∈ inc.image f, axis t ∈ sphere (0:H) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (axis (f i)) ≤ δ ∨ dist (l i) (-(axis (f i))) ≤ δ)
    (hcap : ∀ v ∈ sphere (0:H) 1,
      (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall v δ) l : ℝ) ≤ L) :
    ∀ t ∈ inc.image f, (((inc.filter (fun i => f i = t)).card : ℝ)) ≤ 2*L := by
  intro t ht
  let A := inc.filter fun i => l i ∈ sphere (0:H) 1 ∩ closedBall (axis t) δ
  let B := inc.filter fun i => l i ∈ sphere (0:H) 1 ∩ closedBall (-(axis t)) δ
  have hsub : inc.filter (fun i => f i=t) ⊆ A∪B := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    have hh := hnear i hi
    rw [he] at hh
    rcases hh with h|h
    · exact Finset.mem_union_left _ (by
        simp only [A,Finset.mem_filter]; exact ⟨hi,hunit i,mem_closedBall.mpr h⟩)
    · exact Finset.mem_union_right _ (by
        simp only [B,Finset.mem_filter]; exact ⟨hi,hunit i,mem_closedBall.mpr h⟩)
  have hAA : A.card ≤ renSampleOccupancy (sphere (0:H) 1 ∩ closedBall (axis t) δ) l := by
    rw [renSampleOccupancy_filter]
    apply Finset.card_le_card
    intro i hi
    simp only [A,Finset.mem_filter] at hi
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,hi.2⟩
  have hA : (A.card:ℝ) ≤ L :=
    (by exact_mod_cast hAA : (A.card:ℝ) ≤ renSampleOccupancy (sphere (0:H) 1 ∩ closedBall (axis t) δ) l).trans
      (hcap _ (haxis t ht))
  have hBB : B.card ≤ renSampleOccupancy (sphere (0:H) 1 ∩ closedBall (-(axis t)) δ) l := by
    rw [renSampleOccupancy_filter]
    apply Finset.card_le_card
    intro i hi
    simp only [B,Finset.mem_filter] at hi
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,hi.2⟩
  have hB : (B.card:ℝ) ≤ L :=
    (by exact_mod_cast hBB : (B.card:ℝ) ≤ renSampleOccupancy (sphere (0:H) 1 ∩ closedBall (-(axis t)) δ) l).trans
      (hcap _ (ren_neg_sphere _ (haxis t ht)))
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  have hh' : (((inc.filter (fun i => f i=t)).card):ℝ) ≤ A.card+B.card := by exact_mod_cast hh
  linarith

/-- Cap counting through an actual graph image: signed axes charge
two caps of original labels, with the rounding error added to radius. -/
theorem renGraph_signed_cap_count (l : Fin n → H)
    (inc : Finset (Fin n)) (f : Fin n → RenGraphNetTube d)
    (axis : RenGraphNetTube d → H) (v : H) (r δ : ℝ)
    (hunit : ∀ i, l i ∈ sphere (0:H) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (axis (f i)) ≤ δ ∨ dist (l i) (-(axis (f i))) ≤ δ) :
    ((inc.image f).filter (fun t => dist (axis t) v ≤ r)).card ≤
      renSampleOccupancy (sphere (0:H) 1 ∩ closedBall v (r+δ)) l +
      renSampleOccupancy (sphere (0:H) 1 ∩ closedBall (-v) (r+δ)) l := by
  let A := sphere (0:H) 1 ∩ closedBall v (r+δ)
  let B := sphere (0:H) 1 ∩ closedBall (-v) (r+δ)
  have hR (i : Fin n) (hi : i ∈ inc) (ht : dist (axis (f i)) v ≤ r) : l i ∈ A∪B := by
    rcases hnear i hi with h|h
    · exact Or.inl ⟨hunit i,mem_closedBall.mpr
        ((dist_triangle (l i) (axis (f i)) v).trans (by linarith))⟩
    · have hh := dist_triangle (l i) (-(axis (f i))) (-v)
      rw [dist_neg_neg] at hh
      exact Or.inr ⟨hunit i,mem_closedBall.mpr (hh.trans (by linarith))⟩
  have hh := ren_test_card_le_label_count inc f (fun t => dist (axis t) v ≤ r)
    (fun i => l i ∈ A∪B) hR
  have hsub : inc.filter (fun i => l i ∈ A∪B) ⊆
      (inc.filter (fun i => l i ∈ A)) ∪ (inc.filter (fun i => l i ∈ B)) := by
    intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    rcases h with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
  change _ ≤ renSampleOccupancy A l + renSampleOccupancy B l
  refine hh.trans ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_))
  rw [renSampleOccupancy_filter,renSampleOccupancy_filter]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _,hi.2⟩
  · apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _,hi.2⟩

/-- The actual plane residual is symmetric under orientation reversal;
signed graph-rounding increases its tolerance by at most 2δ. -/
theorem renGraph_signed_plane_transfer (l : Fin n → H)
    (inc : Finset (Fin n)) (f : Fin n → RenGraphNetTube d)
    (axis : RenGraphNetTube d → H) (W : Submodule ℝ H) {r δ : ℝ}
    (hunit : ∀ i, l i ∈ sphere (0:H) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (axis (f i)) ≤ δ ∨ dist (l i) (-(axis (f i))) ≤ δ) :
    ((inc.image f).filter (fun t => ‖axis t-renProjection W (axis t)‖ ≤ r)).card ≤
      renSampleOccupancy (sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r+2*δ}) l := by
  let B := sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r+2*δ}
  have hR (i : Fin n) (hi : i ∈ inc) (ht : ‖axis (f i)-renProjection W (axis (f i))‖ ≤ r) :
      l i ∈ B := by
    refine ⟨hunit i,?_⟩
    rcases hnear i hi with h|h
    · exact ren_projection_round_residual W _ _ h ht
    · apply ren_projection_round_residual W _ (-(axis (f i))) h
      rwa [map_neg,neg_sub_neg,norm_sub_rev]
  change _ ≤ renSampleOccupancy B l
  have hh := ren_test_card_le_label_count inc f (fun t => ‖axis t-renProjection W (axis t)‖ ≤ r)
    (fun i => l i ∈ B) hR
  refine hh.trans ?_
  rw [renSampleOccupancy_filter]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ _,hi.2⟩

/-- The exact original cap/plane occupancy tests imply local graph-tag
richness and relative counting. The losses are δ^{5u} and δ^{-9u},
with fixed-dimensional rounding constants made explicit. -/
theorem renGraph_local_counts (l : Fin n → H)
    (inc : Finset (Fin n)) (f : Fin n → RenGraphNetTube d)
    (axis : RenGraphNetTube d → H) (M : ℕ)
    {δ u q κ C D : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hD : 1 ≤ D)
    (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hn : (n:ℝ) ≤ 2*δ^(-q))
    (hunit : ∀ i, l i ∈ sphere (0:H) 1)
    (haxis : ∀ t ∈ inc.image f, axis t ∈ sphere (0:H) 1)
    (hnear : ∀ i ∈ inc, dist (l i) (axis (f i)) ≤ D*δ ∨
      dist (l i) (-(axis (f i))) ≤ D*δ)
    (hrich : (n:ℝ)*δ^u/4 ≤ inc.card)
    (hcap : ∀ v ∈ sphere (0:H) 1, ∀ r ≥ δ,
      (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall v r) l : ℝ)
        ≤ C*δ^(-4*u)*(n:ℝ)*r^q)
    (hplane : ∀ W : Submodule ℝ H, Module.finrank ℝ W = M → ∀ r ≥ δ,
      (renSampleOccupancy (sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r}) l : ℝ)
        ≤ C*δ^(-4*u)*(n:ℝ)*r^κ) :
    let F := inc.image f
    (n:ℝ)*δ^(5*u)/(16*C*D^q) ≤ F.card ∧
    (∀ v ∈ sphere (0:H) 1, ∀ r ≥ δ,
      (((F.filter (fun t => dist (axis t) v ≤ r)).card : ℝ)) ≤
        (32*C^2*D^q*(D+1)^q)*δ^(-9*u)*r^q*F.card) ∧
    (∀ W : Submodule ℝ H, Module.finrank ℝ W = M → ∀ r ≥ δ,
      (((F.filter (fun t => ‖axis t-renProjection W (axis t)‖ ≤ r)).card : ℝ)) ≤
        (16*C^2*D^q*(1+2*D)^κ)*δ^(-9*u)*r^κ*F.card) := by
  classical
  let F := inc.image f
  have hD0 : 0 < D := by linarith
  have hDδ : δ ≤ D*δ := by nlinarith
  have hnδ : (n:ℝ)*δ^q ≤ 2 := by
    calc
      _ ≤ 2*δ^(-q)*δ^q := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hδ.le _)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hδ]; simp
  have hcapSmall (v : H) (hv : v ∈ sphere (0:H) 1) :
      (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall v (D*δ)) l : ℝ) ≤
        2*C*D^q*δ^(-4*u) := by
    calc
      _ ≤ C*δ^(-4*u)*(n:ℝ)*(D*δ)^q := hcap v hv _ hDδ
      _ = C*D^q*δ^(-4*u)*((n:ℝ)*δ^q) := by rw [Real.mul_rpow hD0.le hδ.le]; ring
      _ ≤ C*D^q*δ^(-4*u)*2 := mul_le_mul_of_nonneg_left hnδ (by positivity)
      _ = _ := by ring
  have hFib := renGraph_signed_fiber l inc f axis (D*δ) (2*C*D^q*δ^(-4*u))
    hunit haxis hnear hcapSmall
  have hLow : (n:ℝ)*δ^(5*u)/(16*C*D^q) ≤ F.card := by
    have hh := ren_distinct_local_lower inc f (δ:=δ) (u:=u) (n:=(n:ℝ)/4)
      (C:=4*C*D^q) hδ (by positivity) (by positivity)
      (by simpa [mul_div_assoc,mul_comm,mul_left_comm] using hrich)
      (fun t ht => (hFib t ht).trans_eq (by ring))
    calc
      _ = ((n:ℝ)/4)*δ^(5*u)/(4*C*D^q) := by ring
      _ ≤ _ := hh
  have hNorm : (n:ℝ) ≤ F.card * (16*C*D^q)/δ^(5*u) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ _)).mpr
    exact (div_le_iff₀ (by positivity : 0 < 16*C*D^q)).mp hLow
  refine ⟨hLow,?_,?_⟩
  · intro v hv r hr
    have hr0 := hδ.le.trans hr
    have hrd : δ ≤ r+D*δ := by nlinarith
    have hmax : r+D*δ ≤ (D+1)*r := by nlinarith
    have hc1 : (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall v (r+D*δ)) l : ℝ) ≤
        C*δ^(-4*u)*(n:ℝ)*((D+1)*r)^q :=
      (hcap v hv _ hrd).trans (by gcongr <;> linarith)
    have hc2 : (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall (-v) (r+D*δ)) l : ℝ) ≤
        C*δ^(-4*u)*(n:ℝ)*((D+1)*r)^q :=
      (hcap (-v) (ren_neg_sphere _ hv) _ hrd).trans (by gcongr <;> linarith)
    have hh := renGraph_signed_cap_count l inc f axis v r (D*δ) hunit hnear
    have hreal : (((F.filter (fun t => dist (axis t) v ≤ r)).card : ℝ)) ≤
        (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall v (r+D*δ)) l : ℝ) +
        (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall (-v) (r+D*δ)) l : ℝ) := by exact_mod_cast hh
    calc
      _ ≤ 2*C*δ^(-4*u)*(n:ℝ)*((D+1)*r)^q := by linarith
      _ ≤ 2*C*δ^(-4*u)*(F.card * (16*C*D^q)/δ^(5*u))*((D+1)*r)^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (by positivity)) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ D+1) hr0,
        show -9*u = -4*u-5*u by ring,Real.rpow_sub hδ]; ring
  · intro W hW r hr
    have hr0 := hδ.le.trans hr
    have hc := renGraph_signed_plane_transfer l inc f axis W (r:=r) (δ:=D*δ) hunit hnear
    have hreal : (((F.filter (fun t => ‖axis t-renProjection W (axis t)‖ ≤ r)).card : ℝ)) ≤
        (renSampleOccupancy (sphere (0:H) 1 ∩ {x | ‖x-renProjection W x‖ ≤ r+2*(D*δ)}) l : ℝ) := by exact_mod_cast hc
    calc
      _ ≤ _ := hreal
      _ ≤ C*δ^(-4*u)*(n:ℝ)*(r+2*(D*δ))^κ := hplane W hW _ (by nlinarith)
      _ ≤ C*δ^(-4*u)*(n:ℝ)*((1+2*D)*r)^κ := by gcongr <;> nlinarith
      _ ≤ C*δ^(-4*u)*(F.card * (16*C*D^q)/δ^(5*u))*((1+2*D)*r)^κ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm (by positivity)) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 1+2*D) hr0,
        show -9*u = -4*u-5*u by ring,Real.rpow_sub hδ]; ring

end
end Falconer
