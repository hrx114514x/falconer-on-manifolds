import Falconer.RenThickCover
import Falconer.RenScalarCoverBridge

open Set Metric Finset
open scoped Pointwise BigOperators
namespace Falconer
noncomputable section
open Classical

/-- Monotonicity on genuine compactly covered sets. -/
theorem renLi_ballNum_mono {δ : ℝ} {X Y : Set ℝ} (hXY : X ⊆ Y)
    (hY : ∃ C : Finset ℝ, renBSGFiniteBallCover δ Y C) :
    renBSGBallNum δ X  ≤  renBSGBallNum δ Y := by
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ Y hY
  rw [←hcard]
  exact renBSGBallNum_le δ X C (fun x hx=>hC x (hXY hx))

theorem renLi_finset_covered (X : Finset ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    renBSGFiniteBallCover δ (X:Set ℝ) X := by
  intro x hx
  exact ⟨x,hx,by simpa using hδ⟩

/-- Any finite real sumset has a true finite ball cover. -/
theorem renLi_finset_sum_covered (X Y : Finset ℝ) {δ : ℝ} (hδ:0 ≤ δ) :
    ∃ C : Finset ℝ, renBSGFiniteBallCover δ ((X:Set ℝ)+(Y:Set ℝ)) C := by
  refine ⟨X+Y,?_⟩
  intro x hx
  exact ⟨x,by exact_mod_cast hx,by simpa using hδ⟩

def renLiLocal (X : Finset ℝ) (c ρ : ℝ) : Finset ℝ :=
  X.filter (fun x=>|x-c| ≤ ρ)

/-- The one-dimensional geometric step in Li (2.15): separated
translates of the actual local portion of X pay for a large-scale
cover of all X. No nonconcentration upper bound is assumed. -/
theorem renLi_sum_cover_local_product (X : Finset ℝ) (c : ℝ) {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) :
    renBSGBallNum (2*ρ+2*δ) (X:Set ℝ) *
      renBSGBallNum δ (renLiLocal X c ρ:Set ℝ)  ≤
      renBSGBallNum δ ((X:Set ℝ)+(X:Set ℝ)) := by
  let U := renLiLocal X c ρ
  have hUX : (U:Set ℝ)⊆(X:Set ℝ) := fun x hx=>(mem_filter.mp hx).1
  by_cases hU : U.Nonempty
  · obtain ⟨T,hTX,hTcard,hcov⟩ := renThickCover hδ (U:Set ℝ) (X:Set ℝ)
      (by simpa using hU) (renLi_finset_sum_covered U X hδ)
    have hcover : renBSGFiniteBallCover (2*ρ+2*δ) (X:Set ℝ) T := by
      intro y hy
      obtain ⟨t,ht,x,hx,z,hz,hclose⟩ := hcov y hy
      refine ⟨t,ht,?_⟩
      have hx' := (mem_filter.mp hx).2
      have hz' := (mem_filter.mp hz).2
      rw [Real.dist_eq] at hclose ⊢
      have h₁ : y-t = ((x+y)-(z+t)) + (z-c) - (x-c) := by ring
      rw [h₁]
      exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
    have hN := renBSGBallNum_le _ _ _ hcover
    exact (Nat.mul_le_mul_right _ hN).trans (hTcard.trans (renLi_ballNum_mono
      (Set.add_subset_add hUX subset_rfl) (renLi_finset_sum_covered X X hδ)))
  · have hU0 : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    have hz : renBSGBallNum δ (U:Set ℝ)=0 := Nat.eq_zero_of_le_zero
      (renBSGBallNum_le δ _ ∅ (by simp [hU0,renBSGFiniteBallCover]))
    simp [U,hz]

/-- Every finite X has a strictly h-separated maximal net, with no
compactness or greedy termination assumption. -/
theorem renLi_maximal_separated_net (X : Finset ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ P : Finset ℝ, P⊆X ∧
      (∀ x∈P,∀ y∈P,x≠y → h < |x-y|) ∧ renBSGFiniteBallCover h (X:Set ℝ) P := by
  let Q (n:ℕ) : Prop := ∃ P:Finset ℝ, P⊆X ∧
    (∀ x∈P,∀ y∈P,x≠y → h < |x-y|) ∧ P.card=n
  have hzero : Q 0 := ⟨∅,empty_subset _,by simp,rfl⟩
  obtain ⟨P,hPX,hsep,hcard⟩ := Nat.findGreatest_spec (P:=Q) (Nat.zero_le X.card) hzero
  refine ⟨P,hPX,hsep,?_⟩
  intro x hx
  by_contra! hn
  have hxP : x∉P := fun hxP=>by have H := hn x hxP; simp at H; linarith
  let D := insert x P
  have hDX : D⊆X := insert_subset_iff.mpr ⟨hx,hPX⟩
  have hDsep : ∀ u∈D,∀ v∈D,u≠v → h < |u-v| := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with rfl|hu'
    · rcases mem_insert.mp hv with rfl|hv'
      · exact (huv rfl).elim
      · simpa [Real.dist_eq] using hn v hv'
    · rcases mem_insert.mp hv with rfl|hv'
      · rw [abs_sub_comm]
        simpa [Real.dist_eq] using hn u hu'
      · exact hsep u hu' v hv' huv
  have hDle := Nat.le_findGreatest (P:=Q) (card_le_card hDX) ⟨D,hDX,hDsep,rfl⟩
  rw [←hcard] at hDle
  simp [D,card_insert_of_not_mem hxP] at hDle

/-- Strictly 2δ-separated points inject into the centers of any
actual radius δ covering. -/
theorem renLi_separated_card_le_cover (P C : Finset ℝ) {δ : ℝ}
    (hsep : ∀ x∈P,∀ y∈P,x≠y → 2*δ < |x-y|)
    (hC : renBSGFiniteBallCover δ (P:Set ℝ) C) : P.card ≤ C.card := by
  choose f hf hfd using fun x : P => hC x x.property
  let F : P → C := fun x=>⟨f x,hf x⟩
  have hF : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    by_contra hn
    have he : f x=f y := congrArg Subtype.val hxy
    have htri := dist_triangle (x:ℝ) (f x) (y:ℝ)
    rw [he,dist_comm (f y) (y:ℝ)] at htri
    have hd₁ := hfd x
    rw [he] at hd₁
    have hd₂ := hfd y
    rw [Real.dist_eq] at htri
    linarith [hsep x x.property y y.property hn]
  simpa using Fintype.card_le_of_injective F hF

theorem renLi_separated_card_le_ballNum (P : Finset ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x∈P,∀ y∈P,x≠y → 2*δ < |x-y|) :
    P.card ≤ renBSGBallNum δ (P:Set ℝ) := by
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained δ (P:Set ℝ) ⟨P,renLi_finset_covered P hδ⟩
  exact (renLi_separated_card_le_cover P C hsep hC).trans_eq hcard

/-- Strictly separated original samples in a local interval obey the
local covering bound with no independent Frostman premise. -/
theorem renLi_local_count_from_sumset (P X : Finset ℝ) (hPX : P⊆X) (c : ℝ)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hsep : ∀ x∈P,∀ y∈P,x≠y → 2*δ < |x-y|) :
    renBSGBallNum (2*ρ+2*δ) (X:Set ℝ) * (renLiLocal P c ρ).card  ≤
      renBSGBallNum δ ((X:Set ℝ)+(X:Set ℝ)) := by
  have hsub : (renLiLocal P c ρ:Set ℝ)⊆(renLiLocal X c ρ:Set ℝ) := by
    intro x hx
    exact mem_filter.mpr ⟨hPX (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have H := renLi_separated_card_le_ballNum (renLiLocal P c ρ) hδ
    (fun x hx y hy hne=>hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne)
  exact (Nat.mul_le_mul_left _ (H.trans (renLi_ballNum_mono hsub
    ⟨_,renLi_finset_covered _ hδ⟩))).trans (renLi_sum_cover_local_product X c hδ hρ)

/-- A real radius 2δ ball is covered by two radius δ balls, so the
maximal net pays only a fixed factor for the original covering count. -/
theorem renLi_cover_double (X : Finset ℝ) {δ : ℝ} (hδ:0 ≤ δ) :
    renBSGBallNum δ (X:Set ℝ) ≤ 2*renBSGBallNum (2*δ) (X:Set ℝ) := by
  obtain ⟨C,hC,hcard⟩ := renBSGBallNum_attained (2*δ) (X:Set ℝ)
    ⟨X,renLi_finset_covered X (by positivity)⟩
  let D := C.biUnion fun c=>({c-δ,c+δ}:Finset ℝ)
  have hD : renBSGFiniteBallCover δ (X:Set ℝ) D := by
    intro x hx
    obtain ⟨c,hc,hd⟩ := hC x hx
    rw [Real.dist_eq,abs_le] at hd
    by_cases h : x ≤ c
    · refine ⟨c-δ,mem_biUnion.mpr ⟨c,hc,by simp⟩,?_⟩
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hd.1,hd.2]
    · refine ⟨c+δ,mem_biUnion.mpr ⟨c,hc,by simp⟩,?_⟩
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hd.1,hd.2]
  calc
    _  ≤  D.card := renBSGBallNum_le _ _ D hD
    _  ≤  ∑ c∈C,({c-δ,c+δ}:Finset ℝ).card := card_biUnion_le
    _  ≤  ∑ _c∈C,2 := sum_le_sum (fun c _=>Finset.card_insert_le _ _ |>.trans (by simp))
    _ = _ := by simp [hcard,Nat.mul_comm]

end
end Falconer
