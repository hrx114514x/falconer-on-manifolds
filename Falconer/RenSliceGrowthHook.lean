import Falconer.RenSliceRatios

/-! Conditional post-growth argument of Ren §3.3. The supplied interval
coverage is precisely the separate He sum-product growth obligation;
this module does not assert that growth. It proves that such coverage
would give interval-wide original mixed-sum bounds. -/
open Set
open scoped Pointwise
namespace Falconer
noncomputable section

def renSliceHeGenerated (S : Set ℝ) : ℕ → Set ℝ
  | 0 => S ∪ (-S)
  | n+1 => renSliceHeGenerated S n ∪
      {z | ∃ a ∈ renSliceHeGenerated S n, ∃ b ∈ S ∪ (-S),
        z = a+b ∨ z = a*b}

theorem renSliceGenerated_step (S : Set ℝ) (j : ℕ) :
    renScalarGenerated S j ⊆ renScalarGenerated S (j+1) := by
  intro x hx
  exact Or.inl hx

/-- He's alternating one-generator operations are contained in the already
checked simultaneous-stage scalar-ring recursion with two extra stages. -/
theorem renSliceHeGenerated_subset (S : Set ℝ) (hS : S.Nonempty) (j : ℕ) :
    renSliceHeGenerated S j ⊆ renScalarGenerated S (j+2) := by
  have hbase : S ∪ (-S) ⊆ renScalarGenerated S 2 := by
    intro x hx
    rcases hx with hx|hx
    · exact renSliceGenerated_step S 1 (renSliceGenerated_step S 0 hx)
    · have hxn : -x ∈ S := Set.mem_neg.mp hx
      obtain ⟨s,hs⟩ := hS
      have hzero : (0:ℝ) ∈ renScalarGenerated S 1 := by
        exact Or.inr ⟨s,hs,s,hs,Or.inr (Or.inl (by simp))⟩
      have hneg : -x ∈ renScalarGenerated S 1 := renSliceGenerated_step S 0 hxn
      exact Or.inr ⟨0,hzero,-x,hneg,Or.inr (Or.inl (by simp))⟩
  have hbase' (j : ℕ) : S ∪ (-S) ⊆ renScalarGenerated S (j+2) := by
    induction j with
    | zero => exact hbase
    | succ j hj => exact fun x hx => renSliceGenerated_step S (j+2) (hj hx)
  induction j with
  | zero => exact hbase
  | succ j ih =>
    intro x hx
    change x ∈ renSliceHeGenerated S j ∪ _ at hx
    rcases hx with hx|⟨a,ha,b,hb,h⟩
    · exact renSliceGenerated_step S (j+2) (ih hx)
    · rcases h with rfl|rfl
      · exact Or.inr ⟨a,ih ha,b,hbase' j hb,Or.inl rfl⟩
      · exact Or.inr ⟨a,ih ha,b,hbase' j hb,Or.inr (Or.inr rfl)⟩

def renSliceIntervalBudget (d j : ℕ) (K : ℝ) : ℝ :=
    renScalarNext d (renScalarNext d (renScalarIterBudget d K (j+2)))

/-- Assuming a proved interval-generation input, the actual scalar-ring
closure yields a whole interval of good scalars around 1. -/
theorem renSliceHe_interval_good {d : ℕ} {δ K M r : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hK : 1 ≤ K) (hM : 1 ≤ M)
    (X : Set (RenScalarSpace d)) (hX : X.Nonempty) (hXb : ∀ x∈X,∀ i, |x i| ≤ M)
    (h1 : renScalarGood δ X K 1) (S : Set ℝ) (hS : S.Nonempty)
    (hgood : ∀ a∈S, renScalarGood δ X K a) (j : ℕ)
    (hgrowth : ∀ v : ℝ, |v| ≤ r → ∃ a ∈ renSliceHeGenerated S j, |v-a| * M ≤ δ) :
    ∀ w : ℝ, |w-1| ≤ r → renScalarGood δ X (renSliceIntervalBudget d j K) w := by
  intro w hw
  let B := renScalarIterBudget d K (j+2)
  have hB : 1 ≤ B := renScalarIterBudget_ge_one hK (j+2)
  have hBase' (n : ℕ) : K ≤ renScalarIterBudget d K n := by
    induction n with
    | zero => exact le_rfl
    | succ n ihn => exact ihn.trans (renScalarIterBudget_step_ge hK n)
  have hBase : K ≤ B := hBase' (j+2)
  have h1B := renScalarGood_mono hBase h1
  obtain ⟨a,ha,hres⟩ := hgrowth (w-1) hw
  have ha' := renScalarGood_generated hδ hK hX hXb h1 S hgood (j+2) a
    (renSliceHeGenerated_subset S hS j ha)
  have hres' : |(w-1)-a| ≤ B := by
    calc
      |(w-1)-a| ≤ |(w-1)-a| * M := by
        simpa using mul_le_mul_of_nonneg_left hM (abs_nonneg ((w-1)-a))
      _ ≤ δ := hres
      _ ≤ 1 := hδ₁
      _ ≤ B := hB
  have hv := renScalarGood_perturb hδ hB hX hXb h1B ha' hres hres'
  have hnext := renScalarNext_mono_self (d:=d) hB
  have h1next := renScalarGood_mono hnext h1B
  have hnext1 : 1 ≤ renScalarNext d B := hB.trans hnext
  have hsum := (renScalarGood_arithmetic hδ hnext1 hX hXb h1next h1next hv).1
  simpa [renSliceIntervalBudget,B] using hsum

private theorem renSlice_good_sub_bound {d : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 0 ≤ K) (X : Set (RenScalarSpace d))
    (hX : renSliceBounded X) (hXn : X.Nonempty) (w : ℝ)
    (h1 : renScalarGood δ X K 1) (hw : renScalarGood δ X K w) :
    (renBSGBallNum δ (X-w • X):ℝ) ≤ renSliceRuzsaCost d * K^2 * renBSGBallNum δ X := by
  have he : (-X)-(w • X) = -(X+w • X) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact Set.mem_neg.mpr ⟨-x,Set.mem_neg.mp hx,y,hy,by rw [neg_sub,sub_eq_add_neg,add_comm]⟩
    · intro hz
      obtain ⟨x,hx,y,hy,h⟩ := Set.mem_add.mp (Set.mem_neg.mp hz)
      exact ⟨-x,Set.mem_neg.mpr (by simpa using hx),y,hy,by
        have hh := congrArg Neg.neg h
        simpa only [neg_add_rev,neg_neg,sub_eq_add_neg,add_comm] using hh⟩
  have h := renSliceRuzsa_triangle hδ X (-X) (w • X) hX
    (renSliceBounded_neg hX) (renSliceBounded_smul hX w)
  rw [renSlice_ball_neg hδ X hX,renSlice_sub_negative,he,
    renSlice_ball_neg hδ _ (renSliceBounded_add hX (renSliceBounded_smul hX w))] at h
  have hp : 0 < (renBSGBallNum δ X:ℝ) := by
    exact_mod_cast renBSGBallNum_pos X hXn (renSliceBounded_cover hδ hX)
  have h1' : (renBSGBallNum δ (X+X):ℝ) ≤ K * renBSGBallNum δ X := by
    simpa using h1.2
  apply (mul_le_mul_left hp).mp
  calc
    _ ≤ _ := h
    _ ≤ renSliceRuzsaCost d * (K*renBSGBallNum δ X) * (K*renBSGBallNum δ X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1' (renSliceCost_nonneg d)) hw.2 (by positivity)
        (by have := renSliceCost_nonneg d; positivity)
    _ = _ := by ring

/-- Good scalars in the band near 1 imply genuine small mixed-sum
covers at the corresponding new slice coefficients. -/
theorem renSlice_good_mixed_band {d : ℕ} {δ K : ℝ} (hδ : 0 < δ)
    (hK : 1 ≤ K) (X Y : Set (RenScalarSpace d))
    (hX : renSliceBounded X) (hY : renSliceBounded Y) (hXn : X.Nonempty)
    (b w : ℝ) (h1 : renScalarGood δ X K 1) (hw : renScalarGood δ X K w)
    (hband : |w-1| ≤ (1:ℝ)/2) :
    (renBSGBallNum δ (X+(w*b) • Y):ℝ) ≤
      renSliceRuzsaCost d^2 * renSliceDilationCost d 2^2 * K^2 *
        renBSGBallNum δ (X+b • Y) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hband
  have hwpos : 0 < w := by linarith
  have hwabs : |w| ≤ (2:ℕ) := by rw [abs_of_pos hwpos]; norm_num; linarith
  have hwi : |w⁻¹| ≤ (2:ℕ) := by
    rw [abs_of_pos (inv_pos.mpr hwpos)]
    norm_num
    rw [inv_eq_one_div,div_le_iff₀ hwpos]
    linarith
  let D := renSliceRuzsaCost d
  let E := renSliceDilationCost d 2
  have hD : 0 ≤ D := renSliceCost_nonneg d
  have hE : 0 ≤ E := renSliceDilationCost_nonneg d 2
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hd := renSlice_good_sub_bound hδ hK' X hX hXn w h1 hw
  have hscaled := renSlice_ball_dilation hδ (X+b • Y)
    (renSliceBounded_add hX (renSliceBounded_smul hY b)) w 2 hwabs
  rw [renSlice_smul_sum,renSlice_smul_smul] at hscaled
  have hinv := renSlice_ball_dilation hδ (w • X) (renSliceBounded_smul hX w) w⁻¹ 2 hwi
  rw [renSlice_smul_inverse hwpos.ne'] at hinv
  have h := renSliceRuzsa_sum_triangle hδ X ((w*b) • Y) (w • X) hX
    (renSliceBounded_smul hY (w*b)) (renSliceBounded_smul hX w)
  have hXwn : (w • X).Nonempty := by
    obtain ⟨x,hx⟩ := hXn
    exact ⟨w • x,Set.smul_mem_smul_set hx⟩
  have hwp : 0 < (renBSGBallNum δ (w • X):ℝ) := by
    exact_mod_cast renBSGBallNum_pos (w • X) hXwn (renSliceBounded_cover hδ (renSliceBounded_smul hX w))
  apply (mul_le_mul_left hwp).mp
  calc
    _ ≤ _ := h
    _ ≤ D*(D*K^2*renBSGBallNum δ X)*(E*renBSGBallNum δ (X+b • Y)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd hD) hscaled (by positivity) (by positivity)
    _ = D^2*E*K^2*(renBSGBallNum δ (X+b • Y):ℝ)*renBSGBallNum δ X := by ring
    _ ≤ D^2*E*K^2*(renBSGBallNum δ (X+b • Y):ℝ)*(E*renBSGBallNum δ (w • X)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by dsimp [D,E]; ring


/-- Complete post-He transfer to the original mixed sums. The only growth
input is the explicit interval coverage by finitely many generated scalars. -/
theorem renSliceHe_mixed_interval {d : ℕ} {δ K M r : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hr₂ : r ≤ (1:ℝ)/2)
    (X Y : Set (RenScalarSpace d)) (hX : X.Nonempty)
    (hXb : ∀ x∈X,∀ i, |x i| ≤ M) (hY : renSliceBounded Y)
    (h1 : renScalarGood δ X K 1) (S : Set ℝ) (hS : S.Nonempty)
    (hgood : ∀ a∈S, renScalarGood δ X K a) (j : ℕ)
    (hgrowth : ∀ v : ℝ, |v| ≤ r → ∃ a ∈ renSliceHeGenerated S j, |v-a| * M ≤ δ)
    (b : ℝ) :
    ∀ w : ℝ, |w-1| ≤ r →
      (renBSGBallNum δ (X+(w*b) • Y):ℝ) ≤
        renSliceRuzsaCost d^2 * renSliceDilationCost d 2^2 *
          (renSliceIntervalBudget d j K)^2 * renBSGBallNum δ (X+b • Y) := by
  have hAll := renSliceHe_interval_good hδ hδ₁ hK hM X hX hXb h1 S hS hgood j hgrowth
  have hOne := hAll 1 (by simpa using hr)
  have hK' : 1 ≤ renSliceIntervalBudget d j K := by simpa using hOne.1
  intro w hw
  exact renSlice_good_mixed_band hδ hK' X Y ⟨M,hXb⟩ hY hX b w hOne (hAll w hw) (hw.trans hr₂)

end
end Falconer
