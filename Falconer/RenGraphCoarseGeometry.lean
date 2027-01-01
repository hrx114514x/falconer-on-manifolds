import Falconer.RenActualPointCubeTests
import Falconer.RenActualBushPhysical
import Falconer.RenDyadicNets

/-! Coarsening the actual graph tube and the same physical occupied
address. The coarse labels are not chosen afresh from unrelated lines;
all edges map to a single deterministic coarse incidence graph. -/
namespace Falconer
noncomputable section
open Classical Set Metric
namespace RenGraphNetTube
variable {d : ℕ}

/-- Deterministic parent label at scale Δ from the same original graph
line. Chart and canonical longitudinal labels remain fixed. -/
def coarseTag (δ Δ : ℝ) (T : RenGraphNetTube d) : RenGraphNetTube d :=
  ⟨T.chart,fun j => if j=T.chart then 0 else ⌊T.sl δ j/Δ⌋,
    fun j => if j=T.chart then 0 else ⌊T.it δ j/Δ⌋⟩

theorem coarseTag_canonical (δ Δ : ℝ) (T : RenGraphNetTube d) :
    (T.coarseTag δ Δ).canonical := by simp [coarseTag,canonical]

theorem coarseTag_chart (δ Δ : ℝ) (T : RenGraphNetTube d) :
    (T.coarseTag δ Δ).chart=T.chart := rfl

theorem coarseTag_round_error {Δ : ℝ} (hΔ : 0<Δ) (a : ℝ) :
    |Δ*(⌊a/Δ⌋:ℝ)-a|≤Δ := by
  have h1 := Int.floor_le (a/Δ)
  have h2 := Int.lt_floor_add_one (a/Δ)
  have hn := (le_div_iff₀ hΔ).mp h1
  have hp := (div_lt_iff₀ hΔ).mp h2
  apply abs_le.mpr
  constructor <;> nlinarith

theorem coarseTag_sl_error {δ Δ : ℝ} (hΔ : 0<Δ) (T : RenGraphNetTube d) (i : Fin d) :
    |(T.coarseTag δ Δ).sl Δ i-T.sl δ i|≤Δ := by
  by_cases h : i=T.chart
  · simp [sl,coarseTag,h,hΔ.le]
  · simp only [sl,coarseTag,h,if_false]
    exact coarseTag_round_error hΔ _

theorem coarseTag_it_error {δ Δ : ℝ} (hΔ : 0<Δ) (T : RenGraphNetTube d) (i : Fin d) :
    |(T.coarseTag δ Δ).it Δ i-T.it δ i|≤Δ := by
  by_cases h : i=T.chart
  · simp [it,coarseTag,h,hΔ.le]
  · simp only [it,coarseTag,h,if_false]
    exact coarseTag_round_error hΔ _

/-- Exact original tube membership implies coarse graph incidence at
the same point, in the bounded working box. -/
theorem coarseTag_hit {δ Δ C B : ℝ} (hδ : 0<δ) (hΔ : δ≤Δ)
    (hC : 0≤C) (hB : 0≤B) (T : RenGraphNetTube d) (x : Fin d → ℝ)
    (hx : |x T.chart|≤B) (hhit : T.hit δ (C*δ) x) :
    (T.coarseTag δ Δ).hit Δ ((C+B+1)*Δ) x := by
  intro i
  let U := T.coarseTag δ Δ
  have heq : x i-(U.sl Δ i*x U.chart+U.it Δ i) =
       (x i-(T.sl δ i*x T.chart+T.it δ i)) -
       (U.sl Δ i-T.sl δ i)*x T.chart - (U.it Δ i-T.it δ i) := by
    change x i-(U.sl Δ i*x T.chart+U.it Δ i)=_
    ring
  rw [heq]
  have h1 := abs_sub (x i-(T.sl δ i*x T.chart+T.it δ i)) ((U.sl Δ i-T.sl δ i)*x T.chart)
  have h2 := abs_sub ((x i-(T.sl δ i*x T.chart+T.it δ i)) -
      (U.sl Δ i-T.sl δ i)*x T.chart) (U.it Δ i-T.it δ i)
  have h3 : |(U.sl Δ i-T.sl δ i)*x T.chart|≤Δ*B := by
    rw [abs_mul]
    exact mul_le_mul (coarseTag_sl_error (hδ.trans_le hΔ) T i) hx (abs_nonneg _) (hδ.trans_le hΔ).le
  have h4 := coarseTag_it_error (δ:=δ) (hδ.trans_le hΔ) T i
  have h5 := mul_le_mul_of_nonneg_left hΔ hC
  linarith [hhit i]

/-- Uniform coarse tube label size bound. In particular, refining a
coarse tag never changes the chart. -/
theorem coarseTag_sl_bound {δ Δ : ℝ} (hΔ : 0<Δ) (T : RenGraphNetTube d)
    (hT : ∀ i, |T.sl δ i|≤2) :
    ∀ i, |(T.coarseTag δ Δ).sl Δ i|≤2+Δ := by
  intro i
  have h := abs_add_le ((T.coarseTag δ Δ).sl Δ i-T.sl δ i) (T.sl δ i)
  rw [sub_add_cancel] at h
  exact h.trans (by linarith [hT i,coarseTag_sl_error (δ:=δ) hΔ T i])

/-- Coarse physical point addresses from the same fine corner. -/
def coarsePoint (o : Fin d → ℝ) (δ Δ : ℝ) (p : Fin d → ℤ) : Fin d → ℤ :=
  renBushAddress o Δ (gridPoint o δ p)

theorem coarsePoint_near {δ Δ : ℝ} (hΔ : 0<Δ) (o : Fin d → ℝ) (p : Fin d → ℤ) :
    ∀ i, |gridPoint o Δ (coarsePoint o δ Δ p) i-gridPoint o δ p i|≤Δ := by
  intro i
  have h := renBushAddress_near hΔ o (gridPoint o δ p)
  have hn := norm_le_pi_norm (gridPoint o Δ (coarsePoint o δ Δ p)-gridPoint o δ p) i
  change ‖gridPoint o Δ (coarsePoint o δ Δ p) i-gridPoint o δ p i‖≤_ at hn
  rw [Real.norm_eq_abs] at hn
  exact hn.trans h

/-- The original incidence has a genuinely incident coarse parent
under both label maps. Fixed width growth is independent of #edges
and independent of the ratio Δ/δ. -/
theorem coarseTag_coarsePoint_hit {δ Δ C B : ℝ} (hδ : 0<δ) (hΔ : δ≤Δ)
    (hΔ1 : Δ≤1) (hC : 0≤C) (hB : 0≤B)
    (T : RenGraphNetTube d) (o : Fin d → ℝ) (p : Fin d → ℤ)
    (hx : |gridPoint o δ p T.chart|≤B) (hs : ∀ i, |T.sl δ i|≤2)
    (hhit : T.hit δ (C*δ) (gridPoint o δ p)) :
    (T.coarseTag δ Δ).hit Δ ((C+B+5)*Δ)
      (gridPoint o Δ (coarsePoint o δ Δ p)) := by
  let U := T.coarseTag δ Δ
  let x := gridPoint o δ p
  let y := gridPoint o Δ (coarsePoint o δ Δ p)
  have hx' := coarseTag_hit hδ hΔ hC hB T x hx hhit
  have hnear := coarsePoint_near (δ:=δ) (hδ.trans_le hΔ) o p
  have hsl := coarseTag_sl_bound (hδ.trans_le hΔ) T hs
  intro i
  have heq : y i-(U.sl Δ i*y U.chart+U.it Δ i) =
     (x i-(U.sl Δ i*x U.chart+U.it Δ i)) +
       (y i-x i)-U.sl Δ i*(y U.chart-x U.chart) := by ring
  change |y i-(U.sl Δ i*y U.chart+U.it Δ i)|≤_
  rw [heq]
  have h1 := abs_add_le (x i-(U.sl Δ i*x U.chart+U.it Δ i)) (y i-x i)
  have h2 := abs_sub ((x i-(U.sl Δ i*x U.chart+U.it Δ i))+(y i-x i))
      (U.sl Δ i*(y U.chart-x U.chart))
  have h3 : |U.sl Δ i*(y U.chart-x U.chart)|≤3*Δ := by
    rw [abs_mul]
    exact mul_le_mul ((hsl i).trans (by linarith)) (hnear U.chart) (abs_nonneg _) (by norm_num)
  linarith [hx' i,hnear i]

end RenGraphNetTube
end
end Falconer
