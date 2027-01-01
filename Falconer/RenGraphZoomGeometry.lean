import Falconer.RenGraphCoarseImage
import Falconer.RenSamplingScale

namespace Falconer
noncomputable section
open Classical Set Metric
namespace RenGraphNetTube
variable {d : ℕ}

/-- True affine blow-up of the original graph line within a selected
coarse point cell. The slope is unchanged before rounding, while the
intercept is shifted and divided by the same physical cell width. -/
def zoomTag (δ Δ : ℝ) (a : Fin d → ℝ) (T : RenGraphNetTube d) : RenGraphNetTube d :=
  ⟨T.chart,fun i => if i=T.chart then 0 else ⌊T.sl δ i/(δ/Δ)⌋,
    fun i => if i=T.chart then 0 else ⌊((T.it δ i+T.sl δ i*a T.chart-a i)/Δ)/(δ/Δ)⌋⟩

theorem zoomTag_canonical (δ Δ : ℝ) (a : Fin d → ℝ) (T : RenGraphNetTube d) :
    (T.zoomTag δ Δ a).canonical := by simp [zoomTag,canonical]

theorem zoomTag_sl (δ Δ : ℝ) (a : Fin d → ℝ) (T : RenGraphNetTube d) :
    (T.zoomTag δ Δ a).sl (δ/Δ)=(T.coarseTag δ (δ/Δ)).sl (δ/Δ) := by rfl

theorem zoomTag_it_error {δ Δ : ℝ} (hδ : 0<δ) (hΔ : 0<Δ)
    (a : Fin d → ℝ) (T : RenGraphNetTube d) (i : Fin d) :
    |(T.zoomTag δ Δ a).it (δ/Δ) i-(T.it δ i+T.sl δ i*a T.chart-a i)/Δ|≤δ/Δ := by
  by_cases hi : i=T.chart
  · simp [zoomTag,it,sl,hi,show 0≤δ/Δ by positivity]
  · simp only [zoomTag,it,hi,if_false]
    exact coarseTag_round_error (div_pos hδ hΔ) _

/-- The actual image of an incident point under affine cell dilation
is within the rounded zoom tube, with only fixed width growth. -/
theorem zoomTag_hit {δ Δ C : ℝ} (hδ : 0<δ) (hΔ : 0<Δ)
    (a x : Fin d → ℝ) (T : RenGraphNetTube d)
    (hx : |(x T.chart-a T.chart)/Δ|≤1)
    (hhit : T.hit δ (C*δ) x) :
    (T.zoomTag δ Δ a).hit (δ/Δ) ((C+2)*(δ/Δ)) (fun i => (x i-a i)/Δ) := by
  let Z := T.zoomTag δ Δ a
  let y := fun i => (x i-a i)/Δ
  intro i
  have heq : y i-(T.sl δ i*y T.chart+(T.it δ i+T.sl δ i*a T.chart-a i)/Δ)=
       (x i-(T.sl δ i*x T.chart+T.it δ i))/Δ := by
    dsimp [y]
    ring
  have h1 : |y i-(T.sl δ i*y T.chart+(T.it δ i+T.sl δ i*a T.chart-a i)/Δ)|≤C*(δ/Δ) := by
    rw [heq,abs_div,abs_of_pos hΔ]
    exact (div_le_div_of_nonneg_right (hhit i) hΔ.le).trans_eq (by ring)
  have h2 : |Z.sl (δ/Δ) i-T.sl δ i|≤δ/Δ := by
    rw [show Z.sl (δ/Δ)=(T.coarseTag δ (δ/Δ)).sl (δ/Δ) from zoomTag_sl δ Δ a T]
    exact coarseTag_sl_error (δ:=δ) (div_pos hδ hΔ) T i
  have h3 := zoomTag_it_error hδ hΔ a T i
  have h4 : |(Z.sl (δ/Δ) i-T.sl δ i)*y T.chart|≤δ/Δ := by
    rw [abs_mul]
    exact (mul_le_mul h2 hx (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have he : y i-(Z.sl (δ/Δ) i*y Z.chart+Z.it (δ/Δ) i) =
      (y i-(T.sl δ i*y T.chart+(T.it δ i+T.sl δ i*a T.chart-a i)/Δ))-
      (Z.sl (δ/Δ) i-T.sl δ i)*y T.chart -
      (Z.it (δ/Δ) i-(T.it δ i+T.sl δ i*a T.chart-a i)/Δ) := by
    change y i-(Z.sl (δ/Δ) i*y T.chart+Z.it (δ/Δ) i)=_
    ring
  rw [he]
  have h5 := abs_sub (y i-(T.sl δ i*y T.chart+(T.it δ i+T.sl δ i*a T.chart-a i)/Δ))
    ((Z.sl (δ/Δ) i-T.sl δ i)*y T.chart)
  have h6 := abs_sub ((y i-(T.sl δ i*y T.chart+(T.it δ i+T.sl δ i*a T.chart-a i)/Δ))-
    (Z.sl (δ/Δ) i-T.sl δ i)*y T.chart)
    (Z.it (δ/Δ) i-(T.it δ i+T.sl δ i*a T.chart-a i)/Δ)
  change |Z.it (δ/Δ) i-(T.it δ i+T.sl δ i*a T.chart-a i)/Δ|≤δ/Δ at h3
  linarith

theorem renDepthRadius_ratio (N n : ℕ) (hn : n≤N) :
    renDepthRadius N/renDepthRadius n=renDepthRadius (N-n) := by
  have he : renDepthRadius N=renDepthRadius n*renDepthRadius (N-n) := by
    unfold renDepthRadius
    rw [←pow_add,Nat.add_sub_of_le hn]
  rw [he]
  field_simp [(renDepthRadius_pos n).ne']

theorem zoomTag_dyadic_sl_bound (N n : ℕ) (hn : n≤N)
    (a : Fin d → ℝ) (T : RenGraphNetTube d)
    (hs : ∀ i, |T.sl (renDepthRadius N) i|≤2) :
    ∀ i, |(T.zoomTag (renDepthRadius N) (renDepthRadius n) a).sl
      (renDepthRadius (N-n)) i|≤2 := by
  intro i
  rw [←renDepthRadius_ratio N n hn]
  rw [show (T.zoomTag (renDepthRadius N) (renDepthRadius n) a).sl
    (renDepthRadius N/renDepthRadius n)=(T.coarseTag (renDepthRadius N)
    (renDepthRadius N/renDepthRadius n)).sl (renDepthRadius N/renDepthRadius n) from zoomTag_sl _ _ _ _]
  rw [renDepthRadius_ratio N n hn]
  exact coarseTag_dyadic_sl_bound _ _ T hs i

/-- Exact integer point label inside one dyadic parent. No two
distinct original fine addresses in the same cell are identified by
the zoom point map, unlike tube slope labels. -/
def zoomPoint (N n : ℕ) (Q p : Fin d → ℤ) : Fin d → ℤ :=
  fun i => p i-(2^(N-n):ℤ)*Q i

theorem zoomPoint_injective (N n : ℕ) (Q : Fin d → ℤ) :
    Function.Injective (zoomPoint N n Q) := by
  intro p z he
  funext i
  have hh := congrFun he i
  simpa [zoomPoint] using hh

theorem zoomPoint_grid_identity (N n : ℕ) (hn : n≤N)
    (o : Fin d → ℝ) (Q p : Fin d → ℤ) (i : Fin d) :
    gridPoint 0 (renDepthRadius (N-n)) (zoomPoint N n Q p) i =
      (gridPoint o (renDepthRadius N) p i-gridPoint o (renDepthRadius n) Q i)/renDepthRadius n := by
  have hD : 0<renDepthRadius n := renDepthRadius_pos n
  have hmul : renDepthRadius (N-n)*(2^(N-n):ℝ)=1 := by
    unfold renDepthRadius
    rw [inv_pow,inv_mul_cancel₀ (by positivity : (2:ℝ)^(N-n)≠0)]
  have hratio := renDepthRadius_ratio N n hn
  simp only [gridPoint,zoomPoint,Pi.zero_apply,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,zero_add]
  calc
    _ = renDepthRadius (N-n)*(p i:ℝ)-Q i := by
      rw [mul_sub,←mul_assoc,hmul,one_mul]
    _ = _ := by rw [←hratio]; field_simp [hD.ne'] <;> ring

/-- The true dyadic affine cell blow-up preserves every original
fine incidence in the same selected parent, with exact zoom
point addresses and fixed width growth. -/
theorem zoomTag_zoomPoint_hit (N n : ℕ) (hn : n≤N)
    (o : Fin d → ℝ) (Q p : Fin d → ℤ) (T : RenGraphNetTube d) (C : ℝ)
    (hp : coarsePoint o (renDepthRadius N) (renDepthRadius n) p=Q)
    (hhit : T.hit (renDepthRadius N) (C*renDepthRadius N) (gridPoint o (renDepthRadius N) p)) :
    (T.zoomTag (renDepthRadius N) (renDepthRadius n) (gridPoint o (renDepthRadius n) Q)).hit
      (renDepthRadius (N-n)) ((C+2)*renDepthRadius (N-n))
      (gridPoint 0 (renDepthRadius (N-n)) (zoomPoint N n Q p)) := by
  have hδ := renDepthRadius_pos N
  have hΔ := renDepthRadius_pos n
  have hy := renBushAddress_coordinate hΔ o (gridPoint o (renDepthRadius N) p) T.chart
  change gridPoint o (renDepthRadius n) (coarsePoint o (renDepthRadius N) (renDepthRadius n) p) T.chart≤gridPoint o (renDepthRadius N) p T.chart ∧
    gridPoint o (renDepthRadius N) p T.chart<gridPoint o (renDepthRadius n) (coarsePoint o (renDepthRadius N) (renDepthRadius n) p) T.chart+renDepthRadius n at hy
  rw [hp] at hy
  have hx : |(gridPoint o (renDepthRadius N) p T.chart-gridPoint o (renDepthRadius n) Q T.chart)/renDepthRadius n|≤1 := by
    rw [abs_div,abs_of_pos hΔ,div_le_iff₀ hΔ,one_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  have hh := zoomTag_hit hδ hΔ (gridPoint o (renDepthRadius n) Q)
    (gridPoint o (renDepthRadius N) p) T hx hhit
  rw [renDepthRadius_ratio N n hn] at hh
  have he : gridPoint 0 (renDepthRadius (N-n)) (zoomPoint N n Q p)=
      fun i => (gridPoint o (renDepthRadius N) p i-gridPoint o (renDepthRadius n) Q i)/renDepthRadius n :=
    funext (zoomPoint_grid_identity N n hn o Q p)
  rw [he]
  exact hh

end RenGraphNetTube
end
end Falconer
